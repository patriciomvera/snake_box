import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x109159) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c728c9)) (.fork (leaf 0x110197) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x130830))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021e43b839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x85)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0xd619c31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1b435863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21c434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10315d) (leaf 0x1be36c678cb)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1942a845)) (.fork (leaf 0x10f1b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18e31461883)) (.fork (leaf 0xe619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a29451825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639471863)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2344580d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x87)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d452835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394718c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346584d)) (.fork (leaf 0xf61b435863) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a804)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10e1ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d459835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a26c4681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746689d)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb155b2b4)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43683d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181fb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4d897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x10f195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133836))) (.fork (.fork (leaf 0xba15429815) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b23544c859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10e1d1)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1ba36c668cb)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda19426845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10c177) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4561234)) (leaf 0x37c3f8600bf1742d84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc588af) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b454831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x17a2744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32122e2c5671905170e2b38c808b83155c632455f8abe31522dfc55f18a515862b08c468ad31584622453b986e15a429d8c288b7b15a4612415d95e605720a4caef02910bce1798827160516ee49f8bd9128516e654885ed0f21164e4af897512851626556884313fd161e18984868b0b25d449e45838e8a2e8c3a145818db21d0a2bfc7470d921c4a2bec6970d322c4a2bdcb03103e28444e74579903e284442d40918122130a2bbc4cd0bca17622bacdf9000237ea15fcafd057e1b8c3d4457380f201ba2b8c33f00860d1a2b7cafb0e262e64388456d98ba317c043c5ef010e2c022b1cce3099e33922adcd010dca340a2acccf1169e33ca2a9cd1d1a3e06060c086ff15f514e668784eb1a2114de6678ccd19422d1c6514533996e0392005c00b199232dc29a800b0aca159c664853318ee321c64c800b0ace155c6648533199632bc6588ca119463254642856d18e914d66458b45191914ce65b8c6d167631ba005c56f0a6e159c644856518f6158c635855f18b6156c29a85390aa61564299800b1f663ec45f5400b80162fe2299c533180d15662ac8c108aa7154c60f45398a7230ba29ac535187d156e2ad8c4c8a6f159c2b285570abe158464e8c9f191a321c63b8c7918de319c62a8c470ae214ec29b8c271852308c60b8259182915c661b8c330ce115be2b385650aae32cc65a8ca1194615ac64c8c8718f215b66328c5d166a317a2b5cca31942322c5a08c8c8ad315a460984cb182915a629b8c168acf31f42698c7e8acb155c2b18c688aaf15942b385570a7614dc61c8c3b1866309c6148c23182e08dc60a45678ac231222b2c55f18ad158e2b185610ab6312a2b1c55f18b1158662080031885157e62784cd18a1156e29a8557187914d629c8535185914e62a985391839154e2ac8553181d15662ac855b1f623ebc5f4455b80162fda2acc5331809155e29a853b185514d629c8535183514e62a985391819154e2a985571f5e3eb45f3455780162fd22a9c533180514ee29a8537183114d629c8535181514e629c853b1f5a3eac5f2453b80162fca29cc533180114de29a8c090a6e14e47d48fa717c114e60058bee8a6f14cc5fe45358a6a14dc7d58fa917c514de0058bf08a6b2ffc299caf317f5002e5778bec801300245cb800a8a6300245ca800a8a5300245c9800a8a4300245c8800a8a3f00245c2800a800f00245b9800a800b0014591800689d70014590800689a7001458f80068007001458e80068003000458d8002899f000458c8002899b000458b80028997000458a800289932bd45788b0e898f2bcc5778b0c898b2bc457a8b0a89872bbc5798b088983002c5768008897f002c5758008897b002c574800888f7002c573800888e32b8c005445d95c2002a21dcadb001510e656b800a88672b540054431932a002a217c993001510b64c7800a881f216400343f790ae001a1f7c855000d0fb6429800687d7214400343e9909e001a1f3c84d000d0f96425800687c7212400343df908e001a1e8c80d00050f064058002877f201c00143b1900a000a1cbc80100150e563ff800a87271ff400543918dee001a1c6c6f5000d0e26379800686c71bc4003435f8dda001a1aec6eb000d0d6e374800686af1b9c00343558d72000a1a7c6b700050d36359800286731ac400143318c4a001a197c623000d0cb631080068657187c00343258c3a001a190c61b000d0c3630c80068617185c00343098c2a001a183c613000d0c162eb80028607175400143018ba6000a17ac5d100050b862e7800285b7172c00342d98b92001a16bc5c7000d0b562e2800685a7170c00342d18b82001a167c5bf000d0b362de8006859716ec00342af8b72001a14ac589000509d62c3800284e71614001426d8b06000a132c57f000509662be8002846f15ec001420d800e15e40024205800e15dc00241f1800e15d400241b7800e15cc00241b5800e15c400241ab800e15bc002419b800615b4000416f800615ac000416d800615a4000416b8006159c00041698006159400041678006158c00041658012158400541638012157c005414b8ab60022097c559001104b629c8008825714d400441298a660022093c531001104662678008822f1334004411589960022088c4c90011043e263800882070fbc004410187da002207fc3eb001103f61f4800881f70c3400240f986160012076c3090009039e183800481c70c1400240d386060012068c3010009033616d800081970b6400040c585ae000205fc2d5000102a61698000814f0b3c00440a5859a0022051c2cb001102860b78004813f05b4002409d82d2001204dc167000902660b28004812f058c0024091825e0002044c12d000101d6094800080e7049c000406d81520012035c0a5000901a6051800480cf02840024065813e0012031c09d0009018604d800480bf0264002405d812e001202dc06d00010166035800080af01a4000405580ca0002029c063000101460308004809f017c002404d80ba0012021c05b000900d602c80048053015c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x230e46184c887d32c0c1fb83e9139918ae31585910b152dbe334865e8f4b1b9430487a504752db65918b678c5218ac2624b558e7e2d1416d84c8969f2c0c4e78bcd13a12d36186832f0cf52d1e0e28b10968b1cec1ad873e96830e041bb84c696771f9436e873a966b00e41c0834096672bf40a98ae8965f29c45834245848a2bf22c3cb050966161a281c503165b141c58144ed89da2c1a592cafb02fe12740cf470f8e1e2bea547c18115fd141e5478507160d0d365838b03134629d41a689cc964719f41848b218d12132258fc24704920934263837315f22c4258dc3470ae22c0c215842301f22c6a58eca8b133229ea58dc09d098d2c66246849916212c5e421890a962b2c1424e817b08fd19863308af6961f2cdc1104b0d849204f41114b0b8d2e131c01b80e096131434126821e95f312341ba834688a7073c0374451960612541fe84228877114422984c6885f10bc1c9843b16252bd605a80b709852bc6209841109852bbe580882312a22a2c4764aed960223c45e688f2861319f4184867895d718741a048ed91da2c024e5c9cb160528e64858a3912012ba6124824295cf08ec120809715c7092c2634ae18106035a56fc6a70d522c4a56dca13141e283450884c90d421a8c589492b9e5e28547984927924e24ac2644ad9843a2cc41104497892e2c1256bcb05090a2dfc23f4ad595fe0aec0b9876295a725b44be8b128c47188c23f476595fa139426e823a8ec31d943b08b1295a3218c2624acf943e28645894acd8dbe1312549c863127d2876318893e8a2f3dd47bb851715262c0250bc743173e1d0248fc923123e13224a6c95b1299260628a83a291cb20e44728a17143a2c4a499c98112652b2e6ab8d6c958336841278da2957f1bec3c54a558dc22952482c90b1756241255acb05080e12cc5204aa191ea2c02527ca4f135d2a7e17a834d09891fd61fd87f48ff7210c52587fa94cb242c5d6890894c72bec3a386fb0d7e1c4252fc8431496282a52dc841098929662ed87f094af09f457f445f88be2c4252acaaf0dd6294e5018bd1140d291e36186bc92671fb449949af948e2c12466c8cd135d291e23e8b890901290623e8b04947f3d7c2908f6090171f7c4058a3d15fd261e4ad8986947b2da413e4a3b8612132251cc30d0ff9276e42089fe938f217c4a249c59e5e3cc44daca23144a13224d7c68d132d26964218aad12012656264881d11e9264e4bc873893233a2c750498f9dea147c77b495f9f02257a4c6cb8309dd1ec63d88afc93170fec27449878c5a217c4a2496f8a962bfa427c84f1f15257e4278f88929b153c3168942926f283c5068b12926b18b432e47998df61b7c3cc4933958e2b92481caa915422c4a47dc3f5116523e647c867e84ff2bfc13f8b6704f523e65cf868091cb28045ef8a0490a72ab442948dd931616d442348d78c52176246ac6cb099122d62ed84c491672c1c29287f4915b2ab439c87bb06561322448cafb0e8e1afc38a48778e921d0a42cc7490e9a2c4a268c52109a1215e79784551e611346245844d0956134228bcf750a2e3dda42aca5308f9214e421890090a32484589484f9f0a14a47c3481190c62044407484d8dc627fa414c54f12b6217c414484b8dd629c2424cafd0f6a2ac43dd87ad06ba1322423c679175e19ea41ac7750ee61312417c6310cb520b642f86d090572bfc0f2827a905318b44bf8940904f2bfc3ef81d904f9209639d8bc10e79203645a88b71625202e57f87df0ef1202619784c8900f2bec3868bc10e1520165518aab1625200641e88a48fff109c5bc84288feb2c1c0e887f48ffb103c26447fb914e2f5445247f990462a2c4e547f784fe2bfa359c6b316011fd628084ee8fe71bac2c4427b84f62bfa3f8c7750c621762368c975128d14f6294853c828f051c3688b02850b2bfc15d82848fdf0a1457f47e987f610043eac589160d1f3e1f984828f830c5418884c28f7f2c0c211842b013a114426346af86321aba3ddc90107ca241a3dacafd15621e9a3ccc4cf0ede1b0435e4793960e1dbc3c7ca9114e51d6e3ad87610d611e3657f829103b20a023c5c6df0e751de60e582848eef21044804763850a2db413f473992122f4c4834733955a2402392c6fb0d491c865628a8914722b7237fc009158e291c5548ae48def2c1c5418aa10dd91bd63e4876310051bce3e987db16251bc64548bd111591bbe5488a9507451bb653a8b068dd7269c4d484c48dd322e445984c88dcf2ab4583465f8cbe2bda35dc4070a4a139a35cc96b12ee2c4a35bc527157e2bf2358c9110d611ad64a9894b16251ace31088f10d63245426446638cc62bda357c31709851ab657e85250d57023c11d46a58dbe26a435e46998e8a2ef439f441587f610545818a9d0ca51a5e0828107098d19c65b787908cab2a7c54884ee8ca7208450889cc8c4b2bf41228b550481188e20089a51605188658088ed07d623c230fc3850706130a30ec36906de131a30dcfa51f6915d62ba8e048c3315d470146178aea380230ac5751bfd184e2ba8dfc8a7314e468d46118a723462307c5391a2d183629c8d148c1714e4689455b8ab634322f9c55b1a1517c62ad8d088bdf156c68345d78ab634122b1c56319dd17562b18cec8ba7158c67545d18ac633a22e7c56319cd172e0058cde8b93159c64345c78ace)) (q (ReplayFast.packedGroup 6 0x3b741e68ede8a4f255c58043978fc619f41cb873c890f149c58b448195ce2bf2048cb0515922bfc240848703220242229c4cd011e114a098c4cf030e055409848f1851e050c110480f8002219c41f880e8bbf2bfc0bf856487ab0f2c58083d511e1176626685df0bb12a563a38b8280df133403b806e88572a345818a9515222f842154af395f61d2c5c24ae9899a02b4047806e8f6b2a343da4adf849204f45878b0c8c57132c3154a47899e291a56dcb1d160d054657e815115d124ce5068a0f15be2b6a004c0091265204600088108fe3133446b47e987e61fa22bfc4cd0fe111262bf8afa84772bf4223844904750c6e18d8584857f0ad415f42c385720b0a3bccaff05221de22bcc0050af129ce5838a8d134229ca352c4cf0d491c9626787248d771aec583447d88fa2c1232ecaf70cba2e9c3314281927e2ecc4a341a195fe295c5ad8280833f2bec0cf8b4b03411ffe3ff8b028f3326a43cc40ab89a602aa277c4ef160d139e2738b0689e313c458347af8f5e2bf23d5c7ab15f91eb63d68afc8f531ea457e4803800e200a38ac71515f50e8e1d18b0094bb000440745218a4229724e6c9cd16052b0e2948ac290b7001442d45558a62155206dc0db15ed196e32d8af68cb3196457b497d8cba2bda313c4d30c4d23ce4798b0091df23bc58046ff92fa1bfa0aec6e502b9056e3728af302b5024e3048af301250b7600082dc982b23c458045cd800617324cbc51f132d108e2118b029827133c09843a187422c021d2c3a516010e9e1d38b0087570eac58043f18a3e0fc21d4c3a916011be627586f89823133403740d581aa2bda06bc0d715ed036606c8af681bb037457b4c0f899600aa187c005061d30362158b02884310845814427884e2c0a212c425160510a62148b029817067c57d41a383462bea242c485160911fe23f8b048907120c5824bfd89022c1235ec4cf0d7908fe11f8afc8483090457e423d847a2bf2121c24315f92ca62438b04939f273c58149d193a22c0a388c71115f51c2e3858afa8e271c4c57d470d8e1a2bea4e9c9d316052b762988adc94eb29d45834a7994f22c1a572c00915c929c65388b06939327245814a7b94f62c1a53bca77160d1d8e5398b0689d313a458345d385022bfa141c28315fd17163b18afe8ac313342ec455d80121572059c5d30166335c66c8ccf199a14dc2b080b319ae3334667868e8ac32bdc0868cb7197a329c2b08535991618e464640b397fa171465b85350b8a32dc6058bfd016615846548c8f0b862e5c2b685bf0ad22f542de8c211652308a605c5c5196e2ff457b8ca3194e02cc2b045359942329c29a85608167322c0598c8c9813072c603c2b5050d247e75c891f1d7506760ce8afa863f0c7418f84c2980b210c3994bd7927a2f5c4a14c039aa21d3c6a947f98ff22c0a600c3ff0985162e26588610b66162a2c0c7470b0124a634c8b450e961322492c92512522c4a5eacbd5186917162e28cc08a07140c7bd4bff8a063de25fec5c5198515b62b68c60972f2e5c6384051807201441a04b1f8496092426382eb163e0d1a5fdc21f16a2088a5fcc141014208825fbce6906e239aa5facda10f7a368a5f9ceb9122e3aea5f8c95b152624fc43284c481a70cfc069834097df1d5c0e184c917db00142634beb9bbe0ae46ee4be99b5e36c46d08da31b2a2dc46c64be79cd222ec73547a78f4e2bf259ecaf701ae2cf406a4be592ae2544189833e964f0d1c593834297c70bbc1d14be185de2c025a4cb0508162a0e25a847c8fd72a245418b128f6b2c0c5488a9516020bbc211447d890a2df423e463b8d6a250a2e5cb0305de145421145c79226243c58940df95ee037c59380da8b832c0c17784ff084515ae57f817f051e0a0a2b3cafd0c0e1ed215ccaff05722bf43f5456595fe0a5c52b427d95fe0a5c13e856383de07b4261455b8c0e19e22acc6e30e75155e0bf8a568a732bec06082a1033914ce1db89171601051e58183fb0926108a0a2c4cb0b1503060a2814715f5002e2ac8b490a72156c2af8cff0ac6171c2e0800b0aae15942b38cdf199a3384645856b0a6632346458ccf199a317462f80c10c762bda299cc6518f214cc6468ccf18de1992299cc8718ea321464d8caf0a6633122e0c5c1192a172c29b8caa8b8f172c29b85c7195e331c0058ce09693154c69445599a7a34ec5a48d2b0ab234b25a4c55f19f617cc30885d58aa6349a2afc5d516921714663855f0b8e32c25a4ccdd0b8a330465b8cdb199e2d2466645c58abe32b4655856b0ac314ec648455f8a76170464b453b8b8a2f845f1855f0ac22f5429d4be38ada318a5f0cb9718e52f5661885b718652f466f580071bd925ee71280051c4d145e719886b1c69141e775897b1dd112a6254850716063d2c51b8f4c89532bec7a584a91e99141e7a584971e99140e2818f770a0e3dd2281cb030a2e3ddc2818f748a2f145c5834bcf9f2a14c47cb45c99f3a00247cf45c78b82326c2e48b970aca31da2e0c5c7179e15b42e04bcf972e31d22b6cc5d0ada2bdc0428c5e8aa7154c57f4bcd9c2e211470c4baf84762bf25d1c4c510ce24f25cbcc6d0c1231ba5cac4c91727134c2634b91963a2c1a47ac82111e92e162cc871497071b643a04b7996060f9c1ef89c89187046c26348bd917a230a5b9c5e70f21116679784591e61) (q (ReplayFast.packedGroup 6 0x2c1424a8ad699871a1c2fe867e99832c1c0ec8cbf8a0a13a2659ccb3160932f6301856099772bdc2f687d90cb532e6582818b148132d62d4873f05ae19f2659c18b09762902245c4ad09162ca2146caff051a0ab42e94b2d95fa1b8c3038ab90f4d146628c8b2c99630b6416a897c918b23244628b12995f2bdc34385e70cbd31e65818c6f18f132b6581849d15f61b3c51b89d098e331c457e4cab949a2ff2178c2f305e22c02654c94f12ba24da653ca4d09762292652c49d00760cfa5a9c23f16a6090264fc6db0f5d32765268bfc9937293425988a4824b20844e44123824a048c5884b6f95ee178c5b787f0993317ec3438684992f292c2ac4c9595f612740a18c950306067264acafb093a050c172819d192705ec2614c9195ee24cc63785990cb9323e5818b13126e28b44e74c8d902a20c452e4c8b948a1d3439f4c89861219f416c8c6e990f0acc1434b55914a22a41f18b54990b165c0a24c838572182433c4171826e05c46094c8186822ddc1a24c7f9602208c6264c7d95ee17a4343865e98f713243748839115d31e658189d313a2207c36684c898ef27441f689ca98eb266c4ce84c498e7124c5ae4c718bf61ee43d88bbf0f5931a64cd8c6898df284450984c898db17d42ec4c6b951a1d8a043c08715ed31a640d880e96bb11fc5ae8b2898030ff46004ae195ee0a845704b879606050c25282ef0b962e1c2104c6785c60b72632cb070a0a077c2764c639602141403d83a283d307ac0f484c298c300cc4444c5f85ce0b7262ec1551825222617784a5067d220e44188891395316e57d82a1026e0672311c9990c46124c5814c59806206346074c579342268c2624c559342314e41e8a5c98a3255c1e68b00989f255c4a8895515ee127401d834087a30f041e889fe989b2c044a888ec8e43124c58283f30b0d14c64ac85310fb61c82610c4930626120a60bcf111e4918567828ee10c292fbe75e8ece97d73a547574be19d2a3aa25eace6f1d052f4628b8e58979f391472c4bcd9c8a397a4bdcbcf12f52ece6d38dbc972f369c6e14b9591ae36425c2cd7b1b212e0e6bd8d968c17182c6b645538aa635225adcd311a912c762a98d42961f34c46a14a5994b2305c75f4a598c262fac75546138c262f8474b46138bde2f5474245ef8b7e2f4473845bf8a2e2f3472d45178a2e16fc2f786131c1d145e28b8e468b7f29542df8bb31ba9295651f8b971b7d28fe4b18b851b51258e46b8b831b25235e46b8b5b1af9235e3058b1d1add182e2eb860b1ab1175e2a985d71a8915ce26680130c3e15ca2a9c5030aa634ca015c00f001a132c02487c1005523364b1851f11991bd63e980070de9173e1c088c111960ddc5ca45518ea206fc5f7452d8bc213343b8860311ad0f860b6816914a90b2626685f714b10536164814c812b0f8404a44678a5a119a0b0c52d02c1057e2a8815e8a7714ec610456d8a7632f42b68b0f19a9140e29d85cf147e32fa254c4a90a05306660c8502983b12a460e4c4b98323072624cf2b1e79311e7968f3a988b3cac79d4c439e163c72620cf0b1e3530fe76c8618987b3ad47654c3b9d6e3b2261cceb51d9130de7458ea2986b399473d4c339cce39ea618ce671cf930be3078e508aeb37242ba4c2d9b9615d2615cd9f1b6530a66ce8db2984f367c6da4c259aea361a005c00b1ac9308e0058d62984332f42e7453b984214ec6494c21991e32a22e4cf8f0b9118467c685c88be73e3c7c945d59f1a3e4a059c0b31a9916f60598d4a801702cc0058d4e8abf16f469a40b39842175430885f30166157c67e4c218b7a34e260fc5bd1a6d17267c885c8909f3e0c42745039ee6140a60ecf710a052ffe7b78bfe98373db45ff44a99e9212a260ccf4709512c367a28b0c933f3d0c586498f9e82267a30ccee70c31185e77286168a0f3b8c4c785071ddd263e4c78efa982f3a9c5f5ce9317c33a045eace6d17a3395c5e6c5171c85183e70a860e8c1b384c30645f19c2217c24bdce0d0bdd145e309851712f6382c5e68e1a92f725ec71445178a2e38da2bacddb0ae917466ec85d08b87375c2e14bcf9ba616fa309cbb30c262f3c6e88beb1bc12f3e5e88dee976736ec5cbcda5170b363c5c1cd7916b735ac58ecd550c1735042ebc5531a5d173e669856c8aa72c3c2a9860b0bae33d466885ce8aa7154c6904b0f997628fe6478ca48ad3308c2b4461b984215a22e4c61b0b922f3c7cd45c98b923e8a30dc61b147e2f3c7cc4a3f8b923e82254ca3f1eba12a47a94a3f947e3d9a586cb0d1eb612a47a84b0d947e3d924cfc99f1eb212a47a7499f947e3d8a30cc6190a0e3bca30cc98f1dfd185e30b85071de1185e4c78efc8c2b18542838eec8c2b263c77c460f8c1e18545e68e228c2b25ec718460f8a2e38fa306c60d0c1e2f34710460f92f638ba306c5171c7917c62f8860d179a387a306c97b1c5917c628b8e3a8bdf17bc2f88bcd1c3917c64bd8e2a8bdf145c71c45758aea17bc5f58de88bdf2f446fb45d18c3217445f58de68ba32f446fa45c38c2e170c5f58de48b872f446f945bf8c2a16fc5f58de28b7f2f446f845bd8b7a183c0598cf90be116f62a98d248adb15b430685ef0ba233da2b6c5531a4515a62e18b970ada16fc2b485bd17a916862d0803d15ed1006200899f16052b9e7aa8a4d1ead149e76f8edd0a4e) (ReplayFast.packedGroup 6 0x25ee680897a8a2f186c68085690a2e397a2f8cd010be128fe30d8569147e370a306cd010c1930be6808c2e8b7b186c2de455f8c36157a2a9c5690c36154a059c61b0165184e2b48d010c36184c75445bf8c3634042b485be97a315a430d8d0117a12e5630d85691729258e30d856912c517be2b4861b1a0217bc7414b1d8ad2186c58e4a558c3615a452a4d978ad2186c51f8dbc8c17186c2b4860a8baf186c2b485d68a07186c2b485028a6f186c2b4853691af186c2b488d71b2d30960058c2498972b9c62544a995ce12a260ecae718392c365738b0c933f2b9c4cf4c4399e2310a620ccf11881185e29386168c33149c76d86189c6f33c47834e3599e23c220abc157182538ce57f82b50ef1062631a893c806b067401a81a2830b06140c484c29c6305641214e25831e064426145958b22165457d84951c4938be2418b5f165138b65608dae9c5706dc2d48b229c332bec57985990e9638623e6c7d10f9a1322714c4c918de20e45024e2795f60a5c712c17f0339388e5268a409c4320fc6914bc991de2f2460a4e1f955e35965458d649c3b038c2634e1b95f61c5470ccbb70e1d385e73485cf1cd5063658284bb031a290270ac03101ad36d64aa8db49c2716d452588a49c230ae43f282409c1f36841308da29c1b0dbc01b83449c172c0404185150741068657f829103413826667868f1999381e06086cf044538164cc8c6f13a1380e2a789429847315c61184c49c032bfc0c58dff85660a0a6fec821099137ee57f82b50162174a6fcc5690c36175c6018aca9bef2554319893e9beb12740bf8df388fe2e2c5fe4df198a225126f7caff052e05fc3f74ded868237ae1b5836d162137a6041808511d92cc657b80d9166203722d1c5a30b1a05126f3cb05093a05dc2414b7995f61c443a58b7909912b8657b803b07962b822b6c5150ad9079e3b68afd03ce379615987ee9bc714040ec8ad897871ea45e187a690c3217443084c498472c0c545881b1395002e30d8c231bca34fc6798de3001537962de800a99e706ec6954cf1960a3c042008f028c3733c40608cf28ad337942b485a10c35379657d861b007e15a26f1c55f0165207640e8b009bc318d430085609a332bfc05882bb1a31377e0bf8ddd89661222642c6370b5e32126edcc031a59376657d802f092a050c0ce4dd798a20a0256acaff01622b526eac6370b5e05126e9cccf021a33326becd7d140d02e605c893e9ba318d431b84c496f3372c5bc8a391391372e1f583df121537261f783e3121536fe0178c0e84b30b3416b867a846f096411b867891e719fc16586788b372bdc344859b11e62e965d2897c9b771a2c3468b1291e723cc57b42f396020bcc6dac5ed11d92e9e5d38aa09b6713242d58b229b531a1c2fd867e8fe318043f84da79086282a6d2caff03160aec13f4a35946a125a6cfcafb14661b3c4034497892e2c0a4b4c2fd05b90f361e68969160136760198c0e9b2703ec1de84c69b230b6416a86589b1f181c4234d878e8e1b6439e4d7d87ce27fa349c6930d222c4a6bdcaff052e05fc3fb4d79960a05fc6b7c49508fd35b604f84c69ad71d1c36b85829acb266453a4d63949a22a26accaad1a91022e57d87470d9211245ce871480e3022c0384cfd95fe0acc67e4cf78e8e1322186c90119ee242c18684c89aaf1d2439f4d559562353e30389009a6b3cdc79c88571e3e3c8a409c81314b915b60418d348a7736843e18da28947128c28785548a6f14ec29b856c9a9b00f42cf80d69a97392472e475f9aa21d7c6a945b98fb216e2014c0db0052035a0ddcd510376354a689cd1315f9352635889050e7220ec2fe84c89a8b180c2624d438db2281c1c687429a8324542fe89069a7b3c4c79147c58f8a132269dc83b0991327e2ac86e3193d34e66a887571aa534de6bb8d7e9a6b050c10d4d338a0213ca698cda10f8a368a493ceb9124e3aea697c30d060e3052694c331064a3052693c14308513496550832b11d9348e40b8a5c9a430ac415e844c9a3f171c4854d1d83c2078c2614d1b83aa075c2614d1995fe0a5c0b987f69a2f3a4474c4d159aa21d446a94d138bfe241c19887ac889b113c2264d1192160c3448046bf8d7e1af2687cab10c0e159c1ae87ac993f0b343a148558e8e1d1439e8a8f10a910e657e87b7193d0e4e1c98439162504766678ccd023a04842634d0d8d7a1312685c4c90d62342641b890c9a0f1b7c2624d059d623b12038c0711821340e7628ed49a03381c1788e0899ff2bfc15d8cfd831609ea67dc4b316510bfe17f82dc99f30b44157867a853b2bec5da829d15fd33de41b890b07de22ba5d6cbad0d62241a67ac2b510552eb65d685ff19a533be38682d30e252ed65da870e99db3c5c675cf271e6d33a629984c699cf312c4cf884f183617544af861095ab2b5457f4ce58d9e1c2a226c44d16212b5614b8ad499c71ee42644ce1860e334a66fc6fb0dfa131266ecd7f1b290a763858711053a2a3c2e24b5d96ba2c1266dcb05096a32e266cc5b50ff5335e2f588f699a326146684cd580021312669c6b1099220dc4854cd18c0e16d433c4ccb8bc215821b1c9cb06c6274a5abcaff04f62d5c2e9458f8b1e05121c8c39106be1eba664c683175619f24cacb010d661ac42f5899491e7166c3448660903b1ac4264881d11e5331e582817f198b)))) (q (q (ReplayFast.packedGroup 6 0x2c646f645278a4e310a30cc619188517c630c8c408b87170c2f845bd8b7a357a6b0c0b31ac1310e71a8c428c1f38d478c45078a0e3af4769460d8c1a34043078e528fbf183472746178c1a3932283c5071c6d0aa676b8616854b0a9457d82a90fbe2bda1d8c3b118a93dbe0da8f6e9aaf2c1c0ed8d569f732bfc1488d1b0ba538167028b029847308c5814f858bca32f2722c4111f0930866108b049023269c41d88109c5712747224c858dfa3212710c1b51c55387e42e8e209beb37d45824d659aca2c1a687ce1f160d32b66878afc98b3124c656496986323162329c653160515ce0068572881b0c744b44175808e05d2188c40d062118ae2d7862a987f23045a088cb187d162e2cb858a9d2f118c74b4f019e022bfa5e4cbc9160138be7178b049f6f1dac2ee85f70ac1128e1e484a28e431c84582418183b6060413d4b5b983e2d6a2bfc5e30c0a15fa7dac9550c5a250a7d9ce3d16093ec653b8faf8a9e2c127b3cf6715f93eb615c82b517872f0c57e4fab8dca1b8c1228fa9856a2bf27d3caad14f53e965818a8b18ed3e8e5488a769f43043c5884f9f8812102c2614f9d99ee386a7c9c40b1f253e6e25684b71ee53e6618184c49f2f2c1c57884e89f2b20d470f4f93880210241f9840709862c0c58384cb151620d453a4f91960e152c2744f8f960e2a443b786ec9f1b2bc416e4f8b95162c1a7c4cc5714e93e1e5838aad1ac93e1658384011f072ab43764f81960a1abc7bdc49308fd25a620489689dab3b5430b4f798b6a1cea7bbc4c50782242a7b7cf6f1605012e0258c0e9eeb129c2aa4f7385260a245884b558b662d527b8c59f0b420cfa7b7cc6f0d9a2732363c6c70d79280e508883b14053db63a587409ecf0ad43124f6585ae0b2c3a24f638da61afa7b0c1d91ebf0a4410f4eb58eda3ad206ec0dd167e0352201c403080a130a7aec28f043d3d6e4aa89429eb302ec05e84c29e77149c6204dbf9c8239220bac0af02ea36fa1bfcf3b06fe2c427abc5d70c162b2c0dd8d3e9e833d045f98b009eab130c05489791ea73b8419f4f518c3e2c044bc8f4f92aa250a7a6c05d00c2087a7a5caf700fa037a7a4cec11da338dc768850696a7008400c8afd15c602345a94f4780d201b410f406580ca01ac10f4f4595ee197c5cc866099ef1d2c67b4f4398a2255458082ef074123ae47488eb13950e361c684c89e833ae41de8eba9e7b25d45eb4add95322b72681cd030c2d0dfe734837f1cd53cee735837b1cd12e067348b811cd52fbe5f7861495a321945684f3596823cb64bf85b5115115362a68afe929325fc33c47ad92fe25544a447ab8f5a2eec3d54f098c6217843b58f089e5705e40be84c28e1b2bec2cf87df0e1903b607684c680cf086c03382209e4b2bf46c58bf51e4336546d54f1d8a6a20a46decaf7194636f2676c99f1c6a33b25d8c58517621b420dcc1b903493c6e4a38bb1127936d65488db49e2f36d45804ae384922b8a788cb030d96272a785c7470dae1d0a784c6050ac10c461c182e3062225a2783cb03151a3812782c191001a0c640188ef09e0700c419f4be99b622fa46c58d949e030a0c59f827a9dff31bc5034efd92f22f5a77dc1cb16113be657b87d91dd53bde5568ada9deb02f46074ef385c60d22778c4c315ea303a777c5b31ddb1bf42c881448a7714ec69884c88b171bf42c54eeb95ee256c2cf897c9dd331444ad8cf08c571bf4315445f9e5e3cc422c845e8f9b36843e68da29dcf2bec14b8c0a9d0b3a1449e4b7586862dd41a04aeb89262baa58fc493163d3b96021804f01a92f8e628895517c62c0274bc461098e288c74b4ee3878e2c42028c0d300a2131a770cc5112853b7e76a8f270c2e3b7671a8f169db72bec0bd8ea69db3020c5774ecb96ea0e9a764c5e90991308625d8c20989b020c0428c4c9d7f18244804eb792ea240275acab114f93abe52684b3155a2822755c2ed098d2ede5db8b029d5328245de8a02810f2c0c5458999176d021604280869d4f2bec24e8ea6963f320401b8b1e976f27345db89d29d4f00ec0ce4ea3806e2bae1898aea9d4304ec10d4e97800613221aec35d0e813a5607180ed164d3a4e58182ef16353a364208a5c9d1716144ba8e8590d22e8a741c9750ff52ce657e8243167208fa740c1371cfb0a8410d4e7b87963292738c13b084539be01b83cb1cb139b65258588962f25d458b4e67806e131a732c4c50dd621044318a5c9cbf26645568a7c9cb739547398e7517ce39045e74cbd8c6a32f26abcaaf14e1036606b806501b1070e3f18d56837f35446a981bf0386131a590c68716411bbe54686ef05de2c0a72cc2ef09260cfa04cc19d0132302a5d4c67d17521a0272bc85f12b6250204dc21b0136087a728c2e9068d391e2da867c821704240858b109c8b2bec2498b030d9e28dc3864e43946e0c4c5fe498b960e13fc4c54e3f85720ad433f4e3d8a9e152c3b14e3b9606124c2e54e3995f6050c0198dc382fa0672425cb07155e212a362c6c30d8a2c0c280814698cb2c1c6e1841318ca2bc26e1cb070a0a13bc27881dd0c3d319630f8c649b7b14dc2818dd3196d33c619e8b7d0689339e28283a2987f13ac26442f396022a441794ba796022e9c4774ae795ce339a60ccae71831149e2938c3e8c2b33c42938614931f2b9c4c745078a4e141a60fc61b183d) (ReplayFast.packedGroup 6 0x2e764ff8bdb14012de62d688cb114d2cee21a8f1e948f25e436947b38fca1b8c3d948e79e5e3cc45128e9691932a2c72f481d960a33ec5ac8ab48ecb409438846d39ba2131443289448d8b1c545ce87128d4b06dc102881c8b4f0e0c58080a9018a03340008975204e169c57b89550c5a3d6c4a28a6f10d21a9466f85e319791a9658286a516022bdc2f18cbc8d4b131436286a48b4f005c1c18b01205a215400080cd018a02a42d39027160a135c26f801515fe1b4c58184931f02292c5948b27151e239c523835311923e143cc8e8b098a40cc5628764948f291c2da88551606124c5938353202a25d46e68b411086229a523cafd0fca3342464c771148d1d96434876511923cb2473c5a709be033406286d31606005400b8f81151e292c57f8383204e25d42728b010522239a523ca6f0ede3a2a369c6d312ea180c60246d395fe0e0c58084df09ca169c4ba80cd018a409c80d8b29149a11fc54786d301620a4481548e795fe02c4815485592a24002369c4df019a03145948a4d0b4e11fc5478383160240b4000902712ea137427285b503861b4c5168a310eca40cc59d8afd134640d43a586df148e29a481b46d38b4e16d458284df019a03145948a4d08fe05fc547902d000202a41c1902712ea215447386cb0e8e1c443a0803d0da613142c588691be23f62473c5b5038625d458090330d8640c44a18f3d12a6252c01e87110e961d343589021100a338448348558b4e16d458284df019a03145948a4d08fe05fc547838316022a2c81680010152409c4ba84dd09ca215436587470e221d0401e835f1e7a29b45a74855a066268c3618b3b0ff2272c57e88e710aa1b0c5458a6f14ce329c6a08b7919a61e9416888f891cf169c26f80cd018a2ca452685b5002e00441c1902708fe2a3c0e1902d12ea2c0400a8f55128600f447387110e961d3481050379a82334a81ac5b512ea1cfc3a08fcd0fda1e942e389071546299c31d47658b6a070c4ba8747168a1d0415c87e50fda1b9436987650b8e3a2c3048a67120d40c63618a6f0d49406e8168001019a03141c185a7204e2c14580901b12ea180c602501b99be124c24f8975203616d454584dd09ca05a44d186c318ee301430385fd15fa33dc81887a514961d0280dd033036a07c480d503392ea3a2c2628a6710d235042d18cd290ab25d415c82b50b6a19e4184860319be40c40b488691d16168c5338a6d19a62154365835f169d40c62da82b91bca1312816c4df019a03142d386390002409c272902d0ba60ae42da8de51ba140be36f87f2a05b0a4457f502b8ba637ec15c8afd156235ac5d690298b5a1d2c39f5027960a137c57d849d08fe05fc57f4f5398a225446524f3d9e7a3d4a764cec9160140963a4874d0d71408e00284c8a0432c04358897915161acc4778953129620844028d410991407e0328f4aa03b01f4070501b893e124c24e8dfd15f5406657d874b0b1a386a80bc6b11f7617fc39c50159606051c2499010a02709241105011813a3032807ca8f15ad40267a286590c724022806c6030cf1402e15282b90505402615285d29d933b2435950078b5e3c625d3cb0112222e9a802cb05093a05fc56b500382d205b437d86c30dba3fca653c9a3148d169e06280cd0002169c26f80cd018a2d7458284dd09ca124c58189751332301457f8cdb056632e43d28a4d0b11169e57e84df0b4e137c5ae8b051332124c58145a795fe2ac45828cdb197229344ba8843180a162450486050dc21b6c51c84c510d2169c653500192ea271a123c24d048e2c427a8c017002218b47a84fff8ee215da59ccafd0492054c59c4ffd8ede1dc42624ffb8d921edc3a386f89ff30ae43c64ff795ee0a4457b81051e953b8e1e98ee29feb1b8435e4dcf8c6e3b4a6e6c24b00fa3d8263ecaf71dae2e6463e4d618d421a9c4e24d5f9b9e0a946e640b39ac202cc5b18d46816702cc6af4b639aa2354c5b18d3e9d2f3cbc74b8f309fe7315c6864ff196061b3c4118fef93923fb65ed89ca9fd7284c5808c6f0bd21aca7f4c51915160e9a7f3c6950d3613227f2ca4d14813f8e182835509893f860e6840b02ad08665b282189fbf29342598a069fbb181c4794fdb960e26645e342f985f20b727ecc49305ca0cfa2c7c8650b1d32fe583861f197d33ee2038cfa9faf2c0c4e68bcb13a11fd63fa8b069fab178c2b04fd3898e2b8c04080ab80ca3d1c7a680aa9fa334b45ad8afb1ab635740dd8d3f161d3f3e4fd8f1e9f9b0ae42da873e947b2bfc51e87f69f972c044ab8c1499eb33d457f4fc995fe0a3c68d8a569f8f18e449e4c878396321a7e2ced11f872fcc7604fc195fe0a4457a8a5690a3246c4284fbf95f61d1c36587129f7b020c10d4ba790422e9a7ddc6b1099220ec4854ed79dae2bda78cc7e50ab13b5e2f486870cc137f65818a8b18de381404386cb1bf9363e4c28d8e966f088459b82229da725e449e4ebd8b22198a729cda104ba368a1d4cb0107522cdc1d54e4f8a261552615caff14ae2d0c1414c2795162f1a5b8cc2b184e36846d18d991b1a2dc46c54e4d96062a344e54e3792fa0c8432d4e35852207641434ded83ca37ea6f2ca4b157d2f1e5838763178e29ea621ca570a9e2c12620caff03163792515ccb70a6a14da383c2d9059e1a02092cb030e9a1d2438387470d6a132451581249633)) (q (ReplayFast.packedGroup 6 0x1d02880c9550cb543e658e90f8a1ff1ac42f48aec98a7206c62950fd84a6131a87dcaff0396380287ccacb1bb614d24c4c98915c943de0db820521d143d60db8db28fe3178c3f850f1a1e2304a879cb03036a07c43668e04a1e3089c11050ab9606208485550ef903620fc52e4751974e3b221f3c3e717410e263a8875709910d761c4835c858b04dc7f0425d903631520b0cda104ba368a0adc2c302b6058416250ed964238842d48bab97561a0a875c5a5098943a66378a0914a620e436d84c8a1cf182412250e5826e304a871cb210cbd438616582d70e7d437e36d8a52a19b134c2644d2982861852130c261219a197a145c6211a521322020c28b15fd00b6016804085170a2c15682828cb30b2c32c50dd943628845894ba191562e8445750db8ea2302a7d0c81b1e2d3d5e51184c89d9f23042644e7f92ea25126fcc843130a365e3038ab91201306e60d895e9b130cfc1a180fd1f41359e4aa8d009abf12dc6f544f5960e13d428e84ee9a0318b452cc9791289186e4bc8fb48c2b146454584228a6b359c29a8f568ad339fc29a8d671abe185468085690c3629647674b9b9ace14d46fc4ae797362b9a5eace7f17a9145e6b385351abe145a51fc5351ace28fa61bce7f186d264673f89908aa714d42a946139cfe14d46b38d5f0c252f4629a8d6717a12e5629a8d671729258e29a8d6712c52c7629a8b1c94ab14d46b38a549aeb14d46b38d968c1714d46b3860a8baf14d42eb45378a6a14da565cd671595235e6b3853511ad30966b38c248017359c0058d751b11213e5cd884e92bf2e6c4af4e879cfe3a1a6b9cd671ae535c66b38d709d1339fc74450d9868e15c407c8ae29b23364445350d7930a43562d888a496d7210c50440418082303a278cb0709e22dac27450d395762402868c6d914262f4a671c7b719c5433e019802aa19b0f3419f50cb8272304a2f7c1430a02108a213c14f182504a62118129084d16fe6b38e7f0a6a16fc5ea8be90bdd320e5608d8a82a72bf40a98afd04922ccc641823ea19300dc06a50c785e22c9a862cdad1aee2e12861d02b21832a2c0418b00972f2e5c2e14b7b95f600ec860433d96f60cf2860cafb027242fe252819ca05b04ec81650bd8a32106441189d2a17714641d050b992fe391a07dc0fb0142131a836c601215d3e8e411906c9eff129419e4f7d9f462c1a6b4c14320592fa65c08e5497373df455d8f7e8f7b366c5f442618cbe2e6c33142538f7a094c57e425d84c209742634d679ace076c6b450b7960a12745ae4e2d95fa36346cc8e2c83b7076c57f500f8802403a5a8cc0d16a2109a85ac60f19d542ce5718bfa8e3f00e41b78b748e331c6438f8d7c99db3b1467650b19dba3c9a857c86710d21312847c205036e31bc5118b030926423a856c03f067d3c0e1e58f02a1572c0c50889d2a15336ec3eb8eeaa14f2bfc15a8f590ba542761e5909c828f2c0c17781469927060c6495097806a2b7c84b50a592aa23da850cbb312f52bae263803715d5168658182ef214100fe2d0803f15f5428e57f82b51eb22d5a850c4ff1819427e1778346a13b00dc1a4509b8c6621a477750999802389423f509795c6131c0408222a12b2c0c5088bb6a12720e4455509187c60fdc754508f89fe0bbc1fd8c0ca11b36841288da2850f0ad40bf82970162152c1434d2787f61404693508b87ca103c75441d383a62bfc2a7901aa11320ec754840f1209421e24f8bfca10b29742625083817a3002840c13b026141fe29a8cb71c12175a6decae30489140e29a85031b7941f66c08d950e250fb61ef83ed1d5141ee2da8985116141e64bf88b0a0ef185c730498b89fe0fec4c58b6b09e133b676a8cec9a4f2c0c24a8d26a0eb021410d42578c3a095c6f55073960a152c83345038a063822838cc011c5d41be58283fb0a96331a836cb0112a22a82642c865190941ae5818515092a050c8188c01085141a6582849307f638ba833c17f20cb12745fe50638216048c33e4c878316321a830c085010623ba82fc2b904fd2f4e5028bd3140d417663786cb169d2cb657e87e51659416e57f828f15fe07642ab4db585e20bbc6da411382260de41f84dc395f600bc6e150599cd22d0473550578b8636ac6e04c3f9cd230fc73544e58c7231442dd44df89ca137c52b505585c6346a824d04914e141464aa90509b6b36d458050538272108a034c3a300d20eaa828c5ed11ed413e3a8873ca09b2c042f6904a8b87357c2e1497b9abe25ea2e8cd5f0ba130b66af8c2c8aeb357c2ba45bf9abe16fa5e8cd5f17a117be6af85eea0972c0454888eca0932f1453d504794fe36ea3d6c62d0f59411628c8a7aa087124c5824d638966358a820caff056609ea81fcaff03b20a4461544fb89f6155281ecaff0a96406a81dc28f190d40e655786e11af9261e4bf8986a06b2bdc4b2859f0cb540ce5838a9114e926be25d89ae8f1f1e3c583503182860a3c68d807b043534de6d78be917ea34da816c515043540ae28c8a8d043510062008b049edb16b47b646b78d6e14945005027893e124c5a75021960a12740bf847ea0372bfc7008b3f19f92d564348b548ecf35443b38d529eab20dc4888a649e7b39a44658e6a8e272b046d5463f893e124c4e4438d99de0e34389463d8c7e18f470d4cd199a21f9274bc4fd0aa9338643485b31149) (q (ReplayFast.packedGroup 6 0xd0a8dbd0d112f22f4c7ae8cc318dd19fe4bc867ea36b333c7f38ccca0eb146483a46278bd617fc3134b8d971a13a2081c103162146ce29b8b0ea36317f434251af9cee35c28d6cea517c146865098a389bff2bfc0b98dfea2e33744668516f98de369a89dc5050106087a091cccf0246333289bc51b226d0de645e8378a17f16d43f28d8ea06305cc8cb5003960a152c57f4f2b805a130a782cab910862e7274fcd771afe2e0c85f4e9d9d663b120e0cd510382354a4cbcd7712c642846418d7486f31aa44cb4373922a242212bc24706f20dca12ac25704aa37aa744c1f103563b2239fd16f1aa1171679585c48e133cbc50a8f308d9b1b3437c42d38b521cfa092c70905a604921e0c015001a40c21d8c3c10761371e0cd8773200530b6008800f1e091836616860c8aeb15d43064c2f985a30ba427c575185d17ce42785f28bab213c2ea4c379d1230da6b9ce891d3d35c67448e9c8b7b16f46b940b3816635ca2e8cdc70ba135766ae8d70a13342645825139a3422c1a346c68d160d44860e69170a1df448457b50cf933643ba4b4c96915f542f689d8b00a0fb44e4583428783ca0a1a4c5c98b160d28d651a90bca0cf419c58246a5841a1a9267dccfb160937b66f68afe9f9b10042a784849edf07c47b74c27984e2c1a7b1c2b31f992ce659c8f1e9a4f349c5814f258df63d8a0a4c0c1029103ee83e8f2480db01b407d4fe384ea3f8a5d9c17d219d25ee5d9897a99db3ac467651ab8b6615628d4c5a90cf9469e03b821aa31301dc574411d999e33348c4811ca1bb437479851a59d8a3a94758445380f6114a4b3c96715b940ee0b9903a9aeb35d44bd515da2ba3cba8d1ca1b1e6146765d7806104853b3e767885aa32336ac5cb4d039d66340a83ed19120f90dce1b98ae2a1db3a94756485b8d6231bc42d84c8947f07948688a3f099200148ce4f5d836e43b251fc6b115da1d4404285e90a323d74264800515c5170e51f85c2a34313fc30f84f0a33f31bc504467f8c0e2ae46d4867f11e631bc5e98a090db620ec590519d95be14147e9519b8c6218cc26251998bfe24328cbcaff051e07641414bab96422eac59151959e3e2c0c786892b15cd26263f68988a3272b2c5c1513583e244d2828ca9d20a12ece5ca8ac117653f4621985c6959f25e44c988f912222c82346cffd20651a2e3458b210d1a1b645678bd29d0f180c47c485b9076208442d4bc395fa2ae430387e50dc62f0a73acfd11ae12dee73a8e8682f32bec14b817916f546468c58daa945728ac2818d191941463e3748f2c8bef333c66685f7023946362d6873ca19f02f4867518b97ea3632735ce6b12f52e4e7978f31138a118c2308b92a31300147f3518795fe3c042e280b70ac5461641c83e7141143f67958a5684a336846d1825121f9460e50888391411460671084c8a2ff00cc1a14f3d841a06dc1028e288e271c4c57e405580aa035a793c60f1e4d196e01f865a9cd72ffc5d94e699cd239ac79e8ecea2fb20fc709517b8b562ea250cca191b750b46168865aa2f328ac2818ad51941396e57f8af50ac92e067438b811cb542fe7928ac11b550fde57d803b217d0f9e1fb83e69b8b37142e84b3b95fe15340ec8c2a96732cec21e8b5091ef208447b41539672054a6adcd5b1ae145de1b48e50a2eb0ad43f75173848e087a8b8c13702ad45be2a88d52a2db17948af4e739ce63a1a8b5cb0715221dc43b1516980763b9a2fbc4eb1fcd17662fb85d8a2cf15f4637435986a60d645934b659d0e36547398dab16c90dce1b98246a2cb2c3c565516383ba077c261516192a20a028afc76b1bc138ce57f80b11c6537061b4830e96cb39746e085c31c9108f65b2823ca2bb44f4798515b8db6284c36687b70df12d2e10e8b4b043d45665658d80a2af072c4784bff95962e124afcbff12bd45567258e5ca2a702145fd4d2f9ce63a1c74c46838d0e34bc34151518b521cf28a7cc6f140945360b080050a75452e6a88d53037e134c1c44f259b023c9271ccafb051e38e2862c03303393c966c58f251b2a43128a4cead1e91451e6e085c2a28b131c30e830ea2872b2c6c08d94a2832c1c7fe878ea27f14445884ceb81fe2c42595c34716560d12201c4031a65295652a897a95cf311476e8ceb15cd44f62308463098d44ee4118a8b1a4925a63a386cb0e2107e60fa81f9084502be02380af12d13a5e15383d31d2d302605882911811163e2d2858e9ce32c0c2808e708bdf17bc58151398a3a44de27c84ee97ab2f3c5ea47698ed21dac262513583561ac42fe8992a26734a4581513195ee2c9c06f80f90d2d436686c8bfaa25f216438a512d8192031c19f42539b42094c6d151179076445a895caff03b61db47d4827aa253076c13d512786be2822046c08d098d44962da8de4906304ec60947198e3233da409c8311025448e54a84c8918b39a44628e6aa2431664344865ca23f0acc57e511d8b2238da35ec6dd0d792d465a88b02a06f261481b511b8b0213242d48928a2332bcc264511794462802460c8391182229a88ac83b1209444e57d87470d921c52888c6d9144a2f4a1adcafb14261b2c5e9835b0add2b4e5698944a21f0ae4780510d95f61d2c2cc870ea217288c42d50f7977e43da87ccd3f21f144260608b4ea20f25fc4a242d185a2197a882c1db14ae0a3c57f51038712) (ReplayFast.packedGroup 6 0x1d864898760a3ef018c26351f5893e2ca288ac6b1222a13227f8ca9d1fe147ce3038afc91ab2c0c63789d1215623527f8cb0314663fc28f8ca91129147be33e830920c902ae57180ab098d42060e69080a09b2c1c545904c8f5b42bc3d6411f95c6047c12346ab85821aaa8f6c24904962baa3b0c90f0d6216743b04ef79dee2c1a14fcb11048e0a7c10f51eb96062edc5078c8e9fdb3fb431f51e992fe42bc49e4045898e18740228366a3cb171c48251e195862c4a12fc333066e2cc212dc25f04b6131a3aec75d0b8d477e5788488a26f101c89b4c919e7e267a2f4cc91126617a47a247618ec21c3a8eecdc90991296e52d890ca3ab181c358883b15722432055c07d0155468e2d184c4991f2c0c6478a311606323c54c89caa2ff180c4805167893e272a832ca0d141e459a0bbc17720c927260ac8bae91b72c0c46d86b10d962722718cafd0a4a38c2881c95115a22512790cd7f1e42451a74bc4991d2d3d765ad8c031ab538d63758e8c97bf152c0588bde9b5728dc59446d5849236aa35fc6d50d7d37de34b80de831b12ec0c68df71481387e8d18f2e9bef061c2614dab82822b625efc18b057638d25dfc3fb165128164d38e1e929329dc5ef87628bf736ac2e8447794122efc50243818a063d7205cca4d070202e425a8b0481732c148e980b8834f39dc61b40b995fa2c1c5578afb07022bfc0b98b050bf611ac23b84730a9e479453d8adb1f62269c4d48b0303b61dd441a90e9215e37dc0d38af71bde3d4c05c45fb87022c1c58284bb15f62bfc0b98afd0bf62bec57f838102e62bf487481a71292440a2fdcb0318d2343c4cc89490eea1dcc41a910505720aec857863912fe16c42fd5169a1422fd44cb513397ce3902881cb0515f62c0c24a838115fe05cc14790e90286069c0ce856b04fe075c0ea802518021abc6bc50e995f6125476245fb8bf622a416c8ba89ebb2d6c6ad4ec595f60a3c7624c9fa2d22bea4a4caff15f6474c6878b0703b62a2c4cc8bc70a9e15aa3cec823111517ee4a485fb0f3a43a23d7c3fb1f011e9e57e86e3193e0e463d383910f5d07b62ef81ed03de1b421c8c30b07213b160a181a29a53383c39f4a3f947e3b1218ac31522fd2e2e28081d909d11b4658286af204115fe30389068ab33d7426443b1857209fa1c0cafd15f60e045828ab90dc6474c5268b0715fe05fc1d88b03092a156456484731a523ec453d87750dd60a3c0a18b511d4e068c2e5911715ee25546fb8e8904e60a54881455995f62bfc0bf86e30afe2bec24a8aff02fe2c1c3718ab910d60f446bc83fd051e38e48ee8d1b050620d415c85588aff15fc57b829702860fda2c4cb070eda40ca2bfcb070afe25542c486eb0c6639fa1d8caff02fe2c1c52686e315722b6c7c38b9d1592076c3ba8773076244142628639051e15ac61582b90c0e16bc4bc867887030e0458391d316090e061c086d123a62c12368cb0515fe2bdc57e857f1562255457d8b8b12ea1b4457d8aff02fe2bf457b89551592400c73f913315162ac44aa91e11cfe314c53a8633106944ce31c8b031af20c5c18c8fc88da33d6c368863310ce400c8ef849d106a44cc7d8500390d637d21c0cafd15f62bfc1c091d520062c145838ab1171611dc2358f530da221a443388351f6247965459132a3ab47a48ea838115f62bfc57e91e5160947a68ea8b06a3cf3a641bf8e72a3cb2ac45c5817f239a441453b8a8b160612546944381960a0e045818afb15fe0a5c0bf81431d4d478e5648b0687032bec1c08b07160a2e2c24e8afb160a2b2457e8aff239a05fc23f8319062e3f228f0c9550afe39fc3198c56a3bf2c1c62b8c268723281c6be8391099147760a18aff051e12740bf8b0708fe188c1fe8c0114ea3f2468d80530a322a4410d51db9a363f028eccaff051e346c61551d78b6a2522826cc57178d1ec64b2904c8be717ec3d845c98be617228eacb0523a72bec1c08b0307f612542f751d192aa18b473f51cf92aa441a8e6c639016233428e5c7570e7913c67b584f10a02465266cc98519b1472642189851c25462e5cb918b0b85471e2da8308a38b324c23f51c3836a3d7263dc6e918f616ac37851c19d820aa28dfc9e70e7946f63ef8e60a3770cbc47c51b99d860aa2574c3c7048d07ae0f58ae899af245466b438195f6400c582838112a2217c8dc50e582f64392162c17b058946e682d90f78c7243da5a1caff02fe416c5a19196a20f18b488350f792fe251279ece2110b52dae40d8e8c93670a3c4d94acf8dc635f21c0cafb160a2bfc0bf849d2006416c1c0803b18b62bd405a86af082240821c0cafb20062c1482d838115ee18bc4aa91068c232ab45b545d58baa184247bc6e31e0911d687b8f3c87032bfc58291b9171611d4209841108020e0454e8afb149a400c8de8af70bda46ec0f290a30c5a2bdc4aa90d112f223dc15c8283054a197c3348ace91ef330c7ae86b111ee13228decaff15f6076472d51bb960a29348dc8b8b15fa1b8c78251b9a0062bec435902115fd41b636c8a00980f41b44a44a3fa35e3ac24d9cf59180d26c663a89b11366178c476438190d62c1457d8a4d20062bfc82d8df520421004208841315ea2bdc4aa905b0c5e2bfc0bf919705720a3c0ec8c2b093a25e433f8cc315fa4344710885b070228fa2acc273052a15621c0c0390702))))) (q (q (q (ReplayFast.packedGroup 6 0x358486e40b988fa0c8c05c529395762ae43fa8afca4ef2c142058a40a49b16d4525878aa47f00fc3314c61863231822b6c2a10ad9486657b89550bc647fa2fac5dd0bea158287cc50321f12e6e28a924c8a6b2e6c29a8afa889b12c42264fcb9f960bc419f518b960206ac0f886b111dd42b610281f1236934c65608d3115f92da628081d911e12d86316897911f12af618990ac9367182490c471f946e1c7a2dec5bd1aa202cc2af8d2d1a562d846a9452b95fa2af429543d79602255c1eb47618ec22bea278c4f1160d099e5b482668b87462c2e148db91b2236a305c1cb136509861308af681f7182c07d404b8022012a7fac1691fe94876305921c9c6b05bc71a522fa4ee39d2916d23f160546269178afa9823077c6085137933648b20c6c18d16093a5e1898e969f4744dc583417782ee2c123d8c7b116013a261028e88931b3e8c58044e7960e263427347ab8f562bf20f5c38503d5379e6f38b048abb1574580508187fe42024b3c7dd12cd073e0e7918899d333a475c4f5d9eba39d27d3cfa7160d4a4600e8019037d4a3e011801f037d06be37281af0e81316e01d8c5aa51b00f406b480d901a1bc26b6c519151a430474041a3885235b40d1528b98de132441d8ea8a5132c0c0a192888bf3176c2fc5289894a172a5accb0514822d645945287960626645468c78a5034a045835285892615c2941c4931c5d4a0641a884a85530aa47608ec317e63a445f0527f9486148293eca491b7549ee58284932131493e9278b00a4f326647d35277983e2c147ae92371a56351c69f84bb02ed49d63438f44a4e73d9426450f190b2285a133c26704e243c2938cdcb0991353e55c8d4ea4df13ac48f5047950a411a936c6cb0add2a5e54b8a99162549ae4ef8900a1f343e48b2526999ee160a2f4c5e915ed499e47984c8a4cb38945205263818204dc403494992922c1a930caad1215497e4359238a4bb233c29043078d0e0c1c340525b87fa3e025aec86b20862d724b9c86b216d246615285d2919b24644b988cc88a32c0c28a8b0305ce114224dc49b1c9d496615290faa4af081492942198286145410c8d6899d33aec7a08ce8a4ab1b2c702438da48a0e32929cb21099217f4340471f851e1c7c7e94d6d806a35b2928c03f0681493e17183a2832b065c0ca80d6a49b020410e524b893a2dd2924caf70b3e1f744be524792fe24f2086c679021a1a1264fcafb093a327a85dd0bb14f5491658186cf151a31da6decdbd15f933fe5468a748ac72bfc2b18f5919fd061e5828187082611f2921cb0509260fec5ae4f8d9f1a130a0f5c07903d549064ba8aad1086344291fc6cf151a274284fc493213d0f961f283ef114d48f67178afe9e2321ac88347fd9e221ff44e9523b8c3a09545a5c08116952b7e361872494f314642828a78946f072c1478ade892f28dc24b5239960a127c23f52379ab6300c73a5235951e11fa8c7c85f231d48ce208841309c6396a8b2cd3f15f634ac6019164821712ac258810a9f7b0a4428281d91f7948c60ec8505013548be3ec9112948f05ac0b38169148d48b640c8e8ca45729348344de18eea3782914cc85244f1e64262459b95ee256c2cd507b949641ea912cb070eda2abc3764bef8a962bfa309c999160515a63098bef0ad2488e5f98e90a443292c5ce521f8d62242a17cc2df05f11efe58184c705d61efa409d0af1025487607d914699d70454675521b92ea299290cc97510a520064ba8800a42f3b0c7684e3785d20d221d2ce3719ed018e1d283a301c6131c00c8063090120264bc877686fb2a54358437585a2202212bc2490496095c1ba837d098d48563678e4ca4271bac40784c49bcf12ec1898de6a0a72c0c24a8ecba0a62c0a72fca8d1cbd366e52684b30dbe27fa228cb03028611421ccc399073e03525abcb050a9640822e2c0811e8e0eb20c2caff15ea2d5c0f785c48097061402543a596023b2c1d249b59afe38b46cd8d368b8b2bfc14b85c491ef1b943718bae88cb292c47b416595ee17b44aa865e82c7058c0b2809f098e119426989b491af152c7d840fb8a06307c6a38d5b1b02235c07d85c2a42331bc83285ab0cf9123e2478bfc98a72184629518b92c6462a6bacd8d1ae9437686e8f2ea41f26142fe890ca41b10041fd8a749cfb01dc73e45f98bf21582608c00d0c3e01ec608457f92f215fa0dfc1bf18062bea905cafd03a2136c120456583b615926eccafb05423762869c84321a54826421898511491ebe3d78b04a3c32bfc15a8d1d16ad3a7e10781f718551fae3f591e099072c1c2a58cc095bb2bfc14881cb1bf52b2e4a98adc8b87140c60f8d471ab62c3c5658e9f1aee258c2e18c83172d377e24e8ddea40f38946044e539ca604727f8cff1160540d62f19034a40b1b540554e7d828639f222dc95115a20a0222bc45708b6042a808d01108453fd63758ff4a4071eec67152019606208484a51ff96423d128fec9911871259e5188966a3f7093c37c51eb8bc63d1274bc48d06db0db4593453f8a7e3a5a0c6c013002e063249fcad1127d09561b4836f04a946668b18cbe831b104c0c6510396061b2c5098b4e991f2c0c6478a9723d5417655c86b12332216a12dd05d10b5095612d8254922725e4881455d952e244c7d143dd8a460f742ae4b6b93362daa34ecccf0d3a33328fcc74b0e21) (ReplayFast.packedGroup 6 0x351c6ad49cf939e2c0a8f5caf712aa18c48f552f58a064bce3168ca285bb0c5c16e52f1949a4ac2822c083043e44ec8224cf19dca00dc67852ef8a2a1b52976c3191e0537fe0f28dfe821b2bdc08680da9db3021476c5101a2022bda49acaf7164224d2975c2ad056e2c427f7cfef16054ba6281898719454b9e5269066a5cb07143a78afaa5c7072c14885d29bbb0c4c6ee48339066205484252e192aa39fa96fc74b0b9936be6cc8daea5bb1f8c3f68b129ff71b5c7fd52db960e079495f455b8fca156a96cc63910a94b5e200847ea19b1d9c86652d59aee2b0452a50f5835643d2969c0b515ea1abc1718ca4a5a317846f052cf90d60c4c70952cd98a2250a727ce4f16094b2e6378a0aa1eb06d487a417782ee2c12964c51921820e8a727c31320e505de25d831302ed36a618990668d230f2472744779b5231bc23b44bd897a1a4483252c798da37f28d4cc6f20ca46a245bc5ab116d4b1695788a68af320ec84590910af1394672884c6a587161458348af92b64002167c2cf115d460e4cc9182a583181c4bc87ba9a2f2fcc68b52bf960e149427352bd8a263dd20b8c15502e14aee2628ad1226d4ae675c83b31d75493e1d783f0a4232c040418505249d2ee62048f58939f274c5dc89ce972f12ec7214b95972a2b045cb5013a42218425f6c36906de3f4a01ac1430069032e0a09012804f032c01384c287ef2bec0a183f68f9b42345f687cca56f495436c9221181937762498ddca56b124c25d848887732c0428483b9074148fe1a383cd2569098691f8260a56b0d0c01f8b2712f93dee37585848ebb178465e475b95762ac427741b98eb61d7201cc0390371068e03381a2884f3dec5824135826a109a0abc13b02ad363e2038d8ea56742bc4ba88a4a5632a3c52052af861219f416c84c88d7b337c35e52ad85e20bbc58192ab98de26644e652a389762ff24d7c313135d431612992a28f9f124c3e74d9d95f6127460081432189126e1e7849a9003219c4004c5b98b62bea5a1caff0a962d0a0c1c18306323672954c4c919ee0b3c3a04bbf960a124c5df4fed892e3fb2952cafb0b3e367a951cbf50f9a2bf4001908d098d16963a585a50e8149fe2d4874b0d3121864c288431a222404374860310c241ea92aca2520d91d56469875524fd338e0ed81e51659189e67186b10c4e1322928cb0715762ae427781e515f948562ff8915121945e605985bd0abe307c69f91791a5547ce582831f1481230e55c8843140120260e88ad88207181c55c8808809f013c07c88c30205151e5838523160e151c0f284eea19b1d7c86681be822b16d44c287e50c0e19ea081c1150205155614d8554a317131441e9084a24f247c0018ce8a1970ae43fb50618d6220dc90d4d8f893a363a820c49f15ad3abe55d8ab109cd363e1898ddc8f4f2bf455c87a69a47020c9184c4f9466214245bc8b90de121ee2618c012195034e24e803b01a514ce4f08f1e85db0bb429983a08ddf0ae43f2824284eb1824303823e84db2184691414592ea21a437789450dde09d4434884312ea314445b8ac9160a05144cc8b03092616cc52588a50626403c43d414590d2210c4ba814504da3abc4348275116e2b240a2826d160a2bfc0c98c4f1b1e3144265831306e21bf457d9005165602fc8ec4eaf949622926e7d28f1c2d363e4218975149622c2627c8b7160a2bfc0a2819304da2b24434884312ea363c8208dcf15f6363c45b8b05028a09b45648ac5158e1bbc13a88691d5e313c8e44eaf955a25d4421929d160a2bfc0c98b0323920c4c5fe8df51d5e48843939210a08322c437883131939313e628831306e2427c6278b009b9f05140b5816719bd363e582816b028a059c24e8cdf15f51ff692a84c8828b2bfc5828c510dde09d4434884312ea2ab42d98a4b028a2294458803f06260b541b8887b190233c424f849d16060bc457d859115ee0a443fe8b3d19a24a7457e8c6f03962edc4e780c121851ff6581808501064304830918b0ff9325e1de8b16978b0ae415991f30cf122de377816902ce3a2a43ac27b208221d211ec23d175d21ee45288b1028a0dc492844e383b6138a43ac2b91b1e2bf2428d21516051bbe0b581691ba116165568fa7178a29c21abcaff0522346c3f7405b80f2016c1e586ee84eb292c4348dcf04ea25d458292a515fa4a8c57b912715fe21a44218aad158e2b14564858502fe062c57d85b31162325c54a88b706ad161657e8aff0162161457f80b11b4916162d98c97057209fa1abc7e10dd217fc428890c84eb25d458292a5224e2bfc9518af710d2210c556827504da064c2c2900111622b2443a887b06ae210c4528afd25522bfa1abcb0306ae2bf457f80b10bfe243419882bf05221fda1abc99906ae1ba2954c58b0dc62bec3f48cc6a54f2bfc05885df0dfa2bea952cb0525462bdc94c9126a547256c3199000a24f21a44218975155a05ac0b381691b9e374436985b115924a7452585b115fe210c86b88b110ea21ec37492a3160a210c556929f06ae331c1f991270fd14a8e2c58afaa35b3b44761d1ad1d854a8657f8d1d20350d5e5818a1314160d5c4e7529f880226646638b02a53b483c2fe832f0d01138e2718a70a53718e43f7529995fe2b745af8e32971b2c1c5c684ec819f328c0678ca0a52f25942cf8a330f394a5635792428647)) (q (ReplayFast.packedGroup 6 0x489268ccaff03964a6480d8cb70a6e459256acb05035a32dc29b81fb160a0a5c0bf8a3c83e72c1420081ad196e14dc60f80b302ea390456a83131a3232146dc8d5715924a7c659922f22ca07ca6abcb0502ea39043da81fb0c723bf256ac1751c8206b44c38ca3160a32dc29b8c1f016636e46ab81751c8225fc2da8799134e292c6e88ad49aaf2bec6968e7500760a5c0bf849d26ae02642ba8dc526c214d46678ccd215a04741fb869b041a2f2a3dacb050626100424e8b5713321bac58187711292050c3da4d19960a05d47208afb253e153c4d389a91ba23bf256ac86f138d2a4e0fd8a2b852e4c2a0fdcdb9183e02cc6958f5d26ae15d46e2936122ca0acc0c5877883e74d849ab87f6835b2c140f980af057605d472081fb14562d7c9748c1f016610040588db926aa15d46e2929915fa362c69b8f5d1a560a441ab803b261a127418b81f7034a06b497e41f382ea39040f98a2b16be4ba460f8d3f0b7a36e49aa85751b8a4c246c2929926b528ae0ba8e41152634646958a2b25d23d72549c1f315262c1424e817f03f610040588d7b01ea30b47e4831708fd2a4e695855f261228ae5158db926ae36142ba8dc515ba4d6a3fbcdc50ae91c3e6008f80864f1c3c2ba41fb83e605d47208f1d03f63c747198afd1b1636e414881f30162307c05993550aea371469b8f5d261234ac1428ad51a322b246ab41fb8a06328c7198afd0eda0a4405892f525a232144ad86c1000207ec5648a9283f71fdc52b80eb01ea07ec68d80311dea0c9c0704f1d83e636e4582929902fe3c740c58afe9e3b2d7c57e8d8b1a5628ac2af9353261237be2ba8d371b8907ce0ba8e411bde39d457d829700762c140bf849d03e63c746154def9b7234b42af80b326ae36142ba8dc526b64a6458246519b0a38b20bac1751b72213a0bac1751a5a157c0598afb26ae4d4c73a8537196e2bfc05882b5039637bc582417595fe4d7c0ba8a2b22f2478a0bac0b3183e14dc4bf85bd0a06328c3168cb7016234fc2af8d2b02e60a5c9868e3315fa05d43289310a5a3140c65192d0a6bf4d949af8db9109d4d966148db9109d4d8e29b8c1ea6c336146c087bca6bf2bfc9ab9353160a072c1489299196e14dc60f93090b6a310431c9322a6bb2bf46c68ac11b5d4d6e57e8d8b17ea36ba3e6c10500fe0382129c25325221d9c3e647b38c0e2ae43d9535985d62c9a614cd8d15fa002c5608c28a6af002c6c28b709a6f36146cc8d36a6ab02c49a982b50ef14d4e6c58afd001630a45b88bf51aee360a9a8c84324c14d3e89a91149aeb34cc581496392c635d234fcccf0d3e3332362c6c515f54d261f993490fd14d3658183f3247a10d45a84f0397123c0c600534b94963db2608c01318214d261af8610a68f1b7c7364659855e19628b4ce1b055e1a62206c5a70819458e269915c8dab074436a430d859e0c32740ca4b205216042644e71810614140ee8e80880b10147384d75a2d235d2781c2ef1e0539f600a800d22c639f256cc0831d0102860508ad89f872fac7e1487b992621ea9a2ca0509894d0e0e88d32a6830ef41d0533f804200641488ae300fa072c5fd533d9ffa3e1299dcb072673187c66049599c4a3c024a0c959158a250299bc86b128912f625e8936a6274c4c58353358c0e25e4480533395824282761ce9117d63b0a943caff016236925e5cb03151a266494384c917963dba167c2cf11494cc6200847c97032e04739532f8c7209ea996cac921f62c12360c4c50d821af2932cb050a964992995c505240f2fbc20384f29eeb152c9034bcf9ce62dec5f48bce85570f4c1558f748097012c5805329a1424536948876722994c9e580804b22c5350e58281911569159e57e87e50dba159a65acd43196a1322992c6350c02475a991c9790ab51fc63ba87f093032c0403d8980938f25fc4e34a2b816616f42af8c1f1a7e28ac695486f90de21f44544e1595ee020c1e582911c294ad6189818b256933166008cc4a37f1bac58349df93be46fa990c08316114c7e558883514e12e965d28660a63b21ac8e44bbba0522eec7b6531b854a174a98cc0bb08a54c5e55d8aad09cd46562ea854f0b91339624f8493093a2c0c57d87d919c91f0e3e1824f15f91aee20083f3139913c679f8b05160e07447b586bb232a0fec2785315960a0c4c40e4baf88862eba989c407257d484650685c6891f12b4247404b87964842017c1d703aa2bd4261831f005e012a82ac401251105d64c391071e9e21ac5828b0102ea415473d53118b6a1f94980530f8b52173297fc5b525fd4c360b98284a03b041480e4c998fca3262985c17f147932662da897f19314c2669f8c0325ed1c3e4da8dc4874b0e9438750fd851e43f2983c4970b0d49be13282950e21483e48a920e8a9b15344a14de7960a05dc5c78de6a05f40bc909511f95160fdc58150f992fe062250ec95b1439421e41a911f15fd3f4e00c80211fa5421687c8b849d6f421c5824e61841a07c41c44ce990824212631d26f19d1150657d85911c3513ee4218a4b19c1129e4218eb685330a642a084a709f530ce580838518c530c66188c3317d2398283dc84320f54c164bf883f215e2292587c503161d4c0e1718e7aa603181c97fc9850d094bf6582849d09054bee581881f1422273a389c713228d07ce0f981f703394be60ec8afea5ef) (q (ReplayFast.packedGroup 6 0x2a0e5828407150535be58283fb1add318658182ef18c2462a4c7c2af0cc5257e4af8f3f131d4bd66558b8f09050eae58082ef09fe0eaa363c99d0d8d453e58082ef09fe0e8a735c1b503e208345e54c5598a2251a42ec85d18a9376657d84c3192637626e7cb85214239045ea8dcf0b7d272657e82c1139110ee581843b1ab91a0e3108683099139961fd8407229e2c0a6b0cafd1b1a2b047354817902e3992354cd61138a1aa486e52e997ee46ba971cac11e414b466ca8ed19582415a28dc51b1da14b260c88afea54b0bbc1a44ce78106339a355c6ab15f905ee5828013001e05ec6624dad9c9236b294dc62d1df904c600781e90261353e4c28d4ea52b392c5e6528383162bfa93cc16f149616d46f74fc383d638922f7c4950bdd2136557884c9d87023c712451b9f863b0a27cc51b09f2481a928cc51128931ae6358b06a46f2bfc3f78b5f0ba5315640c8c54811b2bf40468dbc944f289c264522f834e478461852198a064c2469651f59806478e8d98bfe9697092c5a54d739a7e35ca866d0cd17fd35c68d78d7123c32fa472e51c599ee1d1201acafb051e00d232dc493213e2dd4628865aa317130c6009052a28f124c8a3517f86d24d628bcca4d1c5d182e0bf860aa2cb1b7c50b514786d20bac1a1513f854a295a89bc2b904f5435e316895b128943564ad8d00a12b0fcc2598313250512262a583fb09112a6e58186cf153628c47f74f5781821b3c58184ff028d2c7e12b8b1e8a17142c89f4d5d96060fcc5a84b63940249547ab45038a06356c6ae8b63161d41264ba830c99c32aec2928a0896b314742918dea903f2c0c40f909493e7464c82b8d9913e32b047ae49ef996e382458e49ed9ab633cc29b48db97fe33cc5c243738bfa0dca39dca43145a148233ac63923c10a562db88248327064c57f427382ce42bc86a4193933626746e89049160a26644f889f313de27b45ed8401032627c44f781fa832731d46708193160e2c142a5886b052a09cc66d8b590e761d0478c8afb0cea1d2c57e874725b644dc5804193960a3384583854b12f2435c3038afd25b62c04482894508fa393c189872103262bec8fa85a311b544de6888fba99c312cc4bf8ce0a1fb187c8304925924a33da856cd811c592b0e583854b25b524765618921123a1322830c52503a24caa824c9ef094d3fd64c289009fdb1f649524fd5961e2ffa192c325066223ba7e9c7c30df13dee3188fd49ebb362c5ff4e79960a12748e2443da47210f475b4e7790d60c4c4ba82ce96ef292c42188b0884b10a45bb84249cc72bf46c68ac118a736542fd405798a6131202ac05700a914de29b8d5b1aba2d8c8d94d73a6c6351c6ae93091a5a46ca1c0cafb1a56300c1c041f3984a07ca3fbcb831b022dc471687f68aa74d8c2a94d719cf235c261bce791ae530c673c8c3697a339dc6b94b7b97a22dea3efc7df186136c63ef8e628c2f185c6184dad8c2e398a2e8cdad0ba136666d691469b0736646d845bd8b7a360a6c2c5bd1b09002e2de800a816702cc6c14d81816636125c1c0b3001514d629a8b82970b14d45c24b5b8a6a3602281c50316b5307e2818c1e8a6f14dc5ad4f1d893e29345944b95a69a2c12419c833098903ee07d8b949deb3fb4581417382e62c1273ac401269138d698f8b069c673dec58346c18ed21b02662ccc5160937fe87e8afe99e333c457b4def83364c12176c2ed160136a694a8b049aaf42bc8c5426d833609b269bc6352431170e07d85c29a3326a49a34c998c5a3262247c48f1609313e93c8b06985336a45824bc5a5c62bfa5d2c01f1fa517d631a85f495ab37fc57f4a9395164b220abc1cd02ad26be4d78b0490c7083483047b5955a494224dcc4f16050a9e153849a8f1f0aec5e2465583b64a6a2c2c585160d19463b98ff481bb037457b44e382d638d2193d049160d0a665d28af684a70f2414c4171839a05c20fdc97922fd079e20084e2835b32f495d41a990c644da0bbc655132905ce0c5862280db266491240399a8e094c6ad402f95fe06b465b8537183e02cc0f393531b162bf40fd81e715fa06b465b8537183e02cc9a98d8b064e0a5c0d481e715fa1db40d68cb70a6e307c05993531b1605d47208c851b7215d46e28d37261205cc0fb8177160a152c3da878f16020f2c041802f0eda2a3471e402f960611441778515005e382c58184a502860bbc112803900da1082193ce751a6e18346dc8dc483f734ac7ae8db91bdd07de5648176835306b465b8537183e02cc0f393531b162bf40ba8e410b6a25fc0fb8b051b7215d46e28d371eba4c246958291007612740fd81a91a32292c43741a9959205cc62181a904fd07ee14887e512fe217c7e3832701060f2c01d8ae101c218b40fd43279602254414041f7835a32dc29b8c1f0166079c9a98d8b15fa39d469b860d1b7237120d4c1f7035206920fdc68f2171079e0ba8e41160a2a4c2a781e70c723bf20f9cb71064d079e5828a930a9e152c5af81f3035a32dc29b81751c8236e40fd829703ce1e3c580882915c1079e60f80b30eda079c6148d3f0aea351c6e292370ca12a4e58281ad196e14dc5498ad512fe05d4720885f0b6a346443e86f09a33217c87b4ad5960a07cc0d68cb70a6e307c0598313245e4d5c56a80b7016a36e42ba8dc50ca24d8468c902102fe33149198b03151a) (ReplayFast.packedGroup 6 0x3cfc435885f10ce390414a8f1f1a32292c42184c50c62164c1a3928516f22e4c5c142959e7e2c0c78783f310ae120c59c8b8283072c145808b030bf24a242288a4b0a2a2bfc6ff817f051e0f0457e8fc91b3a432c3718295030517e657d85f915ee113c68c909b26b528068579048889f2bdc57d8d3f194234ac5878e91183e35dc0599219136a2dc46bf8c0323262b042fd860d186a26446dc89f326a6426c7668b0309262c041f985cb02760bbc6ae845515fe39542278af7130d113e7208e491cba280479f8b0309262c041f985cb02760bbc6ae845515fe072c85f82b504fe48dc0c88289052643f46068b031aba113c42b8f0f1d222ce425891e726d9303659486af099a4dca500cd61269a3a643f4886b0d5e13345258aad10861bac82486d91b4d1fa679f8b0310ae0fcc7878e2f1be62ce40c890fd26d917e657b8afb15fa426c581849316020bbc28a8ab10bf22bdc57e8afb21362c0c2498b0105de0fcc6ae85cb08aa04ec65686af099a4dca2fcca4b10861b8c50087e90fe6172c60692b7099a18c42fc813b144613243578d08a6ef1b8c52585b50fca2092684d235177532b658183f312ea2bdc57e8ab115f6124c5259235177616d43f28cad0c0e326426483e51a114dd652586e30fe54dce5588a4b10861b8c3758a0aa6e32bfc4144dff8a2a2bfc0e583c11bfd4dbe3728830a39716b48e5453ba14214ec9604b839d222e0a9b6cea5187a3ab47588f28a6d7247c5735219983e48629b4d09b0d814d9e5838ab11f6149ae5838ab114ed3b7e6c28e2c975f10fc5d746c59dbe1b1284ec8e9101d3da61b7909c9e47306c8ca4ced8c063ffa5c1ce551d4a2e0a362cc490d8a312c7978f310baa118c7b48c1a970739249a98e5d187a2e0c79d8e99188a39cc6259327268e17246318cec84fb1044209827d15fd269661d8f491e763c4c6248f231e72269213ecaf504f9106e20f841a9fff18d47ff4fdd92f23f728eac97923a92f9e55c8be69ccf2cc47a58e66850b02c41424daf8afa1322679ccf30a0500e66c690ad007236ba4eec9dd24d54d9617f81faa6c32c149b08d4f15f94d8657f81e5207928be858892b145d468e6e891a28837106c5935217960a152c58290cd83162a0a85ac2db09212f9e421897524292f465e88be723c136fe0d3922f17cf2f9c6df42db85aa0b6a6e0d2f523290ed66e083af875e0ed45884ec196020bbc1e590cc9a8b267c90b90b4945f31146a247a39e1e3b023d0c7a10f4624020dccafb037228bc2e3535f960613fc7494f69a24e3da29add2790ec110ae249842aa6af3a945c146f598763a7479444c189821a4c37a4d4f9086353a679ccf325ed26967b589a48aa714dc67985529d833c4c9ab4ae79872341479d8ae69a8b3dac79b89a5a6b617523b0c9851a8a2692362cc491d8106e657d87610d9206e4362535b933e4bd2676cced18354d6660d85d4a6af3c3c5818eb31a6a267c97a85d5095312a46248ec710ae3c7a7b4cf49133e3c4c69a4d559e263aca61ace55186a44cc30b4c47907a35525c1cc3d1d5a3cec5c18c451daa312c85885c91e6e311a794cf3b1daa31148588ec198963cdc2ea8c47933e306a283cec10a0d183e3078c469dbb183c7944ec79dba311a759cedd1e513ac67598ec6987b3ac461e4b839d623b1a5b8cb8316e1002e0058b70984b30945b84c4b9ed2312a60ecf691839306e7b48c1a9ed73dac62553319ed6307297acf6b1835158604285609ccb10047324ce999d213128ccd199160d461652692f49deb124c77a45f38be62bf22f7c5ef1605332e3188cca99cf339c580427382d209ca6f7c16f1bdd1af60b6819b0d7937761f98ddc84db05bc13643cf8a860f3a11ec23d15f910162028b02884b10945814df39be62c1284ad095160914d65ad85348beb2a3c99843f98ee217d20abc3f902ad218e0db88628ca305b43284c9d951e32721ddc3bb26a52d6e2818b5aa10f066c0b490869ab70b3c8c284c88aa7154c6ad5355932230ea952c4a5254938de1b48e36a19b18746f5807f077140364bc900ca047125c24148c586fe14a4462470ba68e318a16dc2db0e151aa62d5868926010c8e19186a30d510e361c68c5891570bbc976450fa55e1bc2248c8a717b222aa023c04703050f3e248850f079e1552098c413026131ee42f8c7a8ecf4334850475f8ebe1d9c81151e197a2478461b50938dd2424c26453539caa46f4514534d9c9639745c053499b461f0c6d040238046008482c5347835606d47345333840a083473453278032006c82c4a29a35e44cc0764a278a4228a451342c7862e36aa04ac095058d408e81181be83bb2c040ee861f264d17ce3dc85f295cf3b547b58ae6a437171c90d515ba2b6132273bc8431ced0476947811ca657328c5878bff26654c7e28e84f2a6232ae430284a6a3c72bec695875f23c54c365838aad20653ede7db84c49a8f2f3c74c49ed9a8e27b2284c50908414c2e4ed84c498a736346298afca60b1ce424387a4a5fb4ba45fa85faa5d345647314069960213fc03452d19d2246ba8cfce73186d462e58083cb00f2453a1ddd1bd25d10eae75c83bb1d7503b67248d7080d32c0417783ab213e4a1403480ec98a74564968498fa2b2464a297cd11233d0b366bf8c5285970b2c4c742af859a0abc385414d829a14ba6b8cdb11ae1)))) (q (q (ReplayFast.packedGroup 6 0x9ae2fc802715ee2bfc4c289550c5a3c447018df515f6426c1354a69933214ba4c0c383070a3892478c2b9123120fe85f8afc8c03378430086470d0920a62fe868725fd1fa670485be8d8b2ffc69890a0889f3c5476e4027960a2bfc2278b0703b23a446508c1f1aee02cc90c8db903e626d46e28c351322009c72a8d7f15ee152c3628f1f149624ac3f480270d8a24ac5258f1f19422c04748844f15fe2c1c2a581d9183e35dc05992191b7207cc4da8dc5186a264472a8d7f1a7e2d0c57d8d2b18062c3c4f9935308ca2bf46b0934d1d4a3a644218c3d1d5a3ac47668ed50c32311479f84f11ed60e0c1c291951c4a4bd467a899f017a3d6479b8c6515e242c455d8f0d26de2e723f4ccb71c1218b44bf87e91c82119457e8d8d1582365482b8ea526a6210c61e92cf1e7e20a40bf856b204235bc15c84011e1a3b3471090d126d520a679f8d77243235fc6ca8ac120ae392472e8ea51d2234fc57d8d2b180616fc5bd8be11d323ab475891b90c3231147b591951d9a351497a47e98b6a3a0a362cb01089e2bfc583854b03b214145c6840707060e142738e25088e11f22abcd6117a914ee2df8d151b9d11564c38e40889f14ec57f802715ee25d43628aff089e2bf40e58975051e2c0415a855715922ec4582886b10be2d0c2a18549246e18bc22a84e515fa072c1628f5905c62cac12b89b31ecd115668c899910a62ab422a8e8a8d8b16d431685f90d8a2b245828e03176221a44338a4b13322ab43b089890dbe0e5c6548da68d8b2bfc80191c88bf316d468c8a4b028a37bc3b0455795fe0ad40e5856b1609113e57f90bf0aae2b245828b43176221a4433844e8aaf119485f8aff160a37d40bf8319062e476229dcaf715f6426c135c5b5149609ac6f786fb0ec111561818a70889f2b2471a883517ba4d9a183cd3f194234ac5878afb180635dc5ff8af70a7618b43f286a8852b0b64331426b92fe16d45258aad108637bc3b086df114e2a549a88d1107ca4aa208bc92b1d8d029657b85b50c5a25fc1834069860a16ea013c02716021ebc5824027960a2c0c58082ef15fe02940ed851515ee124c01385430a922d7c0348143051e0f044789289170e108424184791802426c0198277034a2bf408b824704ae0f0c952406995fe009c7488ca1183e35dc05992191b7207cc4da8dc5186a26440528d7f1a7e2bdc57d8d2b18062c3c4f98ecd16be153c5f78b0309262c041778bb110d6217c72082951a322ab48578303094d009e57f80a503b62c04581851515ee01a4525828f078205fc944856b030630ac24183ff1802009c15c862f004a16d44c3897f249623042ab40699606124c58082ef014a145457b826b14de0fec2029015089e18bc2dd83cd12b630cc357806908aa3962227c0a504d629a457d8af72136113c53787750ee642bc5d8444f95fa113c25392791a323e622abcd8716451156012861e84d73a446508c1f1aee02cc90c89b51b7237146bf8d3f1a562c3c57d8c0313e64d4c72a81f3186a264457f8af704d6115457b8afb15fe09ac84d80a516062c0441a827700020fcc71d813b1eb242fa22acafd1ac24d3474c8ecd0c5e2c0c2498b0105de14547878e911caa25d44578f3f1c821154581849316020bbc1f98e3b02761fa443585570d5d115678f827908a9155e9288059130109ae7488ca1183e35dc0599219136a36e46e28d7f1a7e34ac5878afb180627cc9a98e5503e630d44c880a515ee09ac227909b04ee35849a68e9919b2390478f8b0309262c0417785151e1e3a4472a8f3f04f23b3422ad36d1e5e3cc42318e17224e2f5461d8e9d17d63cec3624279955a210c5258e75256d09de3ba812d106909ae57d8b0309262c0417780a515ee2bf43ba909b106a04b46ae845526e504b641f812c83072bfc1478556825b1bac525884c814b02945808b05160e2bfc0ec8b030a2a0fec2a58f9107060e1471282ef092610147c040a5960a2ce40c18aff04ee09ac13c8b0316020bbc28a8af70a86152424985f91a56050c1e0928911e211442108c01025a00940d280a5022e20a458883c318c117e60c18b3915fe2c042fc80669673060c5808aff17062c1459c4b8380ce2c1259ccaf7213616d45c18aff1d9a2c0c2498c0316020bbc7488ca1183e35dc05992191b7207cc4da8dc5186a264428a8e551afe34fc1f98b871c7634ac09d8b0f13e64d4c59c93771ac24d3474c931d0fd12e0e68c8a4b1bde1d8259ccb0316020fcc71d813b0a2a2e1c57b818315fe2bf465690bf01761aba033cb030a2a2bec24a814308a205fc14783c1006a06740128c0120d6346c2118bf900ce3aaa254cf0f09522c0a183caf7060e49d2254cf131dba34d44cf8c1b095246520c1cb0103062c143d7cb03160e0fec1778493080a2bfc2a58c8326760e140c887ae83072c145808b0303062bec9448aff09072bec24985151c720f04600418383062fbc581849316020bbc28a8af715fe153c2a18549090634ac94483c1080211e4600803316722abc5384b3995fa4dc48ab82570685120e7488ca1183e35dc05992191b7207cc4da8dc5186a264457b818315fe426c6018d7f1a7e2c3c4f984828bf32bfc7488ca1183e35dc0599219136a36e46e28d7f180634fc58789f315ee426c0f98c351322120e7668b5f0a9e2fbc581849316020bbc78789751762) (ReplayFast.packedGroup 6 0x26d40138b03160a2c040128b0715fe068c28083fb03b21ed46dc8dc503e635fc6018d3f198e34ac58789f30fbe264479f8bf31d4a3c7c7878af70626124c9158427246a125415c87e5173e3b3457e87af152a18b44bc91351c963eec6b880030e9643bc573915d035e0a941258f4d0489125693f83132456160489a911483472c0c1fd8afb0bde349c0738495028614040ec817f051e068a012cb03004a1c840134025804a300c7478b01160a2c0c0138d77194248646bf8c1f016626d45b88d3f15ee3c7c5f98aff109a10044d389a9253e3cfc5b38d2b161e464c2e8860d1d9a186c6b3895512f22b1c5628a6d14d621ac63e8db91a1227cc3758cdf0da61f7c4c884930dea38bc6b08a4d200d2136012937715ee009457f8aad16022c14426862f11e2186c6b3895514de31f4684886b16060fec249922b246a422467b911b173e1d0436f90ae91f734643b048f19d1e35dc65092191afe307c05989b51cc62dc43068afd158236346ca8027109a36e482b87df13222bdc317802515fe2c045f98f1f18062c145818ecd0c36359c4aa8ac7158a3cfc63e87af25b21bd67878e4101da39245e688f117021d2c74c89c50de923c67208f0f179a2e0474c86f5138a0c8c2cc85a9111e17323d7cafd158236340138d771a7e32846b090a104d61ebc278484d960a2c0c42683fb004a2bfc57e81cb155a2c040138313092648ac91a9089155a210c9078ff51a8a446c33988f0909b2bdc4c3884c91e343bc478927e909b328460f8d77016648644da8b711afe398c3068d8d1b2a2bdc0128aff15fa072c5608b0117e63c7c7478b051e1e2c0c0138e4117ee185c4c88ecd0c3625543168ac7158a3cfc63e8db90306415c27880ed1c9242845e68e731d321bd44e288e7064643bc1258f45054a454a3f4d27f11e244323abc6310dd50676420884c80a72bdc3189034804b00943f490bf15ed00d63ab9150804b1fa457b8b0516062bec24a81431602009c57e89550c5a2bfc0bf828f039600d451e819d0ad6009401f82b91dae470c6638cc500a642cc6b3800510d613245278e74916720ec848910a8fd32bec5818027160a2bfc663817f07fa2ecc8ec47af82f6331c1fe860a8f472bfc0e582b50ad51b161498dea8acf1ae468f453b91f62c1a283c7730acd13c669f8d86873732845148af6871f0a94877430799422bdc65b87e884d732844f78af68433072c28a828f04321c7c1cd917684732c0c28a8b8684632f546bb8b93138a4a44362402784d62c1c57f80270a962c12013cca1183e35dc05992191b7207cc4da8dc5186a09ac5838aff03b2009c72a8d7f15ee08c45f98307196e42fc7048afd1b1a2b046ca908520ae42848de8dbf1c9639745c08bd1160a08e4203931311663a3c7868e55183e35dc0599219136a37146bf8d9520ae46f40f98c351b7e42148508e4b1cba2e045e88c3b1d323a742f8892b19b2472479f90031a5614ec5f591c11d8e3dac2ea92f5133e3cdc7598f130a0e3a945f0423997e630ec57b90bf15fa261457f8b071e3e24ac27d91c91e7e21ac7668ea51a0a2b9c11c8ed51e1a186427883fb1302109a183c02704620e3c183802704d62c1c5828b4315f608c41c78a4b18d24c4466f8bba860f119452586e303260c1a384d0ff09910e3e72a8ca1183e35dc0599219136a36e46e28d7f1a7e09ac5838b05168634ac5878afb180627cc8de81f3186a36fc57b802704622fcc57f8afd1ac24d345e88c3b1e7e3a94682838f080e2b0c4598e8f1e1a3a642f88ead23821c247638f6b0baa4bd44cf8f371d663c4c7668f48871f2fcc7528d05160e2d0c57d8c3b1e7e426c4ba8aff1e3e292c421892b047214147668ed515ce18642788f0d071e0e0c1c283fb19c2389473b84268473210c5258ea512aa2fcc5838e8f1d323ab48e0861904723c3428083fb13621ed450989c1137a488482488ed0dbe178c857430797ce2ae48b742399e3e28ba118c26b160e2c0c2808f0f1942307c6bb80b3243236e40f989b51b8a30d457f81d9004e39546bf8d3f15ee2fcc4d290bf1d9a25d458287af07f62d0c7478ea510c613bc3ad8afb1a5626446018b0f187227cc79d93531a0a3b5479f87a31e923ab474c934d060e362c29282390462121c78f8fab122a292c4218ae719ee1e848c689c4934b009c5f98f0f1606328460f8d77016648646dc81f3136a371461a826b160e39546bf8d3f15fa36345608d9520ae46f46df8b6915f634ac6018b0f1ac24d345e88ecd160a1ebc1fd8e8f1d4a22cc74c8d051e3e3ab476a90b11e7e26925b4cb0715fe07645b48b050ad608ac3fa4ce194962c1c3fa83fb09262aec68892b719a526c658387f513623382566cacd1cc928a665b8e09210927c672a8dc520ee28a48d790572692385a2e8c5fb13e217426c3cafb1a56300c7ea426d907a09b24eccf31138a27649a5478b94961e2c9a24d458b6a292c4218aad152a483c26443b18b5a1b8c9a58d35151e0ec269aca4b0dc620922fcc5f9239d34262f18cbc995b292c6c34c618a821312606c18f24ed2fe60c78156973706bc1214b8385724492254ced51e1e30ec7a485f109512dee36c904e9673483c734426b84d62c1229dce411caa34fc29d4b2b8b6a2a5481b44179e5e239c20b824b1735120e5818afb09064a223f8ce3b02763e022fcc7f1215d)) (q (ReplayFast.packedGroup 6 0x224c10c8ba884d32bfc7ac8da484332864590420b8dc217e20d7c1af15ee18b4769814510ce34643b041af9d22328460f8d7704d2212c7208db9109e02cc0128af71c122c0422f87f1196e154c4da8dc50c2e264458186511caa41dc6bf8b0504f23cfc7668f1f1e1e06bc75c8ebb1e82248c7528d4f187e239c57e8d8d235e12545608b64835f3a446508c1f1aee09a44258e411b72213c059802515ee3824580845f0fe232dc2a989b51b8a185c4c88d7f1606194472a8b0504f23cfc57f80591d9a3c7c78781af004a2bdc580845f0fe242fa0d7cafd1b1a2b0499681cb1b2a415c1478e4901da34ac72e907f170a42845c08e991d3a4db425481af04322faa02cc97f004a2c0c57b80591f6a2554582845f1e2231ca02cc84b1a9e2bf457b862d12fe00945818b01160a38ec57f818b0b262bfc159813b16020bbc28a845f265a3e045ae827f0416494402c83a284f32c0c58082ef0f5e09e4619886b079a441a2c9cb0316022c1424982ef06362c0c5808515155a164c58d8081192e0e824c4c13b03aa304a4c3d31125011fc65828aff1b4a02ec3f8484d930a311a425c98715ed1fc657f818b1606369405e8c010fe11ebe581849317de10146d4475f8d1245ea362c2890d891c7e3e08f2a8e172ac42bf45078a0e2bf221dcb03092610ea369caf70c5a42a4589460b9aee34ac2818d7f15f614d42eb860a8ca3117c4d792831609182e82b8e0f1aee27cc82b84a39a621d7a241d3270e150866001821888bf3ebc57f4389a0622bfa065c54b01950c5657f854b1b4909e65f7924281970fec95a402595fe00940658b070a962c12065caff004e032c84a8b0281972bfc57b8027019600941c48afd03962c0c3168ac912fe3d3c58082ef0a2a09e4252828f25120f0451b8bed062a30045824279819639046508c1f1aee09a40599219136a30bc6bf8af7004e00941c48e630c2e18b4564897f1e9e3a444c88b03160214546c68d9515fa2b045fb8d3f15f634ac2788c03160a2c3c8c88db91ac2152c7248bcd1ce63cfc316897f1e9e3a4474c8e4101da2c0c582849306262c041778ecd14963c7c2da8f0f26ae3b4c556898904f23cbc798888f0b763b845118a2112ba253c9428abd164221642e68b9287132bfc581937715f612943f285b514961b8c39e8f19151e3b145578a4b0c5a2b244bf8c991e9e0e245809055159d105e57e8d8d158213c48c8438ba2ee072c38f43238d120b263a5930e84d302cc5b8423189260c4c1758369068d032e0658afe84334c9c11840cb81962c120b6c16902ce18cc5f840cb95ee00944ad854f1059019e0b687731095009658180270e422bfc5818025160a009c0338b0707f633041c283831c4a0c4c213406780ce2bdc065821915f9019e0658afd0dc62abc57f8b03004a1454582802715f6019c1e0817f051e4a7c88290e9219621341ff831f149e472c1c8419d833a131210cd31121364dd2065caff160600945828d77194248646bf8d3f15ee120c13483fd07fe0e2c10c8987019508666018db913e5032e57b8027160a009457f82691e7e25e46508c1f1aee02cc90c89b516e239046178483180635fc69f8b0307fa0ffc1c591930ba2185c1898b8907f618b40e58ecd1e3e14547878e491b6248bc16482a50fba2e9406590a71b72187422f909f23c23b8456383231c82300c56080271aee34fc74c8e9b1d22086469589b0859336e457b80271606009457f81cb0c5a09a45828b8906260b246508c1f1aee02cc90c89b516e239046178483180635fc69f83fd07fe0e2c8c985d10c2e39246d8922f1e7e0fec7668f1f1e1e117c8f08ea509290c8e9b68417064617f45b0445f9c8239240138bf7180639cc9bb87af17990e2e6508b0f04d6182c69542c985de3cbc798841708c6288c51281ab133d09a657b8987004e2c140128aff03962c0c28a8313092609a41528ba509463a4c1e184271c5e064425b84ad048e2fec03d838b24f60d8462f4269960600945828e3b01820bbc2498b510a2a404457f8027062645e457b9235251218b40e58af305922ab44d286231c5e09a425b84ad174a2fb42518e930cb60f0c042917285932bdc0129289160a38ec060802706262bfc2418b03092648d45798ca1183e35dc0599219136a2dc47208c2f180635fc69f8d2b161e464c2e886170a2a0bbc8088bf70c5a072c56089c1134e38bc25b84ad12f20b246c684f1232239246d8922f13ae188c0c88f3f160604ec28a8d7705120a4c1058db91ac2117c30f8a6d17c6250a22fce41179a39cc7528b0305de3b3478f8f0f0ca21b4c22f928493af2e945f684a3246e3a4c32d82ad078602145848b1093832bdc0129289160a38ec060802706262bfc5818493246a2bcc1778b510a2a40448bc862d155a26924d8c30726ee36324d2d111133e22ce84583ed1165267e2648b2109a6187491f48f19e5e3cc470f8a251442275c35c8a388f2b2a3c13f46519e1e3b347528b031726390478f8bcd1ce63cfc36942c98dc62ab4581851515ee124c71d8b5122f2030488b865115e60b2467b84c90e8628943ca86f885932bdc26982c91d26131462886332239117e1e1845e8eaf18cc3ab484d9606331c57d46f58bfa23e2369d1e1092b30f4794936d1a2e34120d7d163082d009658180250e42009a012ce8f1942307c6bb80b32432) (q (ReplayFast.packedGroup 6 0x20926efc31309472c0c582818b172e128c6594b819a0a145a4f8caf72136373a4efcaf716ae48d470c495da162325a496d353170227c22cdcaf70c5a2c1418987d9036a06dc2cc874b110a1a242d4859b0532339491f895d129e0bc44288bb7145a283c96e8b230d32277c4968a5d19bd36a657b85991b51373e93c92269b8324ac787400b9996002a6dfc5bd0015332e6658d849b6327b46c24da98d12198a470c8e1176d36768508c929b2b263c6c8ced11eba36620b0c023264e058262fd2151a150aa675282a887d334143e28bf307d10aa662f87c51d5a0aa2191c5990645196651c8a0a894b06ac92b433d85de129419e888885ab19646c842cb96d6131214ac2cb114e0b5414a4d8796022a7486886b284f7344493841ef95fe07bc05d827a89f725d427d46338c661da26bfce55187630e48998d4a9ae31a24442923e9a8f2c0c57b89550bd22d3a6a2d111116613221fac3f5257d350e57b87d90a5a2d9c75e84c490c32ab468c88609a631a1c37a4983a52a351a3dbcaf70c5a47fa3c8cbf316b51dae4218983156624021bacaf7160225542f68c150c422bdc3ec85ed0ed60dd436487b70f210dd657b89550c620dd48f54d2995ee18848714d27918e14825cfca95173e160268fcd43181a43f21c6cafb16062ca49588dab0719259615c896497432bdc3ec90ee86cf37ac1b343e99d2234ba1f3c2cb0d010f7e1f383e9139a0f7c5d04d1795f633dc93684c88a2f3b5430c8c451896145c8ca4cff992e330c6e04cfda5ea33ce69e8c90961b3ccc5864a2994522bda618cea5186133864c785d092c7175c29a85d11a5217ea28bd0b1192e4bd2260c5c312c6392c28b44bf8a962bfa23dc47b097e1302442c59911090f260db820d23a90a8e1e482a32579019e583816900cd04b60b5816f0259332e60f8cf3243127b66b9936313d9324679c8c90961b3ce45864c1d9e6e3072661cf372661325e79b8c90982f3c4c60b4c939c9636c2625cf3f1ed530f679f8c4a98333cfc60c41a7834e30f2618cc31187926464c88c3c9873069c61c4c3b986230e25adcc3118751ef65ad87bc986f45643de4bcf979e30da639cbcf1d35317e7398e9a97934a3457b4a4f949e2c121d2c3a515f508c611891ec91df2f24477427d971e09f2575c23115d525c62a58970895312cc2544c47955a4a4a606cc0d160900e601c8afc91b7236c8424c3f8ee2332a098c017026130ce3068c3497db37140f98c3484ab063c7128f59182108865828b03084e4b2489c413d84aa48ec09e8220924b0e1498c482fa5062c123b4c92515ed0a2e54e8af71602255457d85ed0fb21b3c4b087690f221edc14585991c3220bc66f4ba99602255443187098e122c024b8c407175125865808a9d1f410de6487897112c20de2120caff0a96101c57e81e5056a1494699853b17f2169c13c8f5904812d1e6a88d5303822d1a551cb0714fe2a8c53d4be1800a36f455686090f7519c633890e697bb2c1424e8c931be52e8e0138aff031612d423e840917452f5653587710ede3ff440d8d5684833b0c1204bd1831e109a1dac2e9076926567fe8f2492cb246470c47b1960e1db467f455b8b5e156a045caf715f61f645488965011626543d8910c979b2c1c548876d24d523be7e588ee9773219c12e4a23a15e2ec24d7c52d135d22162d48a228f632bdc44287b0924b164465d45f38e921d3449245538aa6486201ac5f3006a13225d4c3131bbd2e8e5d480268c0316d4300424195fa072c1208203246d18064bf862d0fca371c84d8ba30c0216ea22ac45501d92ea657f8b0503162d241344b878b3224d25c2cab90f5d1fce0a287f29703423482b4b69960e1d5c9124b65a17e363258dc3ed09912c2658389991f052b9e6508af7196e38245c24a2f960e28bc5384acf865e1b749394ac9960e14b4375930c82db05b471a4a4f95fe303413d8bb9148128be5ee8a7694471a241b892de861f0ebc187481195ee256c3ec859f105e14c464286eb155a2bdc77c8a231022210410c8ea8833b1bac0ce4a298bda4402511caf712b61f642cf882f2451287e7d6827a94332d6c6ca49f399422bdc85f907f18a527be374907a93af0b4c35849c18fb21b3c338406d960e2a3403647f19e92488c3f849b18db227fa1f5c3eb07be24123dcd347123d1eae57e85ff0f721eaa4d7c62b09892696525884321a21b6420093172441267e40b8ffc924724ac58148e78f8a3b5227bc4f7263d224e3178cfc90973fb457d482f95ee178441747f197d646b23e2d0ed1d611f0e3e187c48f5f284c86f459392f2330a254ca4d21a1128e20088d4892b383c25143cd8822104c1e643e19aee34ac6c58b8515fa2bec9948996879b389413ccaff1eb233d202cc2a51855009602c802516062bdc13c8b0515fe2c1c1fd854b16ba474213ccb0100b2009457f8b07160a152c13c42199642287c10c427996060bbc5838b052486124c1fd8319062e10148cc420ba5c22c0202cc059004a2bdc5818b0507e612d4249862d15fe2c140c58e2f090a117c18d41af87fa109a02ccaf7004a2c0c4bf862d00b206bc7da895515fe2c1422f8f110316124c1fe83ff195609a41058afd265a0a941478afb21de4d4473a86b084172554883886710d225fc7da8ac7158a2c14200862d155e17e441a820b07c240e490689ff1502) (ReplayFast.packedGroup 6 0x2c1457b8b010bda25541088b07155a2a4474486210432090457d86330116153c1328fb0811708445808af712aa2c1c5488e890bda188410c824115f60e541459095160a0c4c319837515fa0ad40e5849305e639240d7808b031e0f4435984eb231200fc7b88343228e03f41b7808d02ba057c725917907fa429c14983d907ad0a2e5808af712aa2c1c5488e890bda188410c824115f618cc1ba8afd03962c141ca849319ee1f641798aad108625d45258d4713660b5435986d90d9239d45a88b63144a47ec7b342658ee238ca120cb0715222ab457b85ed160a0a3c120854f1f623bdc7d3877f0ee22c0c37587572202050c2ca42419d560a6472e8afc84332c1c57b89550bda2c144bc862d0a5a380c1328afb0c6633dc3db8f45159238cc36c86c90efa2b1456382190df10846582854b0aee084421481ef16062c0418983fb092648d4915824115f618cc35f8b9f16021ac458b41ef95ee2c14189824115f61f642a58b0112aa17b454e8ba715da1b3c7448feb0d6633dc36c86f90f8e07bc526922b1492290c2e38a31089217d488141ef95ee2c044aa8a9d1d122c14189824115f62e9c67b85ed0d661b3c7f586d90df21df41458afd1e2e2bb44b087d90a9607bc582831315ee2c042f6849f135a33ec6c341ef889207bc66f88fd1ef510a62bb8241160233fa145cb0115f618cc145424196862c12108cbc315ee2c04108886b23a10846582854b09f615dc6b78afb15ee2c044aa8a4b108625d42f687d905aa1afc0f7821117ce3eec3d08d6a842315dc582854b09f635bc57d8af716022554525884312ea17b43ec82d50d7e076447f8b0309260fec23f890b031e090435841ef856a0764582854b16022bdc4aa8a8f1c921e543168c2b03de2c0c05e8cbb04222a743a88a1315e21c0c74486d90d6e37f42774241960a2c0c1fd84930a02292c4218241256e49541728429041e429a47fcafb14962c0457b8955153a1d445098e890db22dbc6d346bf96022bdc4aa85ed160a311c5818961153a2e9c57687510d9e284c7448cf711fe1b6437c877d1ef631d42628cdf0d7d35be5a18b048aef2c142a58b0115ee25544bc862d1e2234c42bb8af7160a3c440ec854b25ce15ac7458d6e8aef2bec5d0857709260fec623922b246a2e7c7dd4d6f960a152c57b8b010bda05fc5ab8d6f1bea100473146cd8db2284c3a386cc9d57072c2188b049d373d6401546c78dbe1b1a0cecc9d0dfa067227fcf2f1e62271423184fe9d33210413d4e8b8572470a6ffcc311bfd1ff657d8b0315ee34c440385990ff937fe79d8d2f11ce215a6adcd19215e472265acb070ee229d227fcb0506262bdc26985e70c3a196a1fac3fb09fe0fd495b90488e472bdc316897915721b8c99187e51a6246dc50185a90e46456a5b4d1fd01da2e0258dce19151e09e21f3caf70d12178430183e68e53284c7fd438d960631bc57b8afb0fb22c141898a8d13320e345db84a9163519d66188516859f25d44218af7059e0a542f090ae855f0abc85a43d1836a06dc3db4299960e2a4457b8955160a05fc0d7886b12ea4b8433a8b6915f906be5828427035e37fa132caf7160e14b45488aad160a2554788862d12f205fc81090671bea188c5268fa7261a3e3c5638ac503b6351c5818d5b0ca24224698868b02ca0a6415282831ace0ae41328cb50cfa1a3439483d09ab72ab44bc8b05108642bc73a920f1ab51a2e3458af69cc7361c5814dff960e2c14311912b261937865838aad15ee117c7d88de1176119d65568b050cea05fc6ff920d017a44aa33ad02106320c5c33a93369a8f2c1c5eac1451522313c5ea8b0899ff2bdc4aa8afb0bda06d40db87b699fb0fec2134a5596022c1c57b8d67028a219c7fe8ac88b872bdc7048ca1196e170c4c18b6514a930563078cfe9207312c67e91948b73270c4dd871088632bfc147817f18550e565808b0715ee25545818a8b133217b44b087d91cc61e643678633182a2b1c56284c52336351c7fe91eb145a1bb42dc8431072a240a73bc4011c5d39ce7128a3c9cc72c04583899915ee2584319914090af42c476388569cbb01b45814e4b973e1eda724cb0509262a3c91a8795035f06bc1ff8f5898fb25542dd44a395ee18b45818b0506262a2c4aa8c7d1c06128c92c90ee8ecf42bc8d1402380464ccc0b087669bbf2c1c6348f94884709fc74f8283017602f41088c0108450dd65808b07152248941ba86ea835f06bc5824c1d93223ab46828f3b1e9247043f3cd550fcd18ce57b89550c65248e3078857992e307479147e79922377c78f885712451bfe3f386fe9bff0ffc1fe8dfe925b37144964e21960a005c92d4e17955200226efc60f1bbd37fe68e90a299233c9c6248c3d0baa306c64b8c911b8234f26f0c86910ce3ff26efcc3d192e4d62694d057229a36525b7caf712aa426c63a85e30c4223b44d68d16945310044cc8cc0914749fc63747cb9146226c4a247699bbe2c12333c2b30ad515de58186cf15ee1f643168b051602255454e90ef02ca28a463e8c6f0aee100420a88d5164233dc5188a2d0e061b643668b9f0f9649f22bbcb0115ee18b44aa8c7d16061f648778c6f153a17b45828d291e221d1c36c8b570d9a1df42bb8a8f173e3c747df45778db22bdc4aa8f110c5a1da43ec8165160611f491c8a4d220631d42bb8b6f0cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae44968f011a0a145c292819309de48041048cf71735189e13281d28bbb07945478f0105720ad421943d584fa2bf44ba8b01160e152c0d784930a021fd43da84871086292c6a081fb0b6a244445392b307aa2a542c0c6df255115d60d7902915fa07944ba8b01108616043588487121210cc30482b511ee3de21ead23510d6472210bcb01153a1b3c4318975175a189c26486b117522a9c3ad85eb042e1acc1ea894b12a610bc5e4912e84fb06bc13e8a8f239a2c04583854b0a3b218c5f38e8105721e3213ed1cd160e152c13e829114ad10ce2da897509f637946f784c51ba2180c33c427d83b22c1a11ac6af00a107b62da863902fe2c1c2a5847d16ae29345bd81ad8b6a25fc43592cf1e5a20e495740b990be2c1c2a580b915f605fc0d684110826396c67141ad8172336457d8b070a96401205cc0b91d222c04583854b1b723b340d78d3f18062f0c4ca8cd906262fdc0f68b031e1a28cc75282350802104420992fb15ea28ac695884b0abe328c9848ccb00162c3c61b8dc50aea06b40d4854b190a079439486c1102e17748af41ad9b1a314c3ef8433151e389452381eb196e06b48da891f04f910ce58381e51f8108d60d78b01062607b45818ea5160e152c7868c031b723b3469f90051a56212c2af8ca32612332c5878c371b8a10cc583854b03ca139c11a8f010322063c99d44339b1a314c2198191031e4cea219cdb9001615d43ef8b070a9640146958b0103ca139c28e852317ee0c4c4ca8e9108fa11fc78084ad09320ad41d58123196e09f68fe897b0a2e324c51f41ed960e152c1fd898b07060e147128426830b292c58381e50a96124c1fd82ef09ce2aec42183f482ef16a441240b9960e152c4a880b9030a05dc7f8418595f643dc51540b982ee2c0c4118a9d160e152c0d78afd017205dc7f840b995f600ec24e817f1c4e3b9c06080b906264b9c3718fef208210042088413082a3dbc0c28e5b0572076c01a40b995f605fc24e8afd1606208c54e854b0fca16d44bf80b908021044209827d1cb60c640ed92e71ede22dc6389092817302e423f41b98a9607b20bbca19178633641898b070a960fec0f2849312a206bc2a7923d246a2bec5268b9f089225e44a2817724fe291c15c84710fc619cc219931b03721ce22cec59d0f39291e57d859d0e962ed442b4a31a3663652512c6391df9215e42b8afa8ceb2c148cf83e90ce9261e90c8d3f163a261a50ecea50f2d28664ba885f12a2251a1cacb070a960a4464181d90729267e7fe8a7c932b2c1c2038ac2930f28646ed914292c32c1c0f2931292b316bc34c48db91b62c12490c97f238d246e583850503b22e32485ccb71ae5145e5828f1f1256145a47fc45f03b6177a47ecafd2646141c6e848e79d221e5a407cdb9101d1f3e57e85ff0f563eb48944787a52a260c61887ce8ef7265426241ad8e8e1b3c0f881b518de1b6437c8c85146631e43bd87871e4a06b21fcc3f92451236e25991f290ef419474348578b3a47e240bc4c919ee167440b80b10c721f947ee481794661b3c2ef8d9f0e222a3c89f480fa0ae4be42ef81d28fe71f946b540fd92a2281407e41779a922aec98b81768f9f239c31047c78f32254452387c70f3225445238f85102e48a23e3c771133d1ece58381e507f6262c2738385070608d44ac47b19ae633723d0c7e110ed16568378595198d1e5e30b8b688ef330ec8cf8b808e0725e488d85fd13261ddc48d832f1242216447c87430dbe3742173c18f1c4a0c7c00082e726ca48a21d5d2b907564baa364caad1496210c43081fb0db21fca32cd0d50a5a2b422a7c29702fe331c0bd8a3d07fa2bd20afc6e3156225d40a28a4b10864c449a586eb0cb1040e3b682b9056a040c3d9860712f23744479815e872b260452b41e38dc64c442bb8e6c83a735cc69f8afb1a56300c8d99142835f153c9b08b07035e2bf41598b050316074c3b78771215e17d43bc41d383a62c040d78b0515fa4d840f18b030a9e1b247c283948d932c149b08b07203626640ed8c6a8a9f06bc57e8b050a9e072c80d43d798d20572132d299196d078e9b081d316022c140f1854f04c9078e0d78afd03a62c0458293612036078c0ed84cb07ad09965838299028a099235bced50c4118c6407815c8c432c1479d885683630a643b783d0835f4d840d79361160e074c580876d15222c140c58b0309261654557922505323ec43118fcd06320c5c68d8f011f8206c441845f58c72491a2cac401244915de0a286ea889318e452c4395960e2a342a78fb314e6268c0ae43758f9e2c1208eccb71a5646cc8f1811c83a70dd41ca81d3160507860f08d1d0d5e4c0a1ecd295179d0e561ca8375160a0bbc24992ed03c6153c1ec4429960e269c4d48dd105321dc48f443d9a6c22c1c5568843028a07ec71941e3960a062c80d92a103c2078c92d4395a6c20e541ba8b050a9e072c80d43d7960e2ab48198f850dd50f4658382990ee2116a1cacefd0c6e3bf431a8e3286eb2bf43039361160e2abc25343438dd241e208eccb717fe047446d41d3a6c22c1c5468b050432074c627421984322c1a179cd93162d0a668f88b06851742bc0ae8281134e4272120d19b143a2fc210cca8d161108465838145130d06be5838ab113321ec20afcab10f2e480a0aecdd123d103f66e889c6811b31f43188a228117) (ReplayFast.packedGroup 6 0x34fc695855f26123b7c6e2879907a23904189849322fe431428e90571b5a00bc30b85f71b1a1dc478f8f0f17ee16b46018ecd0bca4a543d685dc8b1b06bc67b8b01160a00e407e8bef08be19cc581829903b61e641e8849316be0c4c14b803b0b1a00e45808b030f320a6458284930ee21bf43ad458d8ce213242d4927f057248dc32a80b5016e292c50b86e510f600041728fd91ffa2c9c966858d06e219b42e6475b92fe42bc909894705e22f92338c039160206bc3cc82990ee216d48f48cad057219522f2ce8f235e1d6c58044438072266454886cf0ca606bc67b8799160a0c4c25985871be63034204843f088606447128af51a3a13342f2899915221b3c36c8f6f14261be440d824f0ef61bbc4ac45e5899249fc15c8baf263618244bc85e510821cca2eecca30bb917965489019098a3ff47ff85e50ce11f460f28b05062600e40d784eb1ede2e7c1788a4d22f22c9c5fe84110826138430e8e2515ea01c23d9cb0502fe48cc80245dd9a5636e469f85dc8f3b3a3c5808beb1d623b542938fc519211dae0c781af062648ac1fd803922360ae43e386eb15ea0a442e9476798a22c9c1788d248eb71e44697862117e6340a375c49306260b94313834b164d1a3674e86b686c333dc264835f0b0503f607e836100722f5458040fd86c22c14339831300722c0458184930f3203f4346886710d242bc7fe84cd0bca0a64498904b05e20d6404883fd16511a3658080390ce62c0c3cc80fd160a0c4c249836112fe16d4346849312fe0c4c4d38623201e39dc6e8835306b237c41728c811c4a00f42668dd50dd51a36556814510862ddc3468a5d06e2431a1b0cb010ce60d8458180390f3231a40a286c1a67a13121b0cb05062600e424983fb20d22b5c1b083530f3203f40c88627164e426417884cd028a484a339c039160219cc3b88f848d671bc465692ae8ce700e48e48799215d18c64608b268c4f169c17282dc8b5b00e40d78afd12fe2c048b6876d0b5a213466f45ad8fe6141c3038ab10f5642bc685884d234515d6582854b03732c140bf9233037113d630192ba89cf2c1c0f58af103ca152c7ba8017197d01260248c2c84a32c1c582854b07f6109c4c583831c490616582825110be0612169cafb1a5647d214ec4c919ee45a214dd1fd147e145a01cc039160909964ba8bac84431d2c16941ed8bfe1ea20e9cd8d15fa074c76840b9a3364b8201cc0b91c8205d40d78b070072104420981ed04422bf41328cb71ae634fc6d88e2d0a962bd45158afb180634ac8d98d8d03a64bf46dc8c531eae079420383fb160624ac78f8f0d08023b347528a4b0b6a269414e8a8f1c4a070c2b9860905363a443cb891f0e963d8c3c6429d960e00e4208841304422bf42a581e51f810a6e4c9876b121e238c64742658a963f0c13c4221960e00e420383fb08ca2c0a0f6c1af03da2c1c2a580390822104c57a8afd1456147420383fb16063c3405c8e411b7206bc69f8d2b0abe2bec60192f71b0a38b474781751b8a2c044958f1f160e152c7668bf30aea3a943cb41ed960e00e420383fb08ca2c0a01ccb07017200e40f68afd0a9607942738265053625e41898abb132a08844218a4b134a48842da81fb0dbe42bc4588395190602d431c83831b92389488792ae85370c4c0f283cb0a9602c40f582b51bf60a3467a931b05362d645478e2505c60d1c1a2803d1c550886583854b16062f44110426580722c1c2a581e509ce2aec4ca80b904ca094458142659496210c4ba81e50a96269491086df20922404857860284a32c1c2a58493030a22ac4c5886b07060e1484c41ed960e00e42a58bc3132a1ecc2328b0280732c1c2a5803903da401457d41ed960e07b40d7803916023a3c05c8e410a9636e476690050a3a189c58381ed15fa07942a580390626109c0c8818f1d4a41a425b84ad149a1c8478f81af092648d427a80b922fe36e469f90051a56157c9848d851c5a37146c68b0117e63a3c72081751d9a0d641a982f105ca426457a84cd051a3b8c1a0803d006e0944132897503ca06bc70f8b9303561d2c9a590290b5a27647b1829d0dbe4c143f681c31fa218c2132c265099a210c634841d0f6a488436c86df0ece40da132cf0f0f2e0994407462796061b3c54e85751e1a2c1c2a58b030626189c259930703264ac44e8910313d627944f48975269628e2313c92b17e605d46dc8d3f160e152c8028d2b0abe4c246c28e2d1b8a3c7c75287968bbb09944bd457596022a740d78d2b0abe4c2457e8c031a7e314c82b91b3161e36846d19349196e328c3e880b1056a17b45d387d9138213240c08e188a3b36343138afc87ab1f9478589d6850f3a7428b427da5ea085e4958c96841335ac5d641ed835e2c0401c81ed16060c4c583854b08ca12cc95893070d9e40148e6820903b22c1a104c2910f1a0ae41048bbb19de2944522889f0fa61f6c90d42099ad625d45808bad0d622adc53282171142322a0f6c1af239a00e41898b01160e152c24992350a3900e6583854b035e00e457d803b093a05fc77381ed00722bec58391cd037107b657e81e514560a1c78082b903d900e65258b0117e63a9474780b91c8205d46dc81af1a7e09f457e9299196e36c49b180391b8a30d48fe85b507aa2c0c54e8f0d160e07946c689750a963b344219135259e17745ab857503a6)) (q (ReplayFast.packedGroup 6 0x161c98392b1014e316487989e113ca27a450b89790e9628e209fc0391332117c2c241398b32339208dd29512f6333c666869d0d3e17dc34d8805041a20dc1f58a390d750446752919f07d230c435b40a7933227ac62c40899496007c57d80390b6a200427d808880132aac5288008813f13ec3cc92790ec102263cc876080ff42bc4ba8afb2136441c57989af1aae195c41e911304f5016e2fe8b4d1211013e4bf85b522fa384c41c804e80ab21ac8e4404f9ba21aca026ca4d16a900d668e9174803f03f45828039006a117c5f7804f003e18e402689990b090136189803b07962c0c77e8888803f03f414b8b05093a00d422f8bef009e05fc02685490a860c4c00f80391332161200fc03b07962c0c02a92a5003e01fc760811b01c1015658182ef254a187409f81a5037a027c2848dea809f013c5828039006a2fbc22f89990b09013e2da8b03007603f41e58a4b04ba21ac9044035960a05fc24e80fd007200d4546805515ae30a41cf804f00722c144cc80b5062605fc24e803b052e0f2c01c835306ca492c77983491de20bc4044849b1d4d0156582817f093a00ec14b81af00aa02c405a8639016e16d44bf805b1bea400c7cf86af08fa29346b18c9b07c604448908afc80b70154058897f035e16d405b8639016a00d4582817f093a00ec14b80fd007226645258e1700b601540588639006a2c140bf803900da029c9198b5680b72bf402d847f246604e415c87e31e02076c0f086f710be25044064139879600ec52580b104ba00e470b899912fe16d431c8a8d02fe0a5c85c8309027225fc7358c7a82734b4c73d808905e23a9c5db8a9b20c904a624d881910f22a3436783f9103e126c2988fd7179633dc4439065261d04463f292af0dae209486d873c80b716d44358317259e347441c828307be0ae43598b2480ab013c01acb0502fe127401d80fd079600e4581803506262b5c614839f02f64a941fe8e5b06a2016c778403596062c140bf849d00760a5c07e83cb035e292c2da897f04ba21ac79688a507c600d40588639053205e409c81a5063216d49bb83df15f900d60d785b51606292c4bf80fd079600ec12e886b114a3cb41f18b0502fe127414b8039145635ec2b282b915fa2abc371843926ee00d4605404d8072013402a84290222117c77b411180720154026842900da2bf4582817f093a0c4c4cc8a9100760a5c07e83cb15ae30a42a78a2b149a12dc05880b50c7202dc70b8ef7158a044401c849d133200ec4a888231fe2389c0608e4d10e21122088d24b1cf64b4c0f0836b05e20e74044828300820aac75381a505722c644bc8851010e46a42948a2d08f61ad466b4055809a2c1401c805508be2fbc1e8405592fe16d4026803915222c140bf849d007603f41e5812912fe06bc2da8b0502fe127414b80fd079621ac8e780550222102c23e8a4d1936358c1f18163016218e40d687e5255e1b5c4128c5a835b0b1457e4163960a05fc18b83191f9104a696b847f20ce48cc526804f1c2e48941e8825d016202d431c80b715fa2b14094817f052e3fc473d81e105e20a0c04382b923dd04a6713808925a625444e34111960a0a5c0bf80fd079600e443591cf00aa133c18b831912fe06bc2da804d007631a49678dd11072013c05880a715fa0f7c68e8b2505060ae435940a7949626643f28aaf0f5e06b2027cb05007215d4515806d15f9013601c8a91007603f41e581af16060134837833d073e117c0d8404d960600ec1e58b0512fe013422f8fb5009e117c01d8297079621ac23c85f50372035a027c36f111101365818b0502fe00ec14b83cb1496097443584631606292c58283cf05de05fc24e803b052e0f2c43591cf1e5a01541ff813920a611f40dc87ff034a04a41cc811101ae027c3a7804d014e43dc0e3895103923dfc233837711960dec027844d02c5118e8e7817900a90e7e58285950a9e2bf21b7c85f22c1097644492a510be22ec79641b996060bbc24e8079073e3b2c35740fd960a00e458080fd15f600ec24e817f1c4e0dbc12e845f037210a456b8c2900da022457e8a2b0c722bd405f8be5138e0d620dcc1b916020dbc5ea803887bf292c43583170de2347414182b916f64aba02ac31700761abc02a8e5a837325fc2da825d08be2c1407e8afb093a00ec71380c102fe0a5c01c8b01152206e49198a6d016202d431c8b5708fa1b444358317149a474c0bc918707be3cb417882b91ede4aba214cb050a961eca12ec36f01fa2bec01c8b0104ba2c140bf849d0a9606e4919847f10d617d212ec25d00722c044d189a102ba1dc47c2425da2d61e4c0ae90af04b90f464cc916b0f260f5a1b7c0fd15f62c0c14b8b0502fe0fda14ccb05016a02dc38740fd85322c1407e8bef08be3bdc5804299960a00e407e8bef08be19cc1898b0115222c0c249879907a20a640d584d3040a0dbc58082990bd600e458286731606124c1898a9100762454477436f8a3a3cbc7988b9308c60dbc3b38aea853300e45808b0501fa2fbc3cc845f05321dc42c68429102605722c6c03916022c1407e8bef035e1e6422f82990ee216342d6803916022c1407e8bef08be0a643b886fd1c6516b62d681af14962e7a2d6c4c924fe1fb43f1851d1e5e3cc470f8a210d6a42bc140451d9b7200e45808b0501fa2fbc22f86731606425414c876d035e) (q (ReplayFast.packedGroup 6 0x8de57d82a100763252112c01915fd069664991af252a260c61887c5034907ae172901083d347f40bc41e187762fa48d741d397ee467a0e4cbf71871071e2a284b707b906f669f82d282ef330c586817682f303b40bc40758b8201d430f41799a9634146978ed51d5a05e20dccb0508fa2ff418c8af082f33d240bc41b183d24c5c1fa41af960a104c58a41ad8326282a0bcc6191e4e183c0bc41a59e763b5462290b102f3312c0bc417b9832257c0b14179992e05de97a81638baa117c2e4413f8c2e37142328ede8267255c2dd4129a2aa2fdc697411b947209ec4ea411589420db2088d2950bc9040e5c58b0681fb344c424407f960a3c9c03f40a7a2e220f499a408999a2022442686fb1ba10226558811519a221343f2870b0fe64b045678dd080ff01cc6248dc1120501e667e8b0480e730545824071949610ca024cd050f720fa201cc6fd0df6308a017cb05091a12ac594401f99ee446c50b82b90f49006e3498dae80332f0c01c8aad003e03f458280190a96022418981af005e2c0c4cc801b016201240f58cf51bda2bc4547818f1c4a0a9430f82e306220bfc754908f14262bec4bc89011a2219dc14e401b807200bc5818a8d00320794556801f15f61e6407e8b051eae152c044831312f2006c24f8ef521e601cc0178039003e2bec5818999160a03f404480190036127c9228a8d18b225e40f28aad035e1e647ab84cd016a15cc3048777132624044ee8dd119be13144f489e711f201c42d78741065e1c62039c0a700e638940818f0080e72c1400c81e50a963894039800f1f8101ce07e8b05003e022400c802f00361264246854b03ca389478082b7055a0ae41898ab500722bec5818999093e49145468f571dea0bc40d7879907962bc426192651fca01fc70b84d709ba04a47068111167e01c437e807901060e841d78ae3044a01cc09991f7047d04465828089062600642a5802f160603f400f801b03ca00e457d849f151a3d5c77a82f1079644fc403803d06a60d12053c2f115f6000420885a705fe07ec13d8cdf098a1d2c93791a280f333b461140719c2e25e44cc8a8d155a2bec93f8703223629a43ed8ac50bfa21044038237133d006e5818039155a2c141898afb079601c401c8b0313322ab458283130a9633ec8448979151a079457d87990796133405a80790ae6006c3048777132637442628cdf11f21f441978b211fce132406d82a5203101c6038841105c6169c63382ff1c5e0d2c0fd801b164d01c65828e2500e101fe5818b0500722a344cc83cb15f601c462c8a0f141a3d5c77a82f1091a126424f81e50a960c4c9328fe509ee385c6af8b1102520d1428f803d0de6201a038c03916062664582854b06262ff423f8a4d15e2385c0188c2d02520d441a0402f803203f4582854b01120c4c1fd84270322063c30f90690926079401c8aad003e2bec1e5802f016a462c03887c726be022484a8039155a2664844801f15f62c1400c854b09260c4c1fd9235084e41a489a876a805f06440c7861f07f600e471282e70dd50066044801900da2c0c84a81e3007100660448019160603f45828f0f1b72007c57e9299007242543649095160a0c4c24982ef1ed22fdc1e58e41213e2af48bb8371005e0d6473b402f835e34fc695855f15f6300c97b8edf1b8a32dc0e98dad007200bc3ef8aad1e3e3b342c29089158a2b1c2fb807f02223cbc7988e1f172628842be82c880ff32dc0e98d8d15fa2bec3cc8c031a5634fc94a897b194614b403f401995fa2c1494c80191e3e00e40178db9035e34fc00f8d2b0abe2bec60192f71dbe371465b81d30fbe26644958a8d01122fdc5828ecd04322ab43b89089003639046d6811b0926127c78690f3022246d4053411b9b7206bc69f801f1a56157c57d8c0325ee3b7c6e28cb703a600e410c8771003639046d6899900322ab48448f1f01fa022401787df12562c141898bf707963b348bb85f7014e04447868b0515f600e410c877100361e6418983cb213e0dc403f40a795f6006c7208979155a074c4cc86cf1b1a2bf43cc8c031a5634fc94a897b14960514421902f0c2201fc6518a6913721f6416d407f92f216d45258843215e22c200dc1a92451006600f8afb011206bc09f8b05062612cc606816308122bd484a803913321b3c5468219155a25e40ed8019093e3bd4053846f18b243cc89b89e113d205dc13d4019960a03f400f8afb01120c4c6dc81af1a7e34ac2af8c0325ee3b7c6e28cb703a604fc2598c0d02c6102401c89990b0a08640ed8ea5212a2b1c0948e411b5a2b143b88aad15ea3c3401787df0d9e2a343cc8bf707963b346f99177151e05e4516807f233e30c41f48f3b1daa1f9c08d801900363a8a08dc1af007236e4582801f15f61e6454686cf133203f40448afd02c62ab43b89095025239041e5831322ee37cc54784b3181a102457a81db02f228b403f897902f606bc58283131be62a3c752897900722ab484a8afd17ee2bec76688410eee34443048443175e3a4415c8d2f24fe3ab408d417b9ffa37442d7817b05722f120bdd1ef06121a6435d83eb19ed046e6318f4880ff25e465b81d31b1a2bf457d8c031a5634fc08d8ca30fb201fa0bcc1af160a02241898df3151e425400f8afb00724914916829113c248dc15c870282c72c142599095007226645468313035e) (ReplayFast.packedGroup 6 0x2ae4632841108262bf40c8827883df2c040f785ed12aa18b416842c9960a12dc1898f9b0d8a0f0c1a242ab9d364cea13ec19108de063c99c41f780162c141898cfb15ee2bec3ec81f708fe2ff42088413149a12a413e8b050016104c2088f5904f22bf437187ce84fb4a2c70c8b1b0df61bf457e86e31e124c2a0fbcb05001614140ec8191031e187c7cb892508ca2bf20cecd4b0ce9040e58283fb00f226040814181958a002c5378a6102e601b422f8b05062609f4155845f00162c14189806d02e629845378ac504fa33ec57d879915ee212c55686cf0fb207dc1648af715f61f6403681730d9e212c3cc81f7155a117c0058b05062633ec0c081b503e21ca4254838d15fa2ff420889251c49060622f800b160a0c4c67d8afb0f3205cc57b884b14de2ab4367806d0fb206745628ac7155a117c582831315ee249413d8a8f03022bcc05d4181960a0c4c67d8af70322063c7128af10c3e0b8c63382ff03022ca20cecafd0f561b8c7848a03033a4462164c52d0c5a25e469882c912f22bdc316852d15f61b3c3ec8b05036e166c3fe818b172d0b26637928b1d521b648688747108232742a08ff28557022c41792a284fb2bec3cc8aad0d9e2bdc3ec8b05093e31644038a0d141e16442cc8c6f16e61f24198830b0d7230fc52d427b88fe33d405e8af083ef002c2828ac5158e2ab422f8b0506262bdc1fd849300f22efc3908db513be06440c784a90c3e02ec0fb807b17c6422465784c883ef2c141898079031e06443908bbf09260fec57b90991f1a0bfc0c0c34b1d5224cc91f417380da002c57b8afb0fb2117c58283131606032c1fd849300f21c84623808b0b4248d45258191031e3d5c17788b322222bcc99d84c914c229bc3cc85e716e60cb405d826080db002c0ec8af715f61f6422f8b05062610045368cb301163d5c98b8cc1070a0e0c9328e25084e11fc91c8b03100e2f6c01f859118ea3c2457e907d00da1d740fd86030efa20ec5b0811b8d9a2c82036cafb15ee178458284b700163d5c0ec875d03f61e143be883b185618fc36687b70d8a0bc4774400b960e002c58189990b0a117c583800b16062a344cc8aff155a2c141898af7043201b45638ac503b61dbc3c1877f0f022bf408d800b160601b457e8219160e2ab44cc8a8d196a076c22f8b0515fe10c457d82b50f021df43bf8783158a2b1c5818999155a2bdc3668173151e337c0c08e9f265e00044208f591fc23aa449986630cbe16644978a3882e72bec58186cd0ede2b145638999155a2bdc579817315ee2bcc57d8b030d9a2a344cc8aad126627344e8891d145a07dc19786a30d421faa0fbc4c91b9620548128c6082e702ec331865f0b2224c44978ce91d323ff208dc27d0c5a25e4333818b09762bec5fe8eb71b523164879811b126621046a140bb95ee466c49d8939108209ec746400b95fe2c1c57b81f7011602ec65b8e090a5a002c57f8b0703ee02ec5e181cb0116145457b8db5212a2c14249831308be05cc155929f25ce050c88890d1084105ce5838ac708be2bdc05d862d15fe25e4698852d1b6a42545828493155a0c4c57d87d9102235c40b9900f193a337c8448841136213220b9cafb15fe07dc05d8bc31a7e292c5cf817280174b0c719840113324a2457d86fd001502ee58380bb25862bdc4d4852d1445002e57f8b0703ee022c961899908022bdc9448afb1d9a328469f8d2b180636e44d4921d00162bfc583909503c5002e57e8d8d12f6002c3b88a228017328457f8b0703ee34fc665808b2586266420092891a562c3c90c8afb180630dc0058db91b8a18343ef8b050926172c0608f0f15ee36d428a9011155a3df453b8e9115120b2205dcaff160e07dc57b8db5212a2c142498aad0626117c5638ac505a6076c53587830eda1dfc218908915fa2bec15a82db0f2a48d405d908285b718b4130868b0cde1a1c3358bbd23890b4e22f8b07158e2bfc0fb8af71b6a42545828493155a0c4c10c852d178618b44bc82b51d56072c57d84230fb220443cc8a8f1ae2426c525884324262e7c13d42c995ee2bec3ec8aff160e07dc57987570116425478f8ea517ee324c8d789910592167c72084ff0f0d0b2657b8afb0fb22bcc5838ea5155a462438a91270e92341447886b6853b2bdc0f884a483ef2c1425d831303ed05ce5838af71b6a2c142498aff212a072c0b982ab1e3e2bdc31689791a622c1c582831315f634ac3ec8799180619647208d71138a132414e8f0f05923a4454885ed0d62359c31990a5077e1b02164cca115ee382465b8db9243a307c2a98d810f7a37146d68b710c1a1f7c7668aff08aa1e1c5b2897a855714545838af71b6a2c1424981430556117c961840113324a22155caf70c5a25e46988b07155a2c14189929f25ce15ac15c91c309923514210829d960e2ab44cc908884fb2bdc31689791a622c1c0b98aad160a0c4c581821913321e0c3bf877d0f020c9c22f8ac7158a09f458186cd16062a344cc8af70c5a25e4698852d155a2c14189859b1e0e4ab46378497145a098448e8dba84fb2bec973856b1bea434415c90890ab107de32884931cee4b0a0b9cb01160e2c141898aff011607dc5838aad179a162422f817283ef2bf457b861b12f219440fb84a315f509767868b031caa4d4c6828ed51a9634bc7568f491aaa045c625827d02c5)))) (q (q (ReplayFast.packedGroup 6 0x2c0c0658afd009217b44aa816518d20b5403687990d8101b60ec8975160a2bdc98989a50d62414439c8821147501265818af715f61f6457f804300162c140248f0908ca27c44b040498016395457b8afb0fb22bfc581884b1c82328460f8d2b0a063604601806d1a7e2c3c61b8db91b8a41dc5b88c331d2213ec62993531a9630c40248dcf0a5901265818f0d03b2010c5829313134a3a940248ecd0301032e0058a4b09f625d44218af715723c243948c7526d2219c186406d95ee2bec3ec8aff00862c0c4258e4112563c340ec8c030016292c6508c1f1a56140c6c08b7112ea210c72a8b050316433478f8465134a2bf485682b31b7243ec4158dc5041e30cc83b81311d9a3a940368aad0f320b3c534406d9b7232842818e55160a2bdc0368d3113e602ee734819c808725d45828af708be152c72b8585160e10044cc8577155a0c6c71d8b030bc2380c6f08ee10cb6396410a814104263d0c215804305e501b613c80bd08224cea015cb0513160e0c177849307f6292c421886b063206c2005cca1183e2c1457b8313001600ac57f8db90a960764036817f12e20a3c5a1905b0ad63c7c65b862f057238245e1855323862b54045825320de2d5c839848f16063c3420084a907563b3430d892b0e4625e42c98e911b1a42b43fb928b130e371455687131d4a2f5c720879680db2bdc316806d00562bdc4aa85ba80db2bfc0058b010a0a2c142a5802b0626032c0368b0115ee2bec3ec800b160a2bfc2a5802b0626212c05d82ef020641a403c8999151a397c0c8818f1d6a1e0c30f8afd0cb64c641a58f8c817702ec0058b0515fe152c0368bc31602249403a81d9262e17f425340bb960201b457b8afb0fb2002c5828aff0a960c4c5e18925017638643a58a8f027209ea05dc00b15f62c147ab8af70fb22bfc2a5802b062631bc05d8aad13322a3472f92ad18b227343c1877d04c233ec1f6811a8177002c57f8bc3056a2c140e3892512f22bdc4258afb1eae1f640ec854b00560c4c05d8401145241f41c18ee124ca3894256882b185648e47b980f101ca1b1440383f1007e0e1c16440bb960a002c57f854b03b22f0c9898925056a0c4c05d882b185602f4077820315e23eac98b8fdf1481032e581814700f204ec10981910c3e453c770897880eb2bfc2a583cc80db2bfc0058b010a0a2c142a5802b062625e403a8af712f234c45808aff00160764582854b062601b44bc8af715f61f640058b0515fe152c18981b5036e38648e183e70b322a3c37e87e30fda1c9c3968c75126a2ad46548bd280db032c1fd8493020642544cc806c81972c0457b89791a62044c69f8bc315fe382465b8afb180634ac0058b050a9636e41898ca118de032c4bd8d8d0dc62ae478487290ab631d49458fdf1a3d032e57b89791a6231bc6dc8d2b1c12328460f83811b0232dc3de8dc5109639047488afb18062c040898d3f243a03b46d68f0d16e2183430b8bc315fe002c5828f570fb207642a5802b0626260c94a87c518623b340c08aad13322a343cc8ed30a5a31644e683bf19be33ec06540759606051c1fd849300f2084c0c88ee100ea453a0c0d3130a2d044e7868af7109639046958e091942307c1c08d81196e1ef45b88db91b8a183457f907f00162bec5828f5718061f642a583130976062c65990cd1d6e2ff42008723100e314c2cc8f0718de316475287890d9a044a019caf712f2494a015c00b160a2bdc22f802b00662bfc0bf8b4320b6465c31782b90b2505ce15c8fdd15f900ce019802b0016379c0458afe806700ac0058b0516863284015800b1bce34fc665845f262a3c7c90c8b050626307c57b8cb71c1218b45e18aff1b7241cc83781e504a64084973856b095a2c0c786840121a20ae41d5892b0cfe3b348e18d8d1c5a1fdc264928b130e371455d8a670e263194752803302e62bdc86a887125f505ce720924b0f2e0dc442d8e90805700ac57f414f840a07c457b8b21236103ee0db8b8681972bec57b928b1d521d1c4208c6080db2c141898b29262e12a4945402b82e62bec22f800b160a2bdc015862d12f234c40658af7005618b44bc8d3103022bec0b986cf00da1f6422f800b160a0c4c08180fb093e201c2c8859918de31644e787850f121d7436684c9102a337c36384c481f7002c22f806d02e6060457b802b0c5a25e46988b0503b22f0c98980bb194234ac83f8afb1806140c60f8d81186e1c8c9748d8d1d4a0c4c0818f0d109639045b88c2f1c1232dc36787d908fe2ff425d84a91a7e03ec08981b70b3238646b883e7126a1bec37e82f1126233a2065cb0101162a745d080cb0ed1044e78f892b160a247c26484151d9a239a05dc50515f61b3c0ec8af70fb22c145478191031e2bcc30f8c6518de3e5c55d8ea9099a4a2c42086d90e8e1b342a0877d1a1900ae0b9800b15ee2bec3ec81ef02e62bdc425818115f61b3c03687d908be002c58281f7093e201c01f85910b3209f405d8abb18ca02f401540bb8016076422f8b05017610442098f5900562bc44928c1115fa18243718a1e81772c14189845f00162ad45208cc11fca12a41c1928b09a60aac26780bb08be002c660838305560764582907d1676083c7cd82c918260f6c1e182e9070e053c08984c6817702ec57e86e313b63eda0fbc00b0a0a06040b9806d08be2c140fb8abb0f6a) (ReplayFast.packedGroup 6 0x8d65838a8b189d08ce4cc8b0682232c1c4cc8db9003235dc0ea818f16020bd465b936301662c1c0888235046612746958537136a37145f684931e1a127c1648e411d9a2a2c2678291125642ac88191b505aa0b3478f8311031e00640ea8ecd160e2c0408882f5046a390411984931e1a35dc65b9363016636e424e8d2b0a6e26d45f68dc512560b2424f91030522133c54590ab236a0b541668f1f18d237444bf8fe10182409c5078a0d13ca27a42998b9114ea09cc22f8ac7158a1314780801b05e50c4657e8fdb26ee117c5a442f3860638fa16acd2b12fe35dc13c860b19463ed42fc932d15f90b3672a907716022c1c6a585e5155a210c59c4233960e2c045458c4f03aa063c22f8f010572044458082f50592133c1198df3169221ac027423383aa063c58082f508be3c040888291188618e41668a4d05720b24267823305a242ba119c97f160e005c00784cf009e4a8457e8ab11bbe11d411942d18c06475a166c45f1e020ae4164897f160e2a2c00b800f0026133c048847d10d6102c600804f24024a8457e8ab11bbe08ce3d785b10a1d04465838111059a2c1c4cc8233160e2c0454584cf05aa117c71e82d085ab08cc5838b011516133c179801903aa063c78082b9160e2c04119829114ae18e46158ed905aa2a2c4c6849f10460d8c4a890bd13a6103c2648ac7158a16a48328cc885eb0a4405892991886309c57e42f385a21d8a16ac017001e004c20c827c846712742498e4102ea2fdc189818f0592127c0888b0716022a2c4cc910321560bd45838b011516127c4cc90ab220600646bb8d2b0abe02cc786818f03aa36e414882331e3e3f3c93b845f172108ce11986e5160e266424f845f08da2b6c60989e3221108ce6158cb7236a14dc4da8dc505e6185c695801903aa0a440c78c2b196e24ac5808ecd0bca08cc6b283111b72005c0078d7725421e6c69f8279180646cc16a43118dc62bf217ac2f508be292c5838999031e2c040ea82911856303452b8f010c720ae41198b91140e2b1c5628a0d141e006c85c42f5960e2c045458c4e85e736e46bb8d2b0abe02cc29b89b51b8a005c00784cf1b5a09e430592a1194617e457e42d59ac24a52119caad160d04465838b01031e00640ea8ecd1b720a446bb8a4d096612ec78f8d3f133224ac2de82d5093e11ac2348c2b14ae3c0465b8d73136a07cc6e282f3158208cc6c68cdd20ae1f7c17a8f0d06221b948728c13037a030485087f9192639045fb811086230b540c781d508d63c0425d8a4d05720c442da88248623063c164430b831e0b2217ac13b0832099a119c2b9160e133c68786e304661dd48728c1310622bec06088250b5e308a179c1d50522063c16a846b1856293458384b31c2e3c0415c8a570c7226645808a8b15fa2ac47ed86e321122b147ef8a13141a283c00d90b885ab12cc58389991602063c0ea8a8b05220bcc94c8a4d031e075458384b31c2e26645808a8b05220b542398a571e0218e415c8fa712f22b14490901285e72bf45588fdb0dc6422422f8c43158e2b147ef8c2b1e0218e45098a0d141e0ae400d90b885cf2c0448982f515dd0b6e178808685ab2c1c5bf8b01031e2a2c23f845f189d0b4e5838a8b1f110b3e857804e859b0c4c0c78b0115160b341678c4e85a32c0457782f508b50b3e22f8bfc859b063c00780130a96477a164cafb093a316a155c3130c45046e08d800a854f27b4790429d8a2a184c53c427d9a363a84261427b88be2c145948409012109e629b8d3f180628c2130c0b12039094e29b82cc84733c6c62a80d6846b0a4442f91611886086642f895121ed08562a182a68427117c943420f83963102101d3491ca507de0ea902c83df28cc45c859c83cb29145168a26836335dc2fd84950ba1067e6bb9363016635cc4da8d3f15f634ac60191b319c1060662d86ae82cb01f408280da81332bec150803b093a316c04c8235033d051e15c92368273140473e40a197de177a04ec09d0141009600580248237006457f411396022bdc4aa800b004a03ee0f882050e11022e36f92ba80db002c0128af710b61d4426488bd117e2a5a021c0fb15ed00ae4c2829c8017010c0158a5500562c0457b895512ea2c142a6800b16060fec57f808b16ba2512005c975160a00ac5808af712aa153457f808b219a00ac57f808b16022bdc2f6895515da24540058a4b09f625d4582854d1086119457e90fb054a0a3c1688afb18de1ac435f906c80572bdc316802b00da117c089806d160a152c57f4113960e16142008999251101b6015806d0016292c27d802b12ea210c5828af715fe05fc5a191971a620ae470992cf23ae470c4338b570c062b32036cb0700da002c27d8ffd10ce4722036c219047201b2065ce4102f100ae0158af70c59027e3ab8b0680932bdc316404395ee18b2015cafb15fe00ac021804905de2c1424989751086027c1f98d5d086a38bc967409f80562c1c036c00b15ee14b46ad4049960e2ab40058a4b09f625d442182191ffa1df443386cd0619010e57d800b149600ac5838aad09f625d44218b0304323ff43be88670d9a0c32015caf715f61f6457f804300162c1402483fb09260bbc0368aff15ee2bec3ec80430092002c04f802b020501b657e8f09019627c4202810306324cea024caff15f6002c57b87d90086292c27d89751086)) (q (ReplayFast.packedGroup 6 0xb647434043955a210c4cc897f0b6a3aa468c8c6f1ba24a7201ec03512fe2c142a58af7012a49e44cc8843028a2ab40c590cd01962c142a58095006a2bdc866818b03b218b44bf83fb09aa138426d803d017606d400185ab0d121d7c3c7868115fa054430486671c02482c57d82a503fe010c6288062819711f45268b9d230628241af8b210a5e18b44bf85ab0d02180c36f84c48177152c8668aad108626644bf8a4b0a5d00f60ec8aad1086266457b862d12fe3d3c4aa8d67241e2b1c562818507120a0c57d82a521de17a412d8610806b32dc9b18b050a963b3401a8b011d1e00f408d8d7703b202cc5b8892b01761004203841108260fec78f8f0d02c22bdc650862d1c1225542a98bf3200226d47208c2f01962c044aa862d12fe1d7c1e48b850e11032e57e8d8d1582199c66e8d2b0bf62b9c8c88ea50f2d02ee495803d03b22c1401a8e8f1602152c6dc80bb1c82032c80d8df915f9061615c82b30f1e43d457e889708ed05862a5829115ea321c6fc8afc819732dc9b1811b1aee02cc5b8884f0a963b3457b8ca11c122fcc6b38553219a2d744b989b51e3e3c343058dc51d4a1e5a05dc1d91602152c42f92d91ace068457b403d960a152c0ec8161007a149420384ef0a3200d4580853b032631a405d8afb240244d42a5809503b202ec57d8a4b0a4a33dc06582b91e022a3c00f8a1713f6129a065ca4b0b6a25fc6f2873d195a37444fe92c48177400c8e4403d949624ac78f8cb71ae634fc6d88095003235dc4da80351d1e2c045828e551d9a36e45f68dc5007a05fc5478afb1a562e7c13c93531d4a44d466c8bf3132239a4065403d996e35cc69f8db1012a00646bb89b51b7237145f68035160231a4525816115820a440ec85b51d1e25fc582854b1caa3b347808a57057202dc31c8af1061219e40c280bb26ee32b44128d8d231e39a4372803d051639048de8d4b033a180c66f419da05220c46978791124e3c34143418580e21b4457d41619bf22bf205dc2c9012900d65828161196e4d8c4bf8b050a963954766811b1aee07640598b710b6a353c57e8d8d26ba2b0433389611a563c7c7528537006a24ac8e487fb1c02269466e8c3310d63904148825120ee0c9c573802b1e1a464405d416182c2025400c8291010648c465b8d731a7e36c46bb89b50a0a152c72a8ecd12c23c7c4958ac11b9a3a9482c8cd908ca39046c68db9030a33745f68dc520ae3c3483b819c82c32bf46a740958016009a014c3a700523d1c70e409381da46bc0b0919080c3028c11480610126025416141299a5e008c09443779606440c2548e4286df10042038a4b21a10db6547927f15f50d6e2da8c47195a44521a8d0ab0ca6127c29c434b85721e32127c24f0f862bf21a2cc6f19ee132436c8fd286632bec3ca8330867b1a1c2fe8b608663259493f432f8fd22bea196c00b15f6300c57b8d2b1aee170c560883e82e749640b98282864f18b457b431ba3d61b0c875431185721e320e7c1cf1ee906c64c781b0813b2c0c04e814108490c2e5268a4084b721ac526888d1d6e096a17ac0591c31044e0d5811285e7223c44d8899152a0c8c42d42d595fa149417c8480854f00946378af714120d6c69d4253836a010a11acb071ada313a091c313093a0e2a06dcc85257501a60de9190807b2b046bb8db92532371465b82a7077500d657e8ac11b1a35dc9b180b326ba094a004cafd046a117c09182910c72083c0c78111010601a431684cf1ba2005c007803503aa040415c8867050225fc11c803d1bae036c2da8867160e2684646897f154600241648ae119160b5434a842f1f390b5633d85fd1d01048e583823508be25fc267893d10ce21a43b041018c7248da034cb07028a133c08880691d2208d422f8b07125604040918b07099e059c0b78760824742bc78f8a4b0b6a25fc2a485431d9a0064041829115fa3bec5608d8d03ee3c340c78017001e35dc90984c51f8e3c6c17888191bde083c01a82391b72328c74b8e41196e00ec278812302ea067c850860b0c2e324c166c3d90f0d040652585b5046a150c22f806915fa0b1457d86fd02022bf41628afb160e133c37e816f0ec1040658384cf00320b1457d899912fe044404182911df6075474290af2426131431c862d1bae0bc440c8def246e083c06f8e9705724bac412810113f642ea11acafd031e30240ea8017001e4a8478082b90b6a292c166830b104a27ec4fe81fb099e42bc027831304690b36583818f181225fc14881d5059a2c1c267886710d21d82166ca571e0218e415c82328517005c0078db925421ec482b4273803235dc57e8c09196e4d8c059935d1b723712119ca4b0b6a266483d8c890c2101a60c78b0712fe0444267823300d226841558dd108be47a449e85bb0c06225446f890880d32c1c0c7801904662bf494c82c915160444041829103ee133c0348b07031e0754119831315fa4a64148845f18862b1c5628f010c720ae449090b9046a4194525861080d329ec3b1897f151631a41458aa91ba243e40348303113623a44a9894b0d0212f45db4235896649da119cb071772133c6e88235160e063c0ea8afd25320a4422f8f010572475c4908ac5158e310c119897f04e6063c00c8afd04660444041829103ee003c00984cf1f3e3f8406080550c0648e485788eb21ed09ce8d48a4b0c21) (q (ReplayFast.packedGroup 6 0x47c00088350f3e16bc4bc867881872ac458081551606004400a8d6515e22d5a05fcd8d19ba415c3ef8201082202fc7cf8f1f1256030c58190bd16022c0c4118a8b12f22c241738aad23520d32061ce41194a127401d90671b5a03b41e383d30192033c0618b27021e36241238ccd1ebe421409590a11d724a544c18b5b0d19080622f8aff002e005436841ff95fe419c5268155160626646fa800121a207fc755846515f907fe556899915ee18b44bc8d31251616a48e188fd0572072c2b541fd95fe0a3c556899902fe117c6b281db0ad6047c61582b912f24344844819c83d3005c00a8f53017e1b420dccaff08be0554581816116022a2c0008afd156207a42008411017e1bb47a988ff037220d20f4caff08be005c00a86d0837321a487b419d8b2646020b0c45f02c22bfc00b80150da1058657f845f02aa004400a80bf1f3e05840f18afc82c3117c57f817f160639ec14b8c090396047c05d897910be08ca0aac3fd1af1054e006801523b504c68cf8f1f125637fa092cc5108be2bec05a849d00760b24357833f15ea02fc23f41218c72295a08dcafb03b200640d1811b024202dc1488afb02fe295a090c03515e2401208fc63914ad046e0bf800d002600548ed40d180c604045c18dd080ab18e452b4035806e015455c8b05012a062c421854b01a200dc582854b012a00d4208841304d10346068811b219a3c1208dd3110db61b8450040d1949a11f202acb050a9600dc04a81d915fa380457b862d006a0aec421897500aa21ac18c86af25c22bc40988155160207f412293171d7d015601b8035160a152c04a80551b49032e5808e8f17e60a6a02ac037160a152c04a818b15ee076431688af1c8201546508c1f001635dc0598b7126ba2bf45608d8d006a3aac695850319ba17ec6198e0105120a4c15d884312ea395405e8af11b72388c82b80cb0a4a38c410084ee81972bc4752892b1d9a3c7c0658abb262e2d4c0a88b011d1e41645f981e881973c7c6a58afd15e241f475290771d9a24045ce86090f4a1b94291824506fe08040fe919f1f2e31740d3861f16023a3c5f9817880ab2c142a58037012a076457e8e01054a00d4755818b15ee18b442189751332051455690cd00aa02f4578847d149a27fc504835f10a64124297925f055e0a5436f89bf05c2355a02ac035006e0254582854b1b4900de01e8b01006e2c1401a8bdf05220764058854b14ae1e3494c8a8f05722bf4431804d97ce3a0201ecb05006a006414881d90162152c28280831a46295c0c781911c4a187c57883cb0d5e0b8c63385c5075a03445854037960a00d45a18afa806b00dc43484cb02ce05a406585b512fe00f40ec804302362bf4292816102a62c1401a854b009a0ae405d856b031e2a3c57d90fd0b462c048f48a6714962caa026c53f10d2132c29285b5080e07644bf854b061219e402a854b0d5e2df40c782c903721bf402640559bea00bc57d8eef0dfa2d546ea8a4d061629449329069181a169c17c90fd09f2481c5808519128a0674092827104b500de0b0811b15fa16d45828043080e00f40ec897f0a9600dc08f90610706389405d86790c06131440080550615047e01e811b15fa2c1401a8043006e05842da840703b225fc2a58b01023e063c5fc8fe10176030433c80552472180c611411f960200f4065811b15fa2c1401a8043006e07fc0b08afb0b6a25fc0ec85250a961abc1148c5112aa08fc0c88e250002169c2628403049a047c3048c04823f0ae40ec8afd0a4a101c2d382f90a9600bc29f82911c220b5410380030242047c34084b106060b1c963424d8b6a25fc3018678847f101c2a5802f0a7e2bf429285b5052207644bf80bb14820c2c33c84b1104a1824372823f049a418c1038af504a2130a114c035006e05844bf8945215e180c8eb822911f1096e3d2858284a300c459842078a4a101c2d382f9240e2b8c10390c883ff101c2a582c50da100de5828043080e152c267825b099e2c1402184070a961b4401a84cf12fe00f40ec804302362bf42928161160a101c148854b03fe0d2c05b8af521fa169c5808403240e1abc10c82f9050e2a2c15c86c30df6268c57e86090f4a38442408ca7040e00dc53792cd1f6a3b941288cf0850f08a447c41ff8d86032c37d80351346133c2da897f007a0764021811b15fa14940b08153160a152c184867d050e19f433c83090d861bec4d184cf0a4a101c0ec854b0322389487e85a7160213e4201920715161abc27e82f9005e07fc580868912aa193c324864d11221a0a0ffc1ff0f4a09c40ce4287850e101c2a586af1be648e41858493204e3e948708360850f2c0487e80111f81096e3688afa84a30d041789166845325fc3348c0483ff20943a28f1d1f4a33da0cec291246e0a3415b8ee320c6399a0b0c03d019616d4582829103b2152c31c86370c6a177c52b834b15f638940008de50989046e01e829103b200d4582854b0fca4c9466886390c6e177c52b8afb1c4a371c66a40cb807a076401a897f160a152c0c5901b15fa032c08d80630c0e19e208dc54b12fe076480d8afd0b56046c3ba877314de42bc7e381a08237152c0ec818b12fe406c57e80cb156203f657e860701f9032e15c8f008087010c01a40bb85723c02031c6390341010e93c80430b56210c4bf8a4b1c2634644538dd1215e) (ReplayFast.packedGroup 6 0x4a3c26985ff037e187402a8c2b02da29ec55185430a9245dc9258a850786065c35c8b47166e3b8413182bf0ca904f639f84c918de020441d8a0b02da4b9c2a1854914f61464815813d032e492a024cb0703b214142a5856b057200cc55d8ab918ca2bf45d98ba50092164c2a8403398062bec0128b0506262c1c0ca854b25ce25c46a98d151a724a2c1028215160e2c142a586e30e362bf47558049006508564218b9c83332e747ef8845142a0ed20cac40116ad015657e85ff040a34545908b6080a300944cc8aad160a05fc57b828f0a9625c45a1919700aa014494540e3804a2ab40058c0315f60a3c6a98d51053a2cb40e58ba50aa228bc062c1cb160a05fc57b828f0a963aac02a856b00a30ae42c9403d807a300c1228b01050e2c1201ec051160e00f458080830032300c57d828f0ada2c0c627851907963fa413d8fe901c62a4a054ca491c2d014601e8b010032300c57d828f03b20f2c142403d80322c046018afb1aa22c140bf828700a239c47de8383070a152c01e861f15ea065c0cc831f181e0d945fe4051960235446a9875925ca1d4c6018afb03820a3c0418b05050e09140548b07133200649478c4f046a2a8c28c8a8521862bd40cb8199018a1ae411c83cb10d603840328050818b2c1c122828f189e430c0cb8a8513322a8c10a808300321ae40d4823910ca060c11983c525360652054cb0713322c1410a817f0032000405480cd018a39ec6278aad1546289454290c314e21ae40cb819904722f5c23f917910ca195411982b90a3e2b94589424583b2091458342878106006457d828f1606114428a81f707823762142cb010a0a020c67383a701c609ee7a381be84b7048477e424583b6072c1228a2e84a329fc583424d960e076c0e58b2f048b2ac457e423f85220acc080893c8467152c2a48e3516223bec57e41499f7a104c0a44229960e040c4b08f0d1e3e2872103c1bb18062bea100caf710d625d478d4173956205ca0ffc0b5006906e6148828482e720d453b416d960e2bdc4cc81a902d905865478a56825335dc09440c981f62c0457d8aed12221ac468b8dab095226b44d588ec811725e42d486070d0901b658080c315f6005422f8af7022625540368b071516266457f8ba719ee022c71083fd092642545478b29149612a43a885990b721842045c0c315f62bdc580806d160e2a2c5d3811308be26645568955002a03240b08af702e618b457b80c315f61f5c22f8b01022601b47c38b0713322a2c5d38ac5158e032467b81db12aa000404581b90bc62bec0ff8145160d07fe26286df269506e657b8b0115da3d142e3893305b21cea0b9c0c315f62c04089806d160e2ab44cc8af715162e9c4aa80151bfa31bc764849f09521b6413d8a5282c338646fe8c6f1d92127c25486d904f6294a064c001151e337c1bb8d3681172bfc0c5862d054a01640b9406d9d4a03240618afb1806292c57f8ecd001635dc695855f1942140c6c089b51b7237140f98011002a2bc45fb845f011601b44cc819319722efc69f8f0d161e36543ef80cf019501b6008801515e2030c57f8db9149603240458bf700da004400a8af101862bec22f8dab0192292c0898af716022b145638a8b25622efc46a8e190fae058417e81b880db2bec22f8dab15fe3b340ec811315ee2c0465c92b1177e440c036800108e211747dd8af715f606dc3a590e112520c6c2b7406d83fe386457b8afb0fae002c6bb8d2b0abe32842818d81136a36e46e281f318062bfc22f8cb91a7e2c3c6ca87df1b562c048818f0d25622554089800100da1d2c2b781e90d8647ac8cd84c50b1e39046d680cb15f62bdc5cc82a512aa002c3a5856f01821b0c8cd81e90cc241d457b919b12aa19848f584c50b4a27f44f588e1120901b60368b0083ff044c580897519a507a657b868881172c0457b895502262bec000845f0966022c5628ac7133229bc254928b15be16648cd81b90d4e1f5c4be408b96022fcc747800b1aee34ac2af8ca10a0636044da8dc503e62bec60184bb1a7e2c3c6ca87df23fa2fdc25980cf235e34147668ed50c323c7c0ec8011002a2bc457b8955019601fc7868f490a023ab4277808b001635dc6958ca115f6300c69f8b0f08ca3582045c9831c8225d442190d3213648848008301011506e64cc8b0102c221145048a0d141e159a0b0c5a713322c045458011002a2bc457b89550c4e0b741788bb724222a82095ce19054a0bd408fce8b0505033e6bb8c9308ca3582064ca4b15fe3b340058d77018634ac2af8ca10a0636044da8db91b8a07cc008801515e22fdc000845f188e2ab455c8f0d15fa36345608cdd1d4a415c3ef80cf096612ec06440cf801635dc695855f1942140c6c089b51b8a07cc55c8d8d19ba2bf456090570fbe2bec0898af71602117c3da8519174e33dc6238f0d155a3b345fb8dab2136033c5598aa515ee064c4f2910311aa2d3c1bc85990d86466c05c84c5111e47ac2f1852107264402067ccb90193032c2788d9c81872bfc05fc011002a01045838af1002e005422f86d08083117c0ff8aff08be05547868b0302fe36e45638ac50022005400c82971aee05845808e8f03722b0460490fb039628f40208ecd196e34fc6b9856b023e02ec2de89b503e60adc6e281e9017e2bfc22f816101862bfc22f81b9039605fc60482970176))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6437186df15fa149400f8bef09660c4c5df401f9606021c40d8dd11042206c0ec8979003e25e435888d9128629bc047401f921a17f43018cdf003d025e4bc8d58806f2fbc14881d9014200e40b082b90b6a2d141108a5703222c0404b8e25006e169c5818403157640da051d125059d025e2668bef05220764050803902c20ae42da8b01100208842da8b45206e299c0ae85b5157d00e605082b917de076413880b7016a2bc40a18bef04e20c4c55a831317de02dc05a8af104e2188c01c81d9027a3f0431c80a10032057c24985010276378c244898904ce028c04b814b02b5057e58082b924fe2c0c5459239124223520a1c0370b6a2c0c0a188250dca20c414c4143949a11f201cc1d917de09c409e8fc1099e0c4c05b80b515e218e458080a105722f0437e92f1055601e491c8b0301522a2c01c8b0122062c0c54592010572050a01cc039098a0304380881b1826021c3728a0d141e20942d48dfd064a34944a986b50d26200a0a1d13512f2180c933413d81420c4c05b80b515e209c431c8bef0002169c09e8cdf055601e491c815f16022c0c54592010002337c8818bc105720bc404389cb0e0225e45808a8b0152050c5078a0d16022b2c31d91a900360c94401415f955a4d9209ec0b7016a2bc41388bef027a293423e413d827a028415c82211602124c24f91351bf9050e5628a6f18da46a209ec0b7016a2bc41388bef15ad02865f781d915f602840bf9233016a0b2436840e7a46e3c040c78af481c725e457b862d1eb5023e2d48979011e3e1c2d481b7036a25e430486070c0608f415c82b501c60acc15a82b914da2b1c5628bef039616a44bc829101ce18e413880b7016a33248f78af1006a0b5c56b8699027a2a2c66f881b09262eda09ec42915f5039e62185df06d9038e57b862d1645023e07180e715ee18b43448b610d0a38fc04787e50479039e94c845f0522072c4bc80e3016a01dc2e982b9108e19ec34d80de81c7038c94c8af71a123e1c5a18afb1ace2b7c85740e392f22a2c07186390c6a18b431b8aff18ae2bdc0e58291041e38f491b81210bbe024415c85a9151e2bec0008e4519f2096433d90e11eca37445268339058e1c42071c97911e60ae43838a8b15fe072c55688d70ad62bec0738aff039625e447982b915162ab446b856b15f63e1c01a88c9158e2b1400181ab01c60c447808ae3016e063c71282f711f22bc435785a71f1a41949a182da81cf0c8c57b40e392f21bbc47940d589321a42062c193220502fe6b5815e81572c0448888f481232bfc1488e7280fb18e43168e1515fd01ae57d8c031a56157c9848d3f1b2a4bcc58740658182050c955405581c21a3c06b40518522107420f82e51a36469c261404b8a32141463f832b1319009e0138b04807b2c0430f804a804f300c028805506320044006803d15f6009c47f817f093a06ec69c845f1aa628ac82d827f15fa2c1c15c8ab101224b5c5ee8a4d0f4e1c5c1c8405195f605fc013849d18b600f405a805115e901566018afb02fe009c24e8c5b007a117c0a98fc900a3060405f4027804e300c57d404996022a2c5d340338316117c20089991336267423e8b07097600d40068013002a13348cd9199215e082a013c00b160a00f422f81bb004e0c4c0198401204100ce01e845f03762c14005802706264b9c69c8d531aa2398457b803303963aac2b582b90c5a164c39f824b1bea2bdc2c98979004a4a2c8db8abb0dca1c6c13a884680672bf401e8d531aa239840dd800b004e34e4019804903b20142024cab90dc6117c582831325ce07140e0802515ee30a46fa84b703fa35f4580914b05460662019cab90376002c0138032807b00f40248af70c35012658280191806012403281a300aa00d2032cd391a2a00f458386b112ea4d4202ac54b15f605fc00981528093012401e8d151a724d3a024cc0315f605fc14783f7062600ec00c803d251e4a4402a806518062bec24e817f05920c4c14783f71606012401e81c11aa63544972802106d215440358519223e2c1c03e8afb0666474c727407d964e3a54073807d096e41ca03ec3d3078e2aec771853d048e2ae457e406b86d2255c57d817f051e0fdc581849d062601ac4118d2480d72c9c1788d2480ab452c02a8b0703b206541a8851901562ae457e406598062bec24e817f05920c4c14783f71606012401d8539157600f46a98d5100ca0084069855100d6300c57d8abb0626019424e803b06d20d2416f81d90a96300c57d817f0592396a035cb0713322a2c44190bc80cb300c57d817f051e0fdc164803b003200f40df914b00fa0154583854b032a0d440ec851909da019407080d51ea22bd202acb0313322a2c1a8404998062bec01d803d051e345469c83cb1c6e06fc2698ecf0796020c00c83491de60e7457a80e100d63d8477b403d9602081c6018afb1aa63544147803d15ee2c140058027009200f4582800b040e009c189802518062bec1478b011a2a34e46a88aad1332038c0ed8055007a00944cc8aad0016081c0138b0518062bec68a8d39027a25c4062928a827b00f40128999155a002c1038027160a2bdc5808c0315f64a6c4bc862d14f63b8428c812280ab2bf43718051027a081c69c8d1518062bec005802701c6076c57e8051004a26645568b0502fe0c4c24e8af7051e354c6a887530eb2) (ReplayFast.packedGroup 6 0x8d676c8b068467006c96d422fa23e2c1a113d087160d089600d92be83cf079c58342238036151a110ce6d160d05160a28b06843b411c583421593662c1a105d213160d082600d8fa2840f281458341fd8c222c1a0e9c615160d073e85e8b06839b430458341c780361fd20e2c01b197d07066e38b06837f006c63241bb91ca2c1a0d1c835160d06664568b06832f006c27741818e662c1a0bdc9a1160d05c64d38b0682db2a04583415f950e2c1a0aeca6b160d056e3b98b0682871dd4583413f93322c1a09eca85160d04d64d18b06820b2b1c58340f1958a2c1a072c725160d035e00d84e8814326a45834097882605c2047cd2f00dd01d60e681348037006c5824071852201dc05a80d680df3a945f9914880c3041408387be8037006c57e86071562129a014c09b0051006e00d8afe80bf46ec483403995ee2bec02c80250b322c6c9318c12803f4684754401b803e006c012899912f22ab45f7803900be3aac4928afb006a0c4c03a924100c22a3c0c58191031e389430f82e305fe24047548677114501864928075056a009401a81c706263aac57d850515ee18b402e81d919ea30ac02c8fe5247203c4072829321a24a2c0018599110a094c8868da9100e314491a80850182123410e8247249e2b8a02fc01b12f22bdc3168d31003e00944cc8aad211207645f7805f0cce05fc8cb809505720c4c8e1819d25ce1b6477f405f8036009457b801f15f6017c00f804280bf25e43168d31015226645568ed31a0218ac5628a6f129e2b7c02f84c510823aa45068a0f25ba46a202fc9790c5a3a1c3238cbc8087219c01b404190ce05143b040398036007c0128999155a42240ec8bef1602044c043886b00821e8c01c404196022bdc30d8a6f1a12021c0128afb15be42ba01cd2e702fe43444bc8af70c5a0094945819d057215ac141838f15f5006e5f7801b0822104c57a84e109aa0a4464381cf00ba0764048878d00ee01bc15b80611ebd006e1488bef0036321c1a5803916024a640508041062601c2020d13517de0d2c14881d914ae0284547927f012e2e7c9158f1d1bf900e64bc80390022010201ccbef0522076402e913b003600e45f78013012100e601c800d012100e628281d90986187c608822f09e5006e148805d1aee3b3456081d9004e007c78f8bef016218e405b80b5196e4d8c0598db9207a028469f8d73136a07cc6e280390a0a020c691913b174a3a9482c8aad12f2010471284c301ce09f400d80bb15b208b45818f0d1c8234ac6c680431256266409f827923660c4c84480cf1ac23f9494a81d321a20fa461891b5224e067476a85f1194642c476385bf18e63ab47a48d3d1e662c340bd4039803e00e40008036807302c414881d917de40f401c40418796020c28280170b4e00f418b8c6705c621141d6891724c100de0a288fa80370a440ec8bef0242302402e897904b63c0452b8ac5158e29845368a6f0176336405b80b515e22b5c24f8041052201740ec84cf00363ef46098b01044e244c01b82228083130c18f91f30002169c0208afb190a017c0608725098a3a1c3018cbd11e615841908e05268608ac5fd405f8b4e33644bc8aad052201740ec8fbd1602254402f8085189a32f4178891305fe366a02fc21b0a022c0c85e91a9146900de3018560803725e4060813b18ee27445818a13141a283c8d4801b0285007e01b801f160241841c285a715fe38945f78407096611f200fc01f15fd0176112800a806f00dc04a8aff003e056c1488b0121fa41840c880b709bd00de5f790cd15fd007e2038bef03b2023c435801f10be400c66d8afb012a0a4402e8a4d096200dc02e84b1149a007c5f78407011e21ac66d809500320a4442f802f0a7e400c57d8bd903b202c40b0805f16061404213813d1c4a133403b90af17f603747b680e315fa2ac47fc8208806f16d40a58afd0a4a056c0ae86e515fa14945f78407005e336c04a815f15fa025429f81d917de109c69980e30322187c01b824282bf2c0c01a800d016a43f401b878c82bb209415c834b01ce02d42d380351ae9056e0098bf9006a2c0a0a5c5b50fca4c9441286dd215d038e5748b1e81bb076437286dd1f521ab202fcbef080e21ac66d809520062bec01a84cd215e371c94c8afc80bb007c5f78407011e21ac66d80950522400c57d81d9181a2efc5818035002a13348578dc715fa429c57d886b177e2c0c01a8095016a0d2c038401f811e21ac5f7801f103a2bea00fc08f10d6101c5f78cdb212a2fbc2039307029637f4047886b17de12cc20392b124fe000c5f7808f10d6101c67d897903b20ae43f28afd0a4a2ccc02e801f158a299c3f687e313ee290c8f2401f8e962fbc047886b0966101c958801f142d0176071861b0522040407392cd0b4e0be420682d5098e0cd402e805f01b9052e0478979112a0dca0a1c9790de900e601c80e681fb25e407e408f97de023c39091c8827b101c5f783170b4e189c5df8445240d023e5818bef219a021c047817f15f62a3c0c9840717de25e48e49307027a18e41a5927f212a440c6ac413d811e05fc57d8bef080e4724983801f16d625e45568a8f03262a2c769909514de48048818adf226a356467b91a3142e27dc0fd408f880e2fbc23e84b32391021e6b38af6803f12cc189840717de32e44b88afb13d627ec4fe89f90dca)) (q (ReplayFast.packedGroup 6 0x355400d42a18a960b9a14acea51a09094e7868ed50be2089a11bc54b15fd089e78f8b031e1a24ac19c41e99a9634bc7568f490a4e3c9c0bc8c491b8233cc0b141b79d5a1fc20d6d19f07d1069e61c81a717e64b420d5ce911d4a26420c6cafd1b1a4b8a0c2cd2b15f6140c587833483030a440fb413795f634ac2af9309180634fc587898f082d02f657d82a1026e3b6a052cafb046e17ba032cafb02fe0fda024c6d91086284c91081931b4d00ce012884300563e1c4ba80a512ea01940158aff160a01240c58a4b00662a3c37388430b662a5490f40a5814a0c0c0c040a580ca00940158aff160a01240c58a4b012a00cc54786e7014a0194012802b14963e1c373813f10860d3c5058a131471029626290cf11360df47bb4065804a00ac57f8b050092062c525809500662a3c0bf8ef708be3e1c0ed8af7035640a47b68e1905720d3c48c862f00ca00ac3738025027e2bfc58280490316210c0198af7151e05fc70c87dd1dee292c8148471064a1f5c49b8ea908be3e1c0ed82b9123206dc0da8095031e3d642049307162e17cc2e38d270d6101964c28689058a0bcc74382ca809300cc012802b1dee117c7c381db15fe2bdc0328599014a01640a28ddf15fa0ad499791010bc60122052caf7006601942cc81b7036a00940158ef708be3e1c0ed85ab0d1202943178bab20161972052c0650b5600940158f8703b63bdc22f803312ea06dc0da8af720be21d46f2809516da0c8c44790ce80cb25d403286b10056210c14a4049809200cc012802b1dee117c7c381db0dce04fc4218b0515ee0514634895501e2041426286c3069e02941aa82b9044e4932052c283054a0cac8138cab14150196012802b0dce04fc4218a130db2292c505404995ee21ac9704033804a00ac77b845f1f0e076c57f86e7027e210c5828af715f612740bf81830ad610c431782b9130a483c87a8c6f00921b64505803319550126012802b1dee117c5828f8703b6002c57d84310ad60ae457b81830c5e261487a88430dce483c57f828f02fe12747c58db305560014410804915fa019484b403390d64b82015c843004a2c1457b833f12ea255457f81d900662bdc015862c80672bec24e8b4320b605fc2b586390572021c788859321ea40846fa8195230a39940c286d9012a223c42d402b805602540d68aff15ee25545828e7f0f96223c0528191006616643a585cd03d10296015809515ee255473f888f12ea2c1418981ad15fe009419f8ab508ca2bf40528af70645029642d86b101f602942438cf5017a06fa019caf712aa25d4582833f1086009442d86b120ba03ec57e8487037d00ae52581ad15fe076457b8955004a31a44ba8b05067e210c0c5802b0c5a00d473f8f4f001a004c00a84cd0066485c2b190af19be061405286df232e04ac714402b92ea2bdc582833f15fe07640c5862d12aa4cdc73f81ad004a223c0c687cb19661e3c208828304d20a94015825310b506b60128a130d962bfc0ec8af712aa25d4582833f06de06b418f818b0c5a39fc7a78b5d24be00cc5a7431f960a0254189802506de1d1c0da8aff03b22bdc4aa8c69067e0c7c31c919b03061bec31e80c8863f3a3c6dc800b1aee0a8c6509219136a37140f98b05012a0c4c69f802514261b6436587470df20dbc5258aff004e2bdc4aa8ecd067e0a745f988550f963904802835d1a562a3c5878427156a263c6c88f0d1e3e3a9418f41ad8db2292c0128a131086269498b81ac867f152c57f4339988a25740b1433599ba34a2014c02907450cce4308b06865717a4012406d804a0c7403643278396199a039c00b1745006e5828923003601ca01ec011002e00f2192c1b503560de2038c07115ed054e009815315fd09360ec824c85270a4400c8d2282c7058c1498c3c8643256c49f431f960a006c3cb413182622c1218dcb0500361de2188d30504b1018603080248617399c57b41238032048a045c7e50115014600c805081cf039c57f4309a5160092180caff00360e5217fc48b1609083e1078afe813b027401242f982fe2c1207dc1ab01f505560aa8b0484c30a4413042f7a3b62bfa062c0c516050bd60e58e00832b065409f42e78396406a0b2c16515ed07260e48d7e85c328ac57f42df80364cea0dcc1b915fd0b7622f831083ef00640fb42db8036246a16cc40700362b0a16bc2911b850b5600c83c0859f00647b042c980324cfa163c019146d05a600c8fbc82cf0c5c7ec411b82ce05a48578aff149605ac0b38169028a152c08d8cdf23462caa162c16902d62d9c2d8816719be0bcc77642c381d632da0d8cd7703610abe4c18c1c8557181c14c8843130a1d7c62f429b9a5609e20b1c29b02c5006600c800a8547002c6bb8ca1183e02ca14ec92b00490a6e60d801b25e9010e0218b0680930124583406580ca2c1a114c01b0451032e00d80ca82e705cc58340fd81fa2c1a14ccab1160d040e00d810282ef006c0bb425d803609720bcc01b02f1069600d81a480ff006c03f42978036139a14ad261160d02a60548b0683c7078c58342938036312a146c601160d0a2e5f08b0685131c2c5834287909a2c1a096c12d160d0a162838b0684fb1e2c583427784ee2c1a13dc01b0a7509d63b08b0684cf006c8cc426390ba2c1a12dc853160d09669a88b06848f006c989423d9a322c1a11cc4e3160d) (q (ReplayFast.packedGroup 6 0x11a04bc05d1b72416c3058185196e0c5469f404795ee38246508979160a01746bb802b10862c04967808b00f202ac02380c91b720632023cb0500ba35dc6db818d24320e042a98097196e011c85b861f08a62bc2064d21920760e02055c96f1609022e6a78afc80f725e405285b500f62bf423287e501162bdc0a786a91496210c55c86e303264b2a045c07b15fa33440588afe80f72c1403d8cd1253201e203dcdb9160a01746bb818d15fe152c03d81d1253240f4485407b99424864193838080f32c140528465080e074401584bf044a2c0202fc6890115014e90c8de70701012e57f804b0a962c12025ccd900960c4c582404b95fe012c02f805312f22bfc025828f03b2029402e8b05032a4b9c2b5843102fe363c0df82b90242434455d8bd70af2085c0ce8af71ce20bda02fcdf5160225444bc8aff00960a3c0ec80a5160a0654973856b086205fc86882b902422f5c4a281fb10da2bdc0898f3c80a72bfc025828f03b20294006800f02fa00d43e091971856048458282b9032a4b9c6c790d10655012e57f804b00a6017c0c88b0480bf2bfc008800f03b23f042a58b0480a7012c00780a515fe003401a87c115ee2c142a5819100be267403c805280bf2bdc05281a9233622ba029cafb0b3e02945198aff03b21b0c5318807019618e4413404b95f62bfc052804b15ee2c140d480ab0236062c04a831300a6012c5828aff0236062c04a8313031e2a3c055805f0a962bdc0528afb1466076402e86df0d861c3442b80c9040a044c28281bf038a2aec2088af100f6087c127833d15fe063c2a581d904aa3d6430482bf0ba5032657f854b014a1324637883b0af648ac6238a0a80a7466c0298af1099a162c95d405395ee029457f8b05031602540c78a8f0a962bec2cf895b146607640e28b010226208c029806d1c4a133456886e91115014e052855d16022bfc582854b15ee06a48cd895b15f628cc1908f4f12ce014c2f1897712d61f5c06489370eaa2c4a08dc0ab00be2bfc0258b050a962bec57b859f014a28cc0ec811b0df61b0c42b88070e1a016441382830c720ae466c80cb0b260c4c9158ddd188e0a9a08dc04b15ee02940d4919b12b64002065cafb0b3e201c2bd82a500b20a0c15c8979033902ae02580a503522bec57b859f1466298c8cd88ae80bf012c05281a915ee256c4ce919b2001012e57f804b0a962c12025cb05014a017c580882312a22fcc2ae8e8f15fe0a44695855f15f628cc0ec80271b7201746bb8ecd0096021403b8de90d4a2bb457880350a322a6448a890f17ee0c4c0cb8ea519ee02ac56e82f50a4a32dc69f93090302067c13c91b323fa033c8d783051daa1864097834b0fda1f8c96e8449126e290c43685208157353c57e404b80be012c96c8b0080972bfc0ec8afb014a28cc148805f1602208c08d895100ba35dc695855f016636e40d0878d02c24c240c082b9136a37140258ac104962b74116822b0492416465b8d8d031a49fc0de90a11926032c4c68d25064a1ac2025cafd15721b8c02e878d05722bfc1488afb03b205840d0805f16022544052855d1466049c0528b0112a22bec28c804b015633dc5258742824f086c0608857024e083410280ab10b6405c54c88810ec904be1138493245648d488d40cb838e3c340ec80a51d9a14640cb84071d4a032a08dc0a500ba087c5fd811a824f2bf455c86e3014a2bec5198857068a093c0f6405f95fe0a4457d81d900ba0a4c89d8341067e2bf458281bf024e017c57f8341160a06fc0ec8407088e07140c7847c80bf017c3c68301025e0fec0a4814d0a55017e55c81690182017414881d92276029431c80b1264625e430385a90f76017c1a2434195fe152c582433f80ba2bfc14881d922762c140df822b1e02039c0c7841103890ce64bc8d3085ff0c4c02e853f014a14041fd86d505fe1874071841b10110cd620382268657217c49089ee863b0fa42418d04852f3dd40088296836f31cc0db42a195fe05fc7e04217863a030a0fdcaff08be416c0d780c315e906066dc805d1aee34fc2de89b51b8a07cc3ef818d26ed058e9848d730abe32dc2188d2a8273029457f81ff20b5046e28c8e071fdd045e6aa8117042e058a052c05d02362bec5818b0507f6009409c80a482370094582811b05422bfa08dcaff12ea210c0c08b0116062c142a58c471a222c5c4888cf709260fec19a8975108606045808b03160a152c6238d11162e244467b81d907f6292c249832b004a0c4c91a8e810572039c0fd8a170236000468343359496210c4ba91c9259e07ec857923522c90a861508d4f15f90606012808316062c141fd8aff0602152c0ec8181016e0712195c02505222bfa011cd77233e008c5e7420393ee27d448041859a56140c57d8b0f030a2fd482b8c03228506166bb8184823b362c6bb811d04050c9610686cb068905de2278b031e1a24ac08b8c1702ed0a6e14d8afa863f26145818a4b1086064c85583732235080e65b90a104060f82155c49322fd04a657f81cb08be380458240939b32352c83b8ea5012604a4682806f1daa0aaa182cbf323490c0e0769354834f3a940d342f3860a0c0c33c4115a2fe15c45938115240a0dac28542cb97e64d52047ce8f011d0b1604183cb01c1060e5828aff2532072c77b903d0a9600d40ff8183069613340518afa8557) (ReplayFast.packedGroup 6 0x6c46db817f04d6152c668827280a701746bb8013196e4d8c0598b71009639046b989b5185e00d40148bf3008e185c181803d00f62bfa01ec2d1014500d60148bf300ba35dc0098cb726c602cc5b88047160a012c72086390c5a18d457f8db915ee07642a5884f0696177c0d08afb033e185c01a85051d1e0c0c01e8ecd009639040238b0500262bfc2a586390c5a2bdc0ec85df00ba32dc0d0819f006a141403c8ed50a0200a45f98d7726c602cc5b88db9109e185c74783030c32089c148812101d614645478afb06963954983831e807b01ec05140358052004c4bc8aff03b22c142a5862d15ee0a440908ecd0096390402386390bbe017465b81a1033e407c01a80791daa2fcc6bb936301662dc46dc884f0c2e3a3c181861901d6065c55d8d41151e2bec1a5803d0a4a089c93f835a807b00a4009897915fe0764582854b0c5a2bdc14881211d9a012c72080470c72177c02e8cb70342067c80f803500f23b545f98d7726c602cc5b88db9109e185c74783030c3203ac0cb8abb1a822a3c69f8afb19462bf408e86070afe4b044c18cf700de0f5403f82031e3d00d60258e41008e2c140098aff0a9618e43168af703b2177c02e8cb70342067c6d68d7726c602cc5b88db9109e185c1488121032234fc651802917e63a940528ecd05260c04035833f20b2101c786811d12563c7c94a831a80532c1402e8b010a0a00d431c862d00fa2bfc57b81dd0a960a4404183cb060206fc26c8028806b2c0401a803d012e020c2828b0515fe152c14882cf01ce014c15c80130c0e3f743718ab9045a1ea496087c280a72bf419f800d016e024201acb0501ba032401a840100c62c04045805300ba35dc0098cb726c602cc5b8804b1c82328457b8e090aa626d46178097053a3a440238b05014a3b3457f8db90ad64b9c6e282b921a208a48e1891e81bb21ac18991c881932c1401a83fb1e1a022c02e8ac11aee004c65b936301662dc40258e4119422bdc7048553136a30bc74880471d9a2bec6958c030a6a175c2fd861701da06ac79d80eb1daa01a494a8cd101b900d602e8d77002632dc9b180b316e2012c7208ca115ee38242a989b5185e022c5608b0100a6018c04b850501ae0e0c1c28e791a5614d42fd861715f6300c78f829d1d22011c0528ecd15fe36e401a8bf7020632cc7868d3f132e0692031c2371609014e04b8b0512de091a01ccb0515fe062c2a581d912f200ac2da8f0100c61e3a009c013160a00e45ef8afe8073004c582803903162bfa01cc013160a00e45c78411082609a201cc05300562c042828843149625d400980c915fa0b040e88af7014a00e411b8b0480732a0c23e89a5262e035c0d9922107061cdc3958311061a34441f2897324be00e468b40eb87f60cd2029c01300a6485c57f4053809639040238bf700ba35dc1518c2501924d746178afd15823634650805319ba17ec0478ecd002603ac7868f3b1bce2c1425d831303a22bdc75280a5044e3b5403c802b1d2203b468280f312de2c12079c187148249644d284111636247a075cb0507f63082064c013160a029423284bf1505023e30b8dad034d01e65808e8f01da0c12036c08f160101a6752831c80272bfc0458b050a96012c00980950626032458081031e1a01b478f8e91004e01746bb8d3f1b7e39042de8ca1243226d46178bf7053a011c7668eab1a5601a45878617034a01e406ecdb91ac101b60648b01002602540368b050a960c4c20384b305b60e1493240c9802600aa03dc04b17ee2fcc0648ecd008e39046a58d2f01da1f1476a861900de01ea064cecd008e012c7208d4b1a5e03b43e28ed51e3e3a940f4406d960a152c57b8011002e104416f8b0100da186a009cb05014a14fc57f929903b2152c0588afd0f1a0ac415e80f701ea004c00a803508ca2c1418b84b304120bf41b3401395fe0174582854b207e02c43c680f3019236e46bb8d3f0b7a2d0c57d81d902c626d46e280eb05224a6457e89791c4a01dc06f8d67002622546cb40c9960a2c0401e825480d70a442a583fb00d502b61188226812f076c0e88b2c80f72c142a580a50e423c3400dcd551256006a009c9751d4a02b40ef84cd002a004c0068afb009639040ba8617008e2c140528ecd0a960a440b080c9080e099c5808e8f012e2fcc4aa80ed06064b847ad80fb1a0a42bc16e8ed50c320374934933310c601ec12e40c9960a152c052846515ba2bf204bcb01014a255407d8afb0c861904322815315da2a3c4888f9c81273b347528b0117e6011c0258e411d1e03b46828ed50c322fdc052805d03d23c7c84a892b1e1a024a034c2a319420e0402e8d77136a36e46e24047960a01a4023407b84f62bf2035c05d010640b40e2406980ba35dc31c862d15fe36e457b81d90a96018c82d806a808f2c1402e807b008e2bfc2a580c900d2043403d804715fe03241488b050a96076457d8161069625e46e98bdf02262bf46c585b526021fcc7aa8b211946025a034ccb719a201a2089c04725322c12086c07b008e2bfc0648afb160a152c1a582911602020c1e5811317be043457e8925052d04362da8b050a9607640b08979014a181c23293010fe604342038b211d5e4b02089c05d160a152c0648cb719a201a669585371aee2bf46c68ac105ce337403440c9960a152c82d40ab960a152c82d404780f6)))) (q (q (ReplayFast.packedGroup 6 0x3d64355871e808b004c57e8025027e1b9c1848159088210fc5d78151233a182458284bb004a2bdc63784c9000a0114011873511b9012e0128af723861cbc095404780262bf4012813f036a07c41928fbf0e6243440ac843f048500f60098033001635dc1518c251a9e4d7400d8afd158217ec3068e410c2e3a440158029003e3c3401c8ca1026e03b40d5809517ee34fc01e8047065a1f142f88d2b1b1a2bdc7048027196e4b5494a8db9060e0aa43f38ecd0a35011e012804714261b640114047805600a47528d4f15fa0ad4019801f1e1a00e40e580471a9e2bf40128af7224e247c124833101de1892023cd4f15fa002c56080331d22007c7868d77054630949ae801b0bf6183430b802b005200e465081371b1a13c407680131b72428476682ae807b004c00582a31a9e4d7400d8afd158217ec720802b005200cc00f8f0d007235dc65081371b5a36342788c250c1a185c748829d1e3e36e48508ecd059900e60098afd001635dc1518c2526ba006c56085fb0c1a3634012813f160a0a3c97382c71d5637d417a90d10736449c8c887df00263c7c7668e91004e0a7401c8d3f04d6002c01281e11b72033a01cc1ab0c423b547528d04806b004c00582a31a9e4d7400d8afd158217ec6c68d7715f63aac6968ae723222c1414782f51a7e328457b8e09004e32dc96a8c93012a2fdc612860d0fbe00ac766801f1e1a00cc74880251bea04c46dc84c0803f00a45828af70926145400f8cd912f2253401c8013003e00ac66c897915ee435c439887112b62c144a680250dce04fc84a8579092600d40098025027e2c1457b84a90d961d1c8689067193a15ba01ac935054a004c00f802919b200d44bc8af721ae21b4191895b0c5a2c144a680250dce04fc84a85791a9e2bf40e587b70612021419c81f7214d00e657d8e3902fe0b54662403592f2004c012813f003e336484a8b051496434401586e70af22bdc4a6815515f6435c4ad886d0f6e0c8c18485fd0331007e01a90950056007a01ac0131a9e2bf40158025027e1b9c57b80951086292c01a822114121cac38e89bd1376270c2b7828f025229ea01acb05012a062c25a837480570374582401f802600a45828025027e1b9c015909f003e004c0148b050056427c1b8804320f5007e421898514962de400f402b80262bdc316897900864942014c0331601006e57b800b1aee328400d8d2b0a0633746c6862d00be1b8c0128c9918de008a00dc02908be006c65b8b050f4610c40ed8b2c8053004c012800b1aee04fc3738ca115ee18b45388ed3005600a40098025027e1b9c53881db189e146477b8b0115ee18b44bc8ee104024a6c582849d00162bfc01a801315ee0a34012403595fa2d2c16381230b6a210c525849100922cd42e78e50805734b42818cdd1b1a019c0a190ae8053004c012800b1aee328457b8afb1a56140c66e828d1b19008e0098025027e1b9c52f401b8026002c6bb8025160a328457b8e090a6a154c6958d2d19ba2bfc6018d8d1b160a3c4c78b1d1a7e0bd422f828c802700d40148bf300ba35dc0098cb726c602cc0238b05009639040528ecd00462fa40158cd102ea2bf46c6935d158200e46b98cdd0bf636b40478aff1b72152c01e81bd21424a545e782951daa1864075801b160a3b3402e804b1c8200a40238db9006a004c0118cd115fa2b0401c8cb71aee363401e81bd21424a549b180b326ba35cc66e85fb1b5a2f3c5f982951daa2fa40158175011e18640758aff0a96395428082c904460bfa00dc22704663c34036801a807b2c1457f854b006a004c0118cd115fa074472a8313005200ac0d7900508220a8201cc0390051008e0148039008e012c7208d4b006a00a45f98ea500ba35dc0098cb726c602cc5b88979160a3b346b989b5185e008c57d8d2d093a014c01e8afe80a72bdc650829d010e02544aa8e090672258c4358bf70a9a36b4047919f262a0c1478f8ed50c3205e407582271d1e48f417791d2807b012c0118afb00ba2c1405e8d3f002632dc69691b31aee4d8c0598b711c8235cc4da8c2f00522fcc7528047004e152c4c785d10c2e36b40e4803d160a012c1e592d3015500f6747807b0271008e02e8d77002632dc9b180b316e2012c7208d73136a30bc69f802917e63a940238b05014a00f415c87e515fa363457f8db903a233742a58dc50ad6185c6d68d2b037a07248d98023069607fc05b833f0125008e0148bf31d4a01746bb8013196e4d8c0598b71009639046b989b5185e00f46dc8dc50c2e011c6d681c91d9a352c3f28afd1b1a34fc0e882b9160a2bfc2a5856b1a5646cc0118ac1037a428414a8ed50c3233746018af71942021c04a83071c1221ac5fb8093036e15a40818176807b01746bb8013196e4d8c0598b71009639046b989b5185e011c6a5803500522fcc7528979160a3b3403186171b5a014c0e48e8f0a0a00f45fb8313035a3b5430c80eb00d601bc01a801319a101be025806300a63a3c1e5805d010600a45f98ea51aee004c65b936301662dc47208d73136a30bc30b80471b5a07247668d4b007a2fdc0d68ed50c3214145828afd15fe0b3c16c80ac80d72bdc19c91c312de025c06b931707060e147dd820d15fe040c712812f087a031201ec013006a00f2031cc0300ba35dc0098cb726c602cc6b989b51a7e00d45828dc5033e) (q (ReplayFast.packedGroup 6 0x860648196803f008400e8b0305d610ea00dc13b07fe38ea009c00308be2b72005c21723b1001e58080812681000e57f8979004600d442185b51496124400d8035012a353c57e800b02b2292c5828013108616d424882b315ee25e43168e03129e009422f81ad00fe00a47708085032602a494d85430a92072c015800316f2231c58992dd000e470c09b89c91b7a10dc22582e915f20c3a00dc1b102724772005c0351caa2bdc009845f253639040058d4f15fa2b0400d80251b72415c6a582a326ba17ec83b80951aee309430686170c5a3b3400f8f0d00663a440249347026100d66a78afd15ee004c22f8b05253600940d68519005225e43168ee11e36048c57d80350df6010201ac025010a004c22f8b05032602a457b89790c5a380c4a781ad00fe00a428c929b1dc2353c57e812315f6216478d80350fae2c4c6548a2d1486223c2904035804a0214009845f160a064c0548af712f218b4701894f035a01fc014851925363b846a78afd02462bec42c8f1b1c32386c01f864b006a0094042801308be2c140c980a915ee25e43168e03129e06b403f80290a324a6c7708d4f15fa048c57d885916be072c01581b1056a210c09b803908d60d4c5ba40398072004c22f897915ee3c6c01286c3008100e62b789b720462ebc75440359a62391c44781e525b9008e0128a130db2008a009c0250026284c36c80228027012c00980331a9e2bf40158029003e3c3401a8039007a011c0e58045004a28cc57b859f010a25e44ad8c8501961b0c06d84f500a6009401580290066007c7868d4f006a00e40098afd0396011c0428af7009628cc06586c3190a13d44bc81b10f75014e5908e3f00b1012e00980331a9e00ac014801f1e1a00d401c8047004a28cc57b8085151e01cc025857b0fba1c140098af7005600a4019801f1e1a353c01a8039007a2bf402981cb008a167c0128a33151e25a44ad80a904e2011c042856f0d86021c0128a3315ee167c5068a430a42233c436887910fa2c84264862b02b622d4330408781b6016440f88cd010e1b4a039c01315ee00ac0148033003e3c346a78035007200f457e81cb008a167c0128a33151e25a44ad897909921edc2fe80d680b32bdc59084c90bb64022029c047006a00940098a3315ee167c6a7802b005200cc00f8f0d00722bf40e5808500a62a3c4b489790152012c3ee891905720ad42c991a9033a207c2bd88cd010e1c143698a4324b9014e6a78afd039600d401580290066007c78680390026009457b859f1466202c40386cb0d8644dc02381b104fe0ad44bc8c8509ea1eec0ce404b95ee256c05480251466167c0428e1b1dd60e943a6813d103d011e3168af6808b00945198af7064621b443c815b008a18bc3148cdf065d011657b832310da21e40ad862b11a6234443e874b0d120094519859f010a06c465892490cc20114547927f0ade4b7454f808700f101161528af700b2047a01ec0131a9e00d457e81cb160a2bdc92c8893007a1a24775403d802600ac5828cd91a9e00a4019801f1e1a00d401c8af7004a28cc57e925903960acc65980471126014c02289851a61004e6a7802b005200cc00f8f0d00722bf40e58b0515ee00f40c582b3112601cc0098b051a9e2bf40e58af7007a224c159818b005600a4019801f1e1a00e4012813f0dce12ec02580530256293c421872b0e6227fa025cd4f15fa072c01a802b005200cc00f8f0d007200f41598af7160a4964659802503162e5c0238893009601144c28d3080e726140d98a4b004a02145828af70256012c3958073011506ce0248cdb175e18240b140498362009452580491086021457b830913fe1cd441441b180261b9a0d7c013040d01060098041160d010e0098042806f004c01b8b068143004c05041ad8026313a098c0130261002600980088223004c08840bf802602fc58341ab80260b4a0b9c01302e503f600980fc8353004c14c41a780261e720d2c0130bc9068e0098bb9160d02260098089160d02a600980a88343004c0f1419f8026377a0ccc0130dfe2c1a0cbc0130421065600983328327004c551418780262c220c2c013145d0606009828882fb004c14340678026019a04fc013013d04b6009812c82f7004c1424179802609f20bbc01304ed05c60099373160d05b6009827482d3004c13141638026096a0afc01304b10576009823c82b7004c11c4151802608d20a7c013189d0536009822e8293004c0f341458026266458341438026051209ec013043904e60099241160d04de0098214826b004c105412f80264132093c0131ded047600989488237004c0fe41138026074a086c013039d041600981cc8207004c7ed40fb8026070207bc0131f6103d60098bc681e7004c61340f180263592077c01315b503ae0098b2e81cb004c0dd40dd8026068a06bc0130331033e009817a8193004c0b840c5802646fa056c01302d902ae009815e814b004c0ae40978026056a049c0130285022e00987d4810f004c1284085802604fa03fc013027901f6009813480f7004c7c54079802629d2037c01314e101b6009810480d7004c0784063802629da02ec01301c9014e0098b05005600a44bc8d4f15fa072c01a8033003e3c3401c82b324b232cc012818b172e011c09f86e700a6004c37385fd094d014e18484c91692056421f84090516) (ReplayFast.packedGroup 6 0x124014803d00522bfc002804910be001c4a88afd012e024c00f88231466222c2cb8056803f000c0028afd006a2bfc02480b10522076c0a3804b07e600a4003801f0d2e011c57f804915fa426c13680dc808f011c06f403d80f203ac28c845f0066014c84d803d00b22bf40d483f3092601e457f804900020b9408980c10d7a02e202ccd1b0986133403b821b01821af413684c480a7000c57e81a9000e03ac22f807900f6146457f8049092600d400780b10522014c001849301620a441f9804700c2037a029c6e314960ec452983910572051c7dc83fd05ca2d44089846103ea37da01ec00315fa06a4075845f00f202ac056807b15fe0124249812d0dc6292c1d88a5307220ae43f08fb907fa0b945a8803d1436466c569402995fe001402480070052029450c4029800a02142008aff15fa00a4029909b15fa4c440624053808e0682025c1770b6634d2024c00305220192023c003092602c4148801f0d2e097c1858b51078e0f4c69081f9246d00a60018007006a0014042840109262bfc42f895101622bf40d48029213606bc0cc86e31496028404f80c5008e09044a285d9099a2a3c0c7806b12da3894357934b0f420b945a88b9516c6039444e9122808f100442f8aff035e02840628241099a117c0198f808053000c200849315fe02c41488afd1fee037c34b8107003e0bac5a886e3149644f44614005960602140018aff16060544003882300f6217c4a880b105222bf40d4807901e623fc57d8a33252e222c06f8d4d0d2e0f2c0028028807f000c0a98c01084d00f657e81a90142017403c80c1022500d601a8006803b352c0d2400b88be05fc005400f8006003c34b800315fe064461680e900062bfc0588291003a09fc91b802b08be150c581845709260bac00b403980062bfc1488afd08be432c69a402d80f62bf4097816f02e5003e57e81a9094e0c640018aff032202c40168afd0c0a001c0068291034200e401e845f1886076c57f8191001e132c0068afd03523e040d58b02807b000c2658aff05222bf4097801f098e3d2c033808c80732bf40d48f9307e6068c58140358006084c50c403380060a440ea818f14ad00be06e8184802f2bfc57e81a9048a05245a840078006005c57f8b0101062c14058829115fa0f2c019803500760ca419d833715f6001c01e803901be0424023845f042601140d08df3151e00fc0eb8f9f247a00bc08584b1075e14341d0404782d2065c57e403f80062c1457f80b105222bf40a380be807b000c57f80b11602020c148869701be001c01a803b15f6005c01ccafd115e05a407d919a800f000c57f8035002e0cdc58083cb010602c41488afd03522c0c28a800700062c041e58b030a2a020c57e81a905da2c5a003cb0b000e2c5a01ac00316020f2c57f8083160a02c41488afd0f9a2c2c01c800315fe0a4458083cb01062cf400b8b0515fa00d401e8001062e030c4578afb01f6466a01ec003002e2c1458083cb15fe020c1488b3d016200cc01a845f15fa346c62184311c4a2bec26680fb213605a42624039803e068201ac95b105900ce0018b0107962bfc0418b0501620a449648c2d1c2a00c4070885f01d209fc22f8bb08057000c57f82910fde09fc22f8244803b000c0588549057a09fa00bc00315fe005c58083cb0522020c0588b0b003a00ac58082e915fa068401c82fb0066451450a80348073000c58082e90796020c57e81a900660e8428c8143030e4c4442181711496025c5098a00806b050c988817080672c0457e81a9076e2c5a015cb0515fa007c0d0401780062c041e58afd002e00ac0018aff16020f2c130803b052202c40b28afb15fa03ec0d480330002466c84d80dd0fca017c07e403395f62bf407d8b0515fe3894266909b098a05f2015cb030a2a0bbc0038180802f000c72081751b72362c57f80191aee00ac66e80330b7a360c6e286171d223d047079057060603b458083cb04c200ec018829101620594766804705620af401e800315f63d0458083cb1c822bfc0418e9115fa0054000801705c600d401c8003160a0c5c58082e3002a0f2c00c8083052214541e7909f1e06124c70583b91e8e03fc588826f021e121201ccf0d1e7600e41d483a11d4a033428c85130a1a34141bf8ed5022e094c7a48ead1a5e426c6a581731caa117c46d403d9a36310c01f803d1605011e0018b0107962bfc1488afd03521fbc1ab827f03b60b8c07b8519000e0602022c003160a2c0414880d4807f000c58083cb00320a4428a82ef1e8e382a01ec00315fe0a440588b0107960594130803b15fa06a40c2809315f603ec511403996022bf41de8180806b000c582831716020b8c00a83cb01062c0c1e7909f1e06124c70583b919d62d42019c00316020f2c57f8b0501622bf40d48d3f03160aec0579287042606e41ab81db048a0524171831701ee2c0c28c84931c163a4c1de81808057000c58083cb160a2bfc0588afd035200ac69f818b057602bc943821303720d5c0ed824502920b8c18b80f7160614642498e0b1d260ef40c0402b80062c040588291004e4bdc015800316020ba41e58083160a0a4401392f713da157c695817f0076127406980e125da0c5c16183568057157c34b8d2b00760b1200dc01b160500a65818a33160201ec4a8836303de043426440259cde000a011c5110aa9))) (q (ReplayFast.packedGroup 6 0xa448b0828118a225540068003000a001c57f81cb12f208fa006c00f12f20032007cafb02fe00ec038809901b218e4769400d8006001457f81cb0522002c580800d246e0adc15682b92532001c49e863703120a0462891610032028c8928313026a0f5c1788b0309260452005c00b000e4722006c0070c7224f2005c00700160a0443e907a80172fdc57f8b050626003400180051c8205d46dc800b15fe00646bb8b05253232dc9b180b326ba37140e5800712f208fc6b9818d011e36b469f8f0d16063a946c68ac1004e3b347698f1b1e7618e46518ae11a564cac94a919f00d23b5408b81b70b7e333c33281b1094d002e003800b0c723b4a005c003000a2bfc00c81cb0522002c5818b05246e08b494c81a9208a061403e80cf1ba203742d793228017000c0028aff0032020c0e5829117f608b4582800500062bfc1488007039648dc31c8ed2800f2c14002800310ce002c5808aff03960a44003813309ca04046e8820f057249348928a8f1fc6053408e4007800a000c42f8e4102ea219c5ec8aff003235dc94c8cb726c602cc0058b01000e29346dc800f099e02f4088818f1ba22c0c7878ecd02ae16ec164908107fe262478f8953129635cc0a580750dca16d405489b5031a2bac82c83971b8a1f7c6d68e5521ba0072007c867000e003c2598036801f0014001886b000e002c580885f001e219c4348aff03960a4400d8003000a217c4358aff0032072c14880b7016a2bd40c18b031802410c0b382e516a2031c86c401ba46e0ae400d80030306001200dcb03009244940b6400f800a000c57f801903960a4410790fb097612e42578af50a86060c581816701c6031c5fd400b800e2c14007800b05722f64433800515fe072c01b823b0c12058a005c003000a2bfc1488867001618e43168dd1041e2b848928afa80170014001929915fe16d400584cf0052006a005c007004a12d4001885f0796219c4348aff00164b4c010400b90ce21a40058020804b219c01b400f800a000c57f886b0352217c4348867001e05cc06e83cb1606146403782c920861004749400d8006020c012800c8053301c004402195f644940b6401f86b218c2005c00500060f2c57f808325320a440054007800e219c01b400b80762b8402a862d2171001e01480050006008458083cb15fe0a4400c81cb2642020c003801f16062c144348867001e00245ec886b041e43ec05b80b515ea15247cf82e31c5e057c246814f0a3200ac0054029800a000c58280a91496217c0108b010796007c581808515fe21a4433800f00122f640e58291005a00140018b050b6a217c0108b0107962bfc00f8b0310d2219c007800917b221ac15c82b7005200140018a4b160a4a642da801f16062f648928825215e27ec179818480532bec17c803b193e492c08c92d3005100b6080923712864b4c57d815f02da053c0c9842d0df61b7c03f90f080570ecc14f4029800a000c01d8aff052200640e58b012642001c57082c50c5a418a010c01f024e2c0a00fcb0510ce21ac57f90431c5e0fcc01b4017960a124c838400f835200ba006c003000a072c1488019055642ca005c0030a32041403d83a0800b001457e81a902f6029a003cb050a860112002c003000e14645828aff01620a4457e81a90016001c28c8b0515fe2bf40d4802916060124006800315fe2c140148b030092001427580b115fa06a40c58b5f07620992006c00f0006001c28c8aff01620a4457e800d002a13340eb8357188606e415c803501e9003e00781db241a2c1457f8afd0352076c0ea88d71f01003e00181b90006001c28c8b0515fe02c41488afd0352310c0a380f500c6024c01a400b96021454581801f010a040c03c81db11fe310c0a38afb151e02fa003cb05000a2bfc005800700522c0c00b8021001e3892010caff160a005c00c8005001600a4581800715fa02740ea8f8108be0084126401780062bfc002800b160a00a45818141000e02c41488afd03522e241fe8c0105ae389461680af0b6e34d401c8149028d001e00180190522075c003400f892607aa005c0031602001457f82910032020c04d81db1659001e03b809a800b2c14001800715fe02c41488afd0352003c002800b092600ac0c582bb04264a1c0dc8357049a05240ed831705ca03dc00b8b27022603e40fa86972262027c016402380060f4c01140359a6a16cc062402d80062bfc1488c7d02660c2a015c00b15fe012457e937680172c0c005800715fa13ec0cf402995fa06a407881db0006007c57e8aff01620a440a381a901de067c525845f254e46aa005cb03001e001c0018aff003e002c57d8afd016206a401481db01e100a60018aff0522051c0148a8f0dfa310c016402995fa218c026401f80062bfc058818b057600aa002c007000a007c43c887f11722bf4581807b035202141b1826480172bfc57e800b028a03ca00fc007003e117c50c401f80062bfc0588033003e0fcc0148a8f007900a6001801f15fe01242498005110221fc007800701622bf40d48029117200d415c8d7b1f720b941328969172900d657f8049000a00d40038afd035222e46b58264807b054c7c0402980062bfc0588005006a003c003829115fa06a418b8d1b028e22e46b58264803f068457e400580062bfc00c8035001e001c058829115fa06a44a8885f000a) (q (ReplayFast.packedGroup 5 0x2fec1168d610926008c15b825700d60ab403685b5001a292c0248161038623147b1874f0536310c0c88033001616f44f689b51b8a07cc72086171b5a038c22c84d1164e4a5478f80511d9a3c3c0d2400f800600040068009000e117c57f80b7016a49ea000c005000600340058e8f16022bfc00482c90522001c0948019002616d44bf8db91aee34fc2de8cb713da26d46e281f3160a117c0e58027002a00440aa8afb1a560a6c8d987df000208647668e4109260b9400b802301da292c593912d06b20b2c0878bfb1caa09240718d4b20b22d042588d2f11523c7c0d3814b0aad00060028003000e2bfc22f800d0012055457d8b0507fa00041488129002616d44bf81cb246e058415c8a4b195a03444908493223648f441c800f0b6a217c1a1400f85ca007a006c003000a21ac0048007160a2bfc00982910252117c0e58049062e0c4c07382b9001a2bd4267804e801b000c0028aff0522001c22f81cb160a0c5c07382b90026002418980490252024426680a28017002c2da8a4b10d62c141899208801700140018aff0522006404181cb001235a457d92ef0592001c09485b512fe2c1422f82ef09260f2c525800b000a000c1e58b050012124c1778aff03960a4400c808317f60f3c42f8b1f25da0adc91b80b5002e12c4021400b8016003445d861d115100361a48031001a425401f8a8f173e0652006c00500062bfc14880190106072c0048d6915f6001c09480130b6a25fc582845f10de43dc91b816105724934027400b800a000c1e58b0509260bbc57f81cb052200640418bfb25de0b241188f35068d0026004886b000e117c57f800d1bea002c57d400d800a001c004893b1606004c2da897f00d601b40ae8a4b010a06c442190af02364a7443b400b800600140048aff0522001c0948b030082292c042813903621b7c37d8a171b4e284467b4009800a000c5818aff0522001c09480130b6a25fc582845f0396002c0068afb001248dc15c800f0122133400d819b02d6033c41e883300b63a0200dc00d15f6002c00d400f8016003457d800100350026001800b001a2bec57f8b051606003c0048af50002006e001800515fe001c4bf82910252292c5cf815f0272050c83d816d07de1602007c00500062bfc14880070252004c006808915f50036002800315fe001c582845f0396177c8e680050006001c5818aff08be072c582817f02a6177c0048af50d5e030a005c0050006001c57f845f0522072c5478a5721ee00140018aff0522001c22f81cb00262c1454780bb02422c0c52b85b519a240340048af50002337c57d8125042e3a0a003cb050006002c580800715fe) (ReplayFast.packedGroup 2 0x500062bfc148800708be072c582800101ce0ae40058b01001204a42da8049001e058404884cd001a32140bc400d800a000c57f80191aee36e40038013196e0a440948d3f08be2c1400782e11a5646cc01381cb0002039c004809100ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008848000040080008000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008848000040080008000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008848000040080008000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 159, 175, 186, 207, 210, 215, 219, 231, 234] 0x48008848000040080008000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12d8aa)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x115195) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcdd94242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1422741081d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c678c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfe5f525e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec4e89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde19c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a844)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfb5ef25c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x111e1c436)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x107607262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1308b0)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe45c124e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x10d613266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023e460881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12c828)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13b846)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f44087d)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x105e04262)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11de34270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1322240c809)) (.fork (leaf 0x340380600a113826048020) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa25449815) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1338b6)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf0dda256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xb7d68236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4581300)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xfc5f13e0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x110197) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x113e2043e)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123816)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10960b414)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12589a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10e615266)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12964b276)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf7de825a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429843) (leaf 0xced96242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1318b2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x1b235c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x138840)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x1171a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2744a88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12b8a6)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb6d66234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x124e42274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfbdf025c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de33c5788f)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd259d338)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd260)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1288a0)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023c4748b1)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10de14266)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4d88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf3de0258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x128649276)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12e82c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e88d)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da394718c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x19222424809)) (.fork (leaf 0x1121a1) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1005f93f0)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec568ab)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11762726c)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf1ddc256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8d6a236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f80e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee35c5b897)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10f1fb)) (.fork (leaf 0x1422744681d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeddd4254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xb4d62234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x121892)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x10f195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x134838)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12a64d276)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10e1dd)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf75e725a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x110619268)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xce595242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x131832)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee19c2b847)) (.fork (leaf 0x1101a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13a8c4)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfb5ef3dc)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be33c4f88f)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1328b4)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2744d895) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x139842)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d40e815)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x101dfc260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd95ab248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4d897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12c8a8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6a054)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc4087f)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11161b268)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x122894)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x105e04406)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11e635270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x15222414809)) (.fork (leaf 0x1101a1) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf83ee)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x116e2626c)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10d1ef)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10c611266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf15db256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb8569236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x125e44274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846e8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4d82302)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f897)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3946686d)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x123896)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x109e0c264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xed5d3254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12263d272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4780f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe65c5388)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ba354668c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e195) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf55e3258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x129e4c276)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf85e925a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdcdb2362)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e440879)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcf597242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xff5f725e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x15229c52889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b806)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc3d802fe)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfbdf03de)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc59873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3544e895)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13625449883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x10960b264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2844e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb355f2bc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd3f8)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe5dc4250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13783e)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12581a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x10616d) (leaf 0x10de14426)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20238460881)) (.fork (leaf 0x17e2844f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf45e1258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7506a)) (.fork (leaf 0x1822844f89d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfadee25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3345688d)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x111e1c268)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x106e06262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11f637270)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x130830)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11762744c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023f478881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf25dd256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xb956b236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e46274)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f88e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c4e89b)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbe15c27847)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10a60d264)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xee5d53a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x12363f272)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcd593242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63d479873)) (.fork (leaf 0x111195) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12d82a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13c848)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a786cf0d15a53d767868ad09eb73c345674f599e1a2b327abcf0d15953d567928ac29ea73c4c5394f519e2629c27a7cf1314dd3d367898a6c9e973c7c5284f199e3229027a4cf19147d3c6e78d8a329e1f3c6c5184e37944638dc7878a149e8f38dc5084f4591fe157a7a1c8ff092d3d0647d84789e7f23ec23b4f3d91f206fa79dc8f903793ce647e80489e6f079c1b24f3585a60b12799c9030b8a26542e14f31849a3b82797c90906fe3cb60e982149e5717242a585aa9e53146c28e891c9e172f4c7778bd49e0b04544814f079492292c78ac47300fe242a788c495010e2412786cac71dda2b22784cae315ca3c5e78b855d01e2241278bc0ef12053c765788ef515e53c9e55a8ab3151a25045474f259e4a2a8c5584f259e4a3c9c7898a751e42299c78e8a571e32291c78b8f091e1a3c4478a8f071e0a360c6c089d69e0b3c144f24f079e0e27ca78acf1513f93c467888a0a9e1b3c3450d4f099e1228aa78bcf1714713c9e7898f211e3e3c6478d8a89151629e45398a6314ca296c5298a4114663c9c7878f0b142628545078a031c722802793ca2309f6287a792cf131e423c7c54f8aa1151a2a3c7918a8514e629945288a49126e292a791ca8f151a29dc49f8a789c6f38dc4ff8ee9140138de7858a029e2729a47798a6a9e433c7c78e8a549e3f3c7c7908f131e1e3c2c5128a27143e284c50a8a0f140638dc5004f219e3628d278fcf1914853c7678e8f1b1e2e28da78ecf1914893c6e5168ef1145d3c6651d8eeb14793c5e7848f1314513c267868f0914313c367888f0d14113c4678a8f1113f53c5678a8f171b0235fc4ea4f179e0a278a78acf0713e13c4e7848f0f142d3c267868f09140d3c367888f0d13f13c467888f131afe35f44e94f139e0a2782788cf0713dd3c3e7848f0b14093c267868f0913ed3c367868f0f1afa35ec4e84f0f9e0a277a786cf0713d93c2e78489f51e163c346bc8d7713993c3678289da9e173c1c4f44f099e123c2c6bd8d79139d3c2e78289dc9e1327ac783c8fd13cd3c1647c89d89e0700244c5800a9e0300244c4800a9dff00244c3800a9dfb00244c2800a9df700244bc800a9df300244ac800a9def001449680069deb001449580069de7001449480069de3001449380069ddf000449280029ddb000449180029dd7000449080029dd3000448f80029dcf23fc47d89189dcb23f447c89169dc723ec47f89149dc323e447e89129dbf002c47b80089dbb002c47a80089db7002c47980089db3002c47880089daf002c47780089dab002c47680089da723a40054ed191ce002a767c8e300153b36470800a9d9723440054ec9919e002a763c8cd00153b16465800a9d8721d40054ec190e6002a75fc87100153af6437800a9d7720740054eb99036002a75bc81900153ad637b80069d671bd40034eb18de6001a757c6f1000d3ab637780069d571bb40034ea98dd6001a753c6e9000d3a9637380069d471af40014ea18d76000a74fc6b900053a7635b80029d371ad40014e998d62002a74bc6af00153a56356800a9d271aac0054e918af2001a747c577000d3a362ba80069d1715cc0034e898ae2001a743c56f000d3a162b680069d0715ac0034e818ad2001a73fc567000d39f629e80029cf714ec0014e798a72000a73bc537000539d629a80029ce714cc0014e718a62000a737c52f000539b625680069cd712ac0034e698952001a733c4a7000d399625280069cc7128c0034e618942001a72fc49f000d397624e80069cb7126c0034e5988b6000a72bc4590005395622b80029ca711540014e5188a2001a727c44f000d393622680069c97112c0034e498892001a723c447000d391622280069c87110c0034e418882001a71fc43f000d38f620c80029c77105c0014e39882a000a71bc413000538d60038411000938ce003840f000938c6003840d000938be003840b000938b60038409000938ae0038407000938a600184030001389e00184010001389600183ff0001388e00183fd0001388600183fb0001387e00183f90001387600483f70015386e00483f50015386600483f30015385e00483f1001538561f580089c270fa40044e1187ca0022707c391001138361c780089c170bac0044e0983c60012703c1e1000938160ef80049c0707740024e0183b600126ffc1d9000937f60eb80049bf706a40004df9834e00026fbc1a5000137d608180049be704040024df181fe00126f7c0fd000937b607d80049bd703e40024de981ee00126f3c0f50009379607980049bc7034c0004de181a200026efc09b0009377604c80049bb7025c0024dd9812a00126ebc0930009375604880049ba7023c0024dd1811a00126e7c08b0009373604480049b9701ac0004dc980d200026e3c0670001371603280009b87018c0004dc180c200026dfc05f000936f602e80049b77016c0024db980b200126dbc057000936d602a80049b67014c0024db180a200126d7c04f000936b602680049b5700c40004da9805e00026d3c02d0001369601580009b4700a40004da1804e00026cfc025000136760028023000d366e0028021000d3666002801f000d365e002801d000d3656002801b000d364e0028019000d364600080170005363e00080150005363600080130005362e000801100053626000800f0005361e000800d0005) (ReplayFast.packedGroup 6 0x121c31a503f9326141a815d02b20a6243a815c9011fda3fbc806902b20ca40fc48586cf1dcd41e601b8035120200e47788da31b4a368483c89111fea41b48168fe51d0e15f44834fe592223fd4480906d20523f941718908a05b368c83c8da5122241dc4815033920e15f43395083921e0bf41bf8ea4a0ff1e94485504b85de412a83bc90f05fa41061c08ea49fcb240478a89111fca40ac4b982c52082142c8228906a08340344888ee70da21b3c820890d121609d412d9076a057240437e84b50e3e13ac2858faa9d3b3a74751871ca0f300dc01a89011b7200e46d18da51b3e36847749079120a40ac83f8fe7210640cc7f386a7209a10e448782e312e640d4816848d201a3b8c74d86c91fc224341769014a06724244af9033121d420e2e4857b0a8216a283fd02b20f200dc01a890100723bc46d18da51b4241fc1718908a0ff2414353904d087225cc81a902d090e3b9c7f3907f121d400e4609002a057368c6d28fe72056241a7c3c9031ff2251c7d74e6f9cee39ba815c90320f2241401a8da1120200e401b8da31b4a1a0c305869b05c625cc81690450a1e1444815902f2112243c46088c307020d6c81e8f87121a15342d1883b0bc6420a815c90120561a6c82684b312063bc4484897320fa40b4773900d0da224344878381207940ae4b9902aa113241473f8e890c6d421e2c090858a8e14fa81ed03d121d41c63aa9070a10722bc48e503d86b625f41af503b921e0dfc81d5079a0f20b8c4844ea586b6243a83ece5b1cc6140a83dcd2d1dfa34ba83ccda11b4600d4480908120f200dc01c8da520f63bc448389011fce413421c869f096641f42be890f1d0e3b9c4b98ea5205a219c81e507ba0f6241a840c683120d41fe81e88671d4b25cc171902d1d4a3f8283ece5b1cc6142277fceff123541ee01a80391b4a36844b9902a9fcf3f9c48750799b6e368c6cf906ea0ef243c83ac2f5074d41ce64782a3192141c6288881ea0df240c076811b0702243a836c683120d41ae77386cf0f4941a646088c31fe1419e45189b91151409e4808fed0d0615f482b8e871216409c832c2c712e20b0a7facff5121d418e6348c7aa0c3331c77d8cc8a0a3353c828505f84960b0a82ec2fd073d416e31c8904a0b30bd41d050578d0640347e286cf08da11947718ee70b023a1a81fc9011cc611b4275890b096a40fa82ac907097e235c337505392120e2410c503f846a0b0a821c4d309ae410c81f500ba0163562828d00b1aad4086810890aa09f1a94483504d902a0ba4484504b875e0e9a824c3a712a20e7a823ceaf1d661c6a822c9010d0612cc2754ea59d4a3a9c38d50439322141281cc1b92071410636886d30d9e243448583af04c540fe26984d70a0540f68068ee70da2243481dc2ed06b540e636d890c9d0f169c74385a49d133a3474485a2a06f135426c8502a06b205421c9004a06724241bf821aa05340a4480503189621172817ce8f1d16168a79ec95d121a1b6c79e502d8ffe1fbc162502b92023f047ff87ff058940a67f28fff120d409e25f86fd09d61c7c7318faaa04b0bd44865023876a0e8a810c26512ba099a80fcee71f561bec3608720a03b172c2e7891ca0333bf480c501b99fe0d2c680501986d20d0c1bc8392a02f350c1e28d44a02b219c1ad50138e8e26543a250118e4e1ccc38f500f826a0ea2806c71d13861c6a805cd531dfe35527e3cfc7120139fe73f8e810b45402630a86131dc53fee3bd8ffaa00f19b44dc8672a00b13f44cf84fea007230c48e50018c22183c7714fef9fde24027ffc9010d0612cc2744ffd92e60b1272cce591dc53f963f78fe49cdf39bc2d24fc7920e1a0c7e34ffb8ef23b8a7fcc11f12053fde4828639136e18c27fac85910c2243417a835c9fe716ec4d585bc9fe31d2c3a6891c9fdf13a44cf84e69fdb1ffc3f782c69fd716944d585a29fd30cbc4ae83309fcf21847df898106b93f963fc87ff121608fc1624fe39d6a3b9a7f0c9090e7e270c39e4fc192021a0c7e04fbf90b221847df890c9fbf08d41654fdd8dae22cc41a4fdb934e3f6a7cdcf9b12153f6e2a38ee30df61b2438e4fd98676258c19e4fd78b2e167c7994fd58d3e19b27e9c77d1dc53f464848fcf12c208627e7c21d12113f3630589109f973bfc1f34fc981ba154c4864fc79f82240416384b30ffe13a27e2c6fb1f871b1c38e4fc192021fbc25f84e89f7f0bb41b04fbd92123b9c7d586e10e893eee486832b066637bc1a38ee49f73240c07683811e093e560f88f949f6f109c2e685ac9f6b2414462862e9f6703b419a4fb185420a747724faf8232240a7d6c6571f571d3c3a48ee69f53109c3a787209f4f0bbc1d44fa589da24027d1c2fd1f430f441cf4f998f7a3e627cfc2d7058a3e7612b82591dc13e6e7c187a11f331f047734f9789de24027cac1eb1dc13e4e1e883d30c693e464aa86209f1f0f541cf4f8d8ec21d947714f8b873e3e2612982511dc13e1e17d882512193e163a189089f07242c3ce8ead0f413e067be8f7f848208f47704f7d83da3cd27bdc247048a3b827bcc223044a3b927bbcd751b093c2e7858bde9eeb3c2c5ee4f739e162f6a7b8cf0b17b13dbe7858bd69e3b3c7457e4f6d9e3a2bea7b5cf1d15f13da678e8af69ecf3c7457a4f099e122bba7b2cf0915d93d8e7848aea9ec33c245744f5f9e12)) (q (ReplayFast.packedGroup 6 0x241a8b9c66d120d45c63348906a21b3c0c1f74f19921a216485d909a9eb73d6c78c8abd157e3c9c8868f19157a2acc2898ab4a21b24045518aa7152644348b7ca77014629e278ccaa31e3141be647906f192145b6483866b135e19ba827c9070d06413a8b5c1f503fa3b828b4c3db01da42fa8b3c2db0fd60b1a8b2c903020e039c7825045920210a4822516391ae0b0a8b0cb2f0ba22cc28afc2351f6209aa7eecfdd1219457617c8ee0a2b73ba437f8437083545663e887d91239455e1b1890ea21344245104f199e322aaa80bd0171a91455680b8d469e0f3c1c52650f3a1e629728a9c90b0dae1fec3ce51518b7a240a8a7c161128605928a6c90b05b6452e36b87a4a29331141138c46a1db3bac12090eca28f2df43228b7ea28b323c3e18c90a2872df43258b7ea283240c21c8863211544fe481869f085a171289ecbb91e262eda89dcb8b171a2df45bf8b7112ae2da289ccc450ea2311a89bc7d3123944d63178904a2670b0c49e82cca2631a7c334512f899219a2896c67d0cd544ae0e9833ea25303b419e51279f3a0ea2892c90f0602448e1c09118a1cf3eac8738ee6a2430474481511f81d603a448286991205447611a82c8a2370b244b282c2a2330d8c4b3835aa22f24340db83c3065544563df87bb1239444e3b187671f433e844885111920202f449780b8a21f0f6c87c4f55920a061c0c04fb5920a124c7da4f2388421c72789c6a5120d3c8624984fca09341244884f1f9c8e393c38d4f25855a1f0c4854f518436242285fc38b217d3d4e774841a9e1b24341a28fe89e131db43b48ee29e3b0a7c14d891a9c6f31141198c46a217442c71b8f1d1e123d745708f0d1ea63d447928f1f1e423c4c5618ac51e463d5453c8a77156a2acc5248a4b014a13444804f5594a229947aa8a79156a13cc52d4f5594e629845388a8715362a8c5564f519ea22a047aa8f27152d3d4e7aa8f271ea62a6c5578f25158938de87e8b0aa2172c3458d4f1ba1fa2c227aecf5d1e363c64557910b1ea62a7278dcac11e322a8c5554f19a2162a6454b8f23221b3d3c53e510b9e9e3d445414f4f9e9e442c8868f191e36442471b510d9e0e293a885d0f314bd44268848a1d087a287a884c9092212287c21d8a1ca213240c50f80471439441e5e28ef9178d44165ff8ef71801440e6069103181a07ec607510392121c0460751019976413465e50c7a18e243468d885b1a31431e68c908d1a35405e80b8d452176350a80bc90d202e35148638d42a02f405c4884f4b9aca3c046b350ff9ada3c0c6b74f539ea22a1c7a990f31e42298a7a8cf5121fe3c1c7a550ffa1e62982783ca491e0e240403e8a4aa1fb2bfc4838585160143ee5f981d517e143e60bc8904a1ef24341768fbaa1eb2df40cb8b7ea1e729647888a5aa1e32acc55a85270a4a3b9a877cc3f18a631546228c47187225b461750ed80e601b2875c7ef08521c0c38e50e98daa1e92873c6cf0e4943963fb87f31239438e320863f1f55438677781e9035e06aa86fc4f91f49437667f834d1a01436e48185bf1d02394477350d99216434c4e387a2a1af398473584fea1ab434432c8ff0a1a71e6c4854e819206422c74085bea1a3196c32e8faaa19f240c353855b2115379e4828de701063b9284cc90501ca4262866cc8f192241cc3ed890aa197244444f89c7114d3cc61248f30a193060c4824f37921e0dfc79b50c78766431685d890ca1870e8c48850c18d3e13f285fc1d3066942f62c28906a17722dc1db8910a173140472e90b78a1a3b9a85ac13102663b82859c8b3121942c634180b8a15f0ef40c68160a15b04cc03650ab831204c406b8164a1530d1c1a48ee4a14f0c2c1848ee0a14b2424826821ea1471d5c3ae8ee6a143242c36b87eb0ed622cc84e509f92161e844df87a29cbb140472e84fca13b1e74485509b906a243284cc1890301379e0bc817f1bce425e0c58ee4a12b1a0c343890105ba01ec05a50938fae1f7477350919d323aec48e508f82be24cc0b1508d86e2243a845c5bb12053a6e0e583471f0f0cfc4a38338a01f0f548074e8988ca13a282bc5eb0bce247282ac5e90bde24727e9c77f1fa5413e48385810c2619aa7f2c7031dc540a648386832051405e6a18d45202e22ec4854fc79f563b9c3608722a05b0dfc8165027920e1a6c305866e9fa31a0c335506f8f9a1f247735029920e15f4259869f200d3fd636486cb121a414e1e18260a0f3251408d4da18ca224726d2c037006a36e401c8ef11b4636946cf8da11dd241e482989111fea40a48378fd1204e241a837cda51b46414c4889077120540ae7d5871e9fdb08644845053a0a6367c83c8da51b723fb47e84fe7966a2d22840cb7d031e2dfa7f6c0350072368483c8da5120200dc7f68da321023fbc7788ee91fce409c48350539b4636947f3890320f236e46d28d9f20a636dc6d18da11b3e00d448080391dd23694778803720f240ac83789051f8e3f947298999209e1a0c4834fc7807236846d2803520f23f1a829d053121d413e78a89051c623fb4743904f136e3fb4483905520ae3a22827d0890c16183c2fc90011f8a3cfc23d84050b1e16327fbc80d0fd13a26832890a9fcb3f9473f8e891fee413c7c34fe58d06241a816c1d3044140ae4818da11b3e41e46d28035120200dc6dc80391de240ac3418906a0db) (q (ReplayFast.packedGroup 6 0x4a6e48080c500ee47ca94ccce319e53c1e66b8cb31e0d4a5e6498ca2a497492c642529598de3212949cc6f19014a466258c60a207440c61a528f983e30d2882cc1f1875441e8839104a1fb2e0c5cb524197062e72924d23f16d93dbe5ab8b6c9ed72d5c5b94f579eae2d227b8cb1116513d9e7b38b22a49b2c44591524ba4964934638524ba27a492c631513da1f644f462650fba20643ec61b5103a2063dc47b58f6f17d1440e8818c209ee3491c7b89249175d491e92292471731491692192451709490e91f924316dd48fe91f924116b148fe7ab923f16953d5e7af8f57166d3d7e7b38f5f16493d9e7b390fd162544b6483810b225941c63fa8efb20e13efe7df890ea51b241c2c4869f098a19a2818c77b08c63bac302848f2061421e77688230c26421a945c6a90ac94a2640b8480a50f232423f528591be158a941c8df0a554a0646f8498a02f236c2f94f4b91b6200a863c1a300953d3e1f181c29eb73d6c7a750f39eb62a9c87990c715753d9e7ad8f671e962aa283dd07b202d44068809016a4a341ec928527fa202494293eccfd1a1949ee67d8d0ca4f333f4685527799f6342a93accdd19dd49ce66e8ceca4e332ac787526f991a327a936cc8b193d49ae6468c9ca4d3322c64e526798d231f2932cc4118ad498e6218c56a4c3310c62c525f9eb230aa785cba31e1549765d28f0aa4b72dec5c7525996f22e3a92bcb7b17213d765a88b62a217442c5a04f4f954e3d9a7adcf5b1e9e29fa7adca7b15293dde6ae8f769ecb356c7bb4f6d9aba358278dcd5b1ac1495692a8b2aa21749548858b2c9ed33da458a5255a4aa3c6c7b68f651eb63d7456f52559ed22c62929cf69162d3dde6af8f76a017354480550179a82405a928cd3f202d455669e9154a49f34ec8aa507b9a2e41ea880cd1520f5442668991089e8f34447a34f0f99723c3a7a4ccb71e91418665a906122023302830d0611999493662f924b989244f661990fba20630727accbef1eb13d865f68f609ec72fac7b1510597ce3daa881cf6f220644145f290fb17e944168828c02a207440c6084f0b976a3c2a7bacbb31ee93dce5d88f72a20f2eb47b84f6fa4923dbc8838bab227a2eea883d107179149265ca9247970249165b5924396aa49065a3923f96663d5e5908f5fa1fa2c3a7b3cab921e543f686390fd1ece3d7c56c8ab71ead43f687e8b02a18f2a947a5ca7b15213d365078f4ca1ff28347a64f779eee43fc7a58d6aa1ff43fc6b94f779eee431c7a58d68a18f43fc6b8507ba0f634ac8638d20a0f741ec69a5109a21234a48638d1ea21341ec6994f479e8e349c8638d1c9e8f41ec6984f0f9e1e44046624f0fa0c233427a4cf492202330a7a4d061199d3c1e7839101197d3c1e8308cca9eb33d6478390fb17f93c1e8828c0a9eb3440c60c4f619ec23d6487d8bfa9eb344146044f61a206305a7b1cf631ec243ec5fc4f61a20a301a7b1d10318293dae7b58f6321f62fda7b1d10518093dae8818c129e173c2c7b5913d17853dae8838bd09eeb3dd47b5913d17813dae8838bce9ee73dcc7b5913d177d3dae8838bcc9ee33dc47b5913d17793dae8838bca9ed33da47b58f5b15ba3d8a7b4d0fd160d43ce8798f691ec23d6456d50f3a1fa2c127a6cf4d21e63c1c7a48f0f1e8e442291ecd230706349291dc8230a92180c8d24f8b92220f3c7c552399dda041c07380d4a26f323c64890cd226d453616a914ca46f0b5448588b3229948d6775846108b948ce775846908b943a648587cf21d148c6775806f00d948be483869f225d48b61e7912aa45741343ef82c8a453241c46b912ea0eb24441d79074a10b3bb484252279dd6021403650ad9dd642b2912ceef035e0bc40d552239df61f4440f4e89920212e474452219dd640c290fc91104aa3e3a90ec911116a20844504fa39f46244288cd119121d486e149896305293c0e1c28f0305ce0fba90ccdcf1bba0a4290bc90109d6265c7cb4fe99fd22432809d0131211401e8038906a42b3bcc04e52138b7e240a908c5c51205483e1d28910a41b0e7c488520b874e2442904c6371209481e3198904a40b18d448252038c62241277ccef90d6548062e08902a3ff170c48151fd84c2242a8fdceef0d7d3bf677e8876a3f320dc48651f79dee1be28fac73d12113c0678083eca3e702e448051f189d224028f7c4e7120147b62758900a3d719bc48351e98cd6241a8f3cef3095d47963d1890aa3c71e7c4854f459e2e3d128f0ceef03553d0e7888f42a3bf1e8448551dd9de2114a8edcefb103d47663a38908a3af1d1448451d58e8224228e9c32b1219474677680d4a39f097c48551cd84c6242a8e5c26512154726134890aa38f099c48551c59dd601b28e1c0b31201470605e8900a37f02d448051bd816e24028ddc0bb120146e67748032a36f046c48151b5865a24328d9c331121946c677a8104a35f045c48151ad86c6243a8d5c35d121d46a61b0890ea34f0d7c48751a59dda14fa8d1c17d120946860bf8904a33f05ec482519d830224128cdc217121146661b2890ea32f20e44865195907624328c9c83d1219464678088e4a31f087c484518d842a24228c5c8a3122146264538910a30f3c0c4755185913e24428c1c671120d4606419890ca2ff22a4488517d914a24428bdc8a1122145e61d08910a2ef3bac22e51758ce6) (ReplayFast.packedGroup 6 0x44d2793c69b0c123c9aa15c6fb0dfe3b8aa14c1ed284f0b5c7fecffd058d509617182350519508e341807b1201442e48688b30d9a426aa0dd381161a506c8855421921e334c1818cd4a7032b547e48ad6a47b48f4487537da6fa4e04485537f996232bc9bf941f8ffe2402a0ecd631eed506e7b49254a833131c21992f6a82f074ca0ac37f0669504e0208da52371412e48883cf20955046427884d1dcd503e788849305214c5698a890ca81b0b54167540b8d92426a71cce551c723b8aa04c1d305c60a5a99ed33d1209501e7218e4d09fd50162818e4109f9500e46283dd052d4d0e482848726855006287851112394ffe28584870a0d4ff648586d908e242729fdc99720fd4fe67588eab23c54fde773842f21714fd628584870a054fce6d2803f23714fc61c08366a44312349104fef92021a2c2148feea7df216c84653ed90b215447f5508da11a24329f5c1b127cd4fa638f8eab0e394f9e0e791e0a00b124c8024ff39fe6240a9f2d0a91fb14f8e28b851512394f860fb93df85c644ca9adcfab26b63b9a9eec335067a072c6f98ee4a7b7240c2e493d98ab23cca9bbcfab26ed4d5e6328c79190e4d5a9ebcfab1dce1b4439253d59e2e3cca9bad3750e494f4e1c191d4a3cb4efc8f253858e9e4e129e8c22d1dc94f3e1e883a89e5717242a58f2b131e16b29e6c36912354f2e72f8e6909fd4f262e48ee6a78f172c90953c584ea09cc7c353c3a036341a9e0c6c323f54efe7318e5b09fd4ef6597812d16614eee07183491fb14ee65be864f16fd4ede8b08b1f24994ed69a883b91f9543ce639906d99063252871c9051f56438c8364f27891a44d27adcf5b1e4e43ca9d9c32106794ec62158429237d3d3621791d6a1ff43fc2158f4ca75f308c61c53ad965e17945984db5891a3b8a90cd1f3237e48646da8ee4a75733fc4278d00a75347cc6da91bea74f242c03b82a120414e9664782ab19214e8e1ed81d3051a25dc14c53a199ca33d29cfc90b0db223e40e0539d96a62d6a9cdc3b107514e665be865316fd424e647909319214e5e7368e6523bd4e560638ee49d0748147419134a72741fc733909ca723074419a538f8d8e47ea9c6c3cb068a0ce29c5c1f903e63b829c4c90923aa27047c25387885e47529c2c42710c24d129c1ccf1203649dc67b8d0726a54e065f0903917c54dfe65792b519614df65f086d917c54d461a29350a6f71b5c41f5379918a124c7da8e8324094d5e93792a724e2329c9398f4926ad4dde77390e70d9e4dd64c78722a02b2424826843923a9454648185c92422454485e90149d9b3a54766891ca6e72ad45599371818a032c772536fa34a3b8a9b6c1d11f0d4dae7738f9926d31b843dc5367990e32629b2cc99194d4d8e1bf9198a6c3391c71f84fea6bf24247d58ee70dc247629aec2d505894d6e36887209c93169472485aaa6b321647d45357a4ee336c9a98ce926ab33dc6834f259e4a3b929a9d27f2212402c9278f1b20a23d929a8c3431235393e7228e4f09fd4d3e3208ee6a69b3c5c19a534b859225a416253498af615fc771534796b62dc296bd2d7121d4d1638f89bb0e414d0e3209204a6831084771533f8dc23b9a99ec6410916481299dc811092610e427e533988c645da99bd09b1d16464a99ace911d0a4822999c50713361402725c71d1c961c92835c90b1f363e64237906aa663142c2448502a65f0ed48bc532d92161b5c45e909ca65710a442c871ca653123c8bb532792021fe4214890108e21a2c8f853118d064c42862c3c721894c960b781711e094c8e97e828ca64319f4819531fa41a0f54482531d813e0284770531b9c9a168a8d0d1a3128a468298ccee326063d4a98bc13f027a4aca98ac54f109e4602989c67d262315f433a530f921606d414e91c8a55b3eac32692aca61b033c066891aa1bf240423290df24414c2e8b889ad23d54c2609d813925654c1e20f8f52a60b24140c480e11f5d4c0e2c485871dc54c0696b890325ff162c8d54ff59fea242a97ecf1109f9436e36286dd23f53a9e48188630b9e484a8fad1f523aa3a9c86d52fba0ee240a97cc5830b023b8a97bc4211ea54bd617982f11dc14bce7898f1109f94bc607491d0a57f093404f92bea5df03b41ed916923ae47540ea838d06694bb6482818b0106468a975ce5f1cd2140a757d1951d5e426a974c6c923f54b9e33e90bd22e936ee1b792d69b6f36dc6dd91baa5cb0f541f09184a5c704840938fb0a5c33b8485a9238a5bf120c91a52dda17a3f4296dc30305da0bf448688b522f53c5678a8900a5b33c4c8f54faf920a467449d90c8a0f3240c83c8faea1770ed485d917aa57707b405092baa5af46ac4a59198a2bb0bdc8ae52d5833e068448d52d38d2619e480352d1835a4782967c1d123c1412e8258910a59b1a6c48252cb92220f5490692c9827e04f477052c783624782962c307060a3b82961c07b23f94b061d783a8a57f021495ec06f215942ee85d83c512194aee01d810923714ae6372838106024a7295bc4c122ed4ad616f87fb12154ace0ff82011dc14ac64c6890108561fc43f591bf00f6242a957c82110463b8a956cff10c8e3eaa955c82125531b8c8fd52a79932326c8398c83254b31ac63952a392161fac84e52a1920e15f433e91829e6f0dbc48782ed1e6d4a7e1a283cb067d4a761ed80eb0669)))) (q (q (ReplayFast.packedGroup 6 0x241aaa6c5fb0a8a16048d2539f8bfa120c22f92b69e6f3cdc4874f3d9e7a4e7aaa5cf1511f611d279fcf151e7d3d0678a8f409e7740e479d5549a07223e40dd5431a8622cc27b8d2531ee1480e9018904aa8f24344598eaeaa8b22e48be5543918a45f2aa0c2ff2a7f0c04770553d8bfe45eaa9dc30106060bfc17682fd1dc224344888ee9116640048c554bf91ae52faa9cc8b3122154de957918aaa6b12fc34c860b262154ce1b791aaaa630bfc9f3552f994e3d22a96c439211554ae02291b8aa5310a438e55278ec62442900c5cd240154967268e412421548e36b932aaa4349c4939549fa93e10ec481551f9b9a37440b05061992a521ea438ca520c154764228d00aa372cbc82a8b30aa332cbc0978b30a34346844824dd99bb2377c0b055179baa376c0b053c98b9a4f22a8ac6090c0e3b8aa89ce8f1dcd54466cd8d9926e65154480541d99be339467c927d24fe402ca0e9051249e511ea239108a6cb321c9b28f48aa1f44e44844f07988a25b46235297a52e3c1aa86c9070afa1a648c14fe58e0a3f92a85c91122f225d49075509921220348eac43923a9541e40684fcaa0b20343f687e8aa07241c8b889a12305481e90289a9240d4ce62fb8491267154060fd8701121153fe9a880c3019242a2a7ece071dc953ee4828b67228e53e65b88b86a88b10a4a2254f787020cec4b194d8a86b0f0c03d8166a1df43bca1a50978312425aa7ac23f29e70ed41d44e01866a380419e54f1921a153484d54ef8ee61ddc77154ed892245da8a1cb7d16fe450c32a891ca1ef24341e181b521ed4f361b693cca2772e3489d8b6716e13fb64848f5112be3fb2a75c1cd046e4b1aa74c2ff259d4ee69dc93991dcd539e1a7891aa2b715fc8ad54e5833a3f567ea8906a9c736e46de91c2a9c332646838ca719ee3d24a6fd48519d1428603d90a0a99322cca6454dd88da3b9aa6dc381066953661c0833ca9af133c2668ee2a54701ec78a92a2a5e3041c97854d58fe21fac8e554d3920e133ca6054d19f924602a67c4650d9a3b8aa66c29312be0a42a65c90b239224d48e654c992160b7403d91ca9fa3241c97c8fd0a983388c70f94c1120d531e34d9134a97b52f448654c58cfe11c48f84f1580fa3c52a61d4111de23b92a60c67d25f247a2a5fc5ff117222aaa5ed1f9134e464aa5dcef1054e3b92a5cc0e9066952de410870325d146a685e91a8a2db241c2ff867d22d952d60ce815c9cb31a1c34191c3007a2402a05c90d1dc64abca054ea39d46241a7e0c90108523f02751c699254138ee71d8ea31cb152ce4849139189d52c616a8243269552be3928e4b1d623b9aa56c4c326514f1e4818697278d52ae3fc87ff121608d416650b78a1642daa54c501133214126f6c15d1bda0582a53cf170671529621c8500a947035c06f91d0a5a308dc0e892d0a943382477253138d3e4c4a82cc911075e4162a4fc047087a2422a4ec90d06de445aa4dcaa31eb552661d893cea92f3dfc9ae52f7898a160c21a92f6a39f24343648f18a927242ca4991cea92b242c03d945d0786524e4b791fca9230ed48fe4fd589923f52a47cef51dcd4d5e95792e8a8431fd43fe891ca7fb242c45c93fc9ecf242c9fd91e2a6a7241c25f88d722d948f691e8cf924fa511c9a950ff896645d29c0d381163a43fc5478f67120645847f3537fa47a4dfca108c5518ce313c9ab5383a47a4e0aa46d23d26a5440691e9100a4e34dfc9384f07a8424dfc7834f47a47a3d1a830d37f20c1494e9c09252a20f4df48834f63a6fa3d8a922d38121fe49145ce4f61a6fa3d8292fd37d24bd3da69c08f68a4ab4e0492a50fba7024df487f90faa20743fc9c0937d220549269c090ff2491490e9c090ff248544f687f938126fa44f4630548ba1fe4e047b35247a70243fc9235489a1fe4e049228b969eaf4e0487f8f569ebf4e0487f8f5e9eb74e0487f8f5aa47f4e0487f923f16e53d76a0d8f5ca4974e049be90ff249549fe91e927ea0f748f483d5251a47a4942884d23d221149d6a109274a4e750849394f49a6fe3d22787d37f195a3c3aa43d42119b15216a108cdaa90712e425e8ee2a9031ff48c850398db240e4485547f81d64742898d131120d51f6076919ca8f7242c77194710d8e4272a3cd081171551de717842d217151d6826880d101624240e9828ca8e70b8c16151dfa3c626ec8ef54718ede1dc4771546f870203a4782546d9c063b92a35c5ad134e169aa34c90b046a3ec48105467921e0e240848ea4a8cb240416b803b237d518e5be819516fd518615282a91235517e0f481ef1dc15176485807b0786473aa2dc9110c1623148c254598c16241288ec2d52239515e48582d52041515655a8513156545be53b8a7922de12dc48050f3921631b483990f2a8a724141ed80ed233d51467e4855102c9513e483860b120e409c34d89ad0cd15136481869f2421512e9578ee30d9a20faa24d2af22163b8aa23cd0919e233d2a22c68b0b49510e67f94111a01510687f93811ebe3f9c7ab9161163d50fe40487e8a87b3de40e4918ea37701ec03e909ca37b24048de8933237550ee03a818b02c950e60769120a86f241c8b99183098a4022a1acc311212314c62a9433a29230e460d8c229fbf0b547ef54318bd22cbaa17d23d19f24f0c93e9251221250b6805924f20a25072901d2031362) (ReplayFast.packedGroup 6 0x5042979d0c52cae524a84cc90501ca24140c4909925e6468a739ce731cfa426ab30d6152641597e488904902723e22b2ecef72791596e5c48b531edd5746b2b95d0acb336b41105657916601ec485565587b656bab29c5492ac159460c8891aa48349047b9553d922222d4a9e55d381b2574ab27c80d294938267048df51dc959362469632ac9724140768faeac930c9419391fca3eb39748fa560f8dae583aa2cc3cf07b651644885647985e3c1c61856459a960f746a6513b96ee44eaab4cfab214624241bf81f703a60b8c8c752e3a5c655a478e5643a6061a7c33a4f979f4a26347cb56419e22141ab1fc19503263b92b1ecb432c762d12a3cc90516d22dd4a3c563b920e183409b8904a187244412583d521854166488823f20b1430e48890c3241958e61ea9616ac6f45748d55635a9be33dab19c7070e123b8ab18d0fd220d58be9499296ac5b0a5449d8296ac130b74b04562b956a2acc2918521123958a69f791a6ac4f243c17a8dbaa9df3b8ca7791faac4b036491c56238fde1ffc1665621a2de2a8ca2a8f5ea193425c864549ba2de526aae4cb5d16e25722b0fd5591879587648587f908e2434ab0dc3af05ea41644a9920aac333b84042828cac2f0bd4125939aa18725fc86156158bf617f4771561381b6057ab08c90b058e0b0c3fd824f20fd583e48587eb20fd50663829418a13f3c5403d91e2a99f242c7b394cf213d58368048906ac17041c0848f9cac13242c0db9494a91f0a9c3eb948e9f77243477281b51f75581e7b98b87173537c66f88ee4ac0b521c6725603851a25bc14755f9abf24612b00d0f3290d57fe48584712bf53dce92a8f72a20f49548834f75a4aa3dd292ed25524b93c2e92a8f0aa1f7495487d5103a4aa440a89ed255227957f60e99012abf7242c45c909cabf326d48bf5505896a5412afbc90b1dca3ec40d991c6abeb12d43f787e8abe70f6c482548fa91e3b929e9c37f27a557c61b783669bd3074c9168de9066947d6484880d23e957be2ad923aabdb241c2c3922eabd747e47578e911dcd57a60bb81751e0937166e28dc921f1579e0768340abcb3c5c2ad94db1205374e14b8dd30519578e1e783dd2311578648087f9085247c2aefc91111721d8c8c555dd83ee0e2481e50ef987e43baaedc4b30cfe19d28d9c90d01b60d248d955d9a28a31fa9cecb8b2276451c9ce55d79222182c46a88c322f957567d590e7084e4d12733ce670f1e1e2ca5755d387860572ae8d0c5116a0572ae7c35106a63b92ae6c303121d568621995a0a403240c2189200ab972cbc2f68b309d03240c21c869f1d0157268408b86ab8f337c67254c386a6530aa89ce492a2616aa99dc6a726754f466228c471c6e4f428ffd21123fe527c1c1918cab8b16b4ae1c98f0b55570633c8685123956fe21885cd24255376a6e890aab7b3bdc773531391ae17fc98955bba8225342a61c351298556e6a0a837f2b6f37a419f4f9b891e13f2a6ed4dd1f3556d678b9414ab673884712857b0a8e156cacf55b190464212ad7c0ed29b556b60c68187123556ae62290a3188d56a61c58fb2ab4f3ebc0c48de6a4ab2ea4aaa8ba6a4eb49d492a95a5164d495692a8b3cab4b2cbc5988b1f129a2c72ad1cc5d049e316aad0c4bd260d567e957936eab3b08fc9ae559b9c9a3b9aaccd0c51166472aacbc5190a3e3b9aacac4b31201564e3a8822d12115646098830128fd563e0ae958d929e056a958c72125621c92ac5c493280956266fe8dff238d561e7048e05238d56162fa85ff0c02241448883d1047e41727d9c3d11f65560e4888f7b265d4d8e17e9362a3f324348fc89bd2329560626084c51dc555fe2329176aafb1f9ca8082c4aa3f545c6ec951f242942fe85f838b03a625ec19b557b993254bca6f556f846a0b8c0f2956eaaf31a6c2598502aaef12cc33a5575a90e55ce64a8c97228a31fc94955718b9215342d5556f85a60b32ab6c6c9265555ae4089004aac71dacab15569824604ac7d8556796fa064c5bf55659216471c49c91c8aac722cc7ac52578d3645c292dd25b24ae2df45bf8b7516d2255c5b35561921a22d484d555f8fd61dac3f4555da3da398c8f84f59922245ec4db917e9ec7132c8f45485849251ca991c3d5264549c693894849e1f3c3ca4252739e1e49ca7b9cf731ec549d692a8b3ea90b521493a537da90a33aa7b0cf6126fa3d64616555b9ec230a2aaccf61184d3d266548f48aaaf41cc48590930bba176489b5555833a1a34480544b9166512a9abce2726ad53ae8b58ee122ba53aaa24d4491219554e0f9823d27d552fe3b594bea587242c1e192c2a9934314a645551922217fc90e50ff920e1a7c87f547d918a24141ef947ca83315fca0c54779c5a51daaa7c90f10ce0bb48cc53f985c60794165546f820e51ba9bcd379120940561719014a5f715f485e92fa9feb1b1c7fa5321a642241a980d301121d4c7e2ff89110c0217d498f52ab8ef24aaa9fdc5fd08ce4ada969d2d3120d42b611d860b215a021448250ad8c16241403990ac9d630bc40e892c69b77243c0f68dbaa9cf0e0c1b2512987a244a2a98c1f52a614b460f582ff25a152b63bb94aca96f1df4a5b515b8842456a86eccff1a024374a7352f186024bc28efd1df12153c9e79389049d573aac4858eb127f64fe2870c2f104920744870530ba616)) (q (ReplayFast.packedGroup 6 0x499e87291daa85b4414b6d9673227230c4947565196a6490cb189663291155fe25c957ea1eb2df45bf90f52ca149f667f94c31a015a065979681166150769be941d19ee406c683927d2859417e171905e9ec310b490953e784ae4f9a910ce271c3e4882a55c7ef295556ce714860f2b65497692e8f609e173c2c7b0525fa4ba497a7b6cf0b24bd402e8058f6c9e37402c78d566dacda499a883d66d18f159c6b368c76a4eb49d4b384f7597423dd2b37cb3b2cdd58468329610adab0b54b6a55a7ab4e24128ffcf3323fd495e92b8906a163555485856e5adca241a84ed09d121544be8978906ad235a44480569fad3e241ab53d6a712154aa63b092a8ac7304d4b1c55a18b1256829b1d363121d4c4e2649312abbb57744874e0985420f6c11a82e30106074c14c5563aac6244287bcd9b1b2e43da9abce2326ad596eb1d8616ae2f5c5c48355c788c6571ab34d66912153e5e7cb8900aaa70bc4aa952f78dfe4bdaa37d46f12053ac611b8eb0ae075c0cb2d5383a70643ca6efcddf1c1143f687e9106ae4339747d556ad99323254b56571f827601bc0ae5701956a2accb809372ae3b08fc16a934aa98f241424994c6ae370ec48bc54058d365012a44d489220d42e603c92149ee717d433a4dd1a1f237448ce55c9970e4902b81d7032b9151de7179476a48b49147b954c5a98a2402b3ed0b72cfa42e29aad27726a95c667f38f6aa1fb492484090fca0db41b47a4567398a259cab8bc4b30d365b92b8ac6992a055c4ea6f924aae23308cb7c5703ae062e1ab87cf1124355b8eb718296ae1b08d416982caad5f074cb5756d9956a2accb6c9372ae170b8448d5257ab02495a9fdc48d27f55c2636787490e455c1e45c8910a91b44e4a4657059d763b32b81d14716d15bf6b7e9106ae033bdcacb512f8d3644bab7fd37d19ed5bf6b6190fcadf710bca544fa59f4a47c2a59d6731e0e52cab7ccc392db55bde34d96f5899645c2b79d65b21022e1ab78cf0b24be5232ad1c909185e44e4ad1567b92220f3cb3d56ef846a3c7414b51d99d664762b76c0c729fd3d56482819f1ea940d681a8908add73264639952f19063c3c8309644add32e7c7ba56e799fe573c68056e58bea19fc8f5548f8556523ab71cdd31b7e53f2b70cb392cdd5b7ea2f92ceac333cc4b0c56dda5da573ab6dcc4f2ce5509e0f29426adb33bd4acb5235890a48d2b67cb872d9d5b5e9268fe6adab01ec8af56d3827204ec77056d184964f7ab67cc3917363dcc61156cd8c125a0ab65c94f233d538662992692cda548463b9277190e5382b64cfe716b95b1e5519455247d5b1634f952cad873f9c7b75051991e32449d2948eacff121cb3f5155a2aa4142b60cc251871523e3ee948ead7f320cb5ecc4f2ce631cab5dcc45045a311a84ec8b321395ae6b1f8ef72771523663f8b75273a2e7c7ba955916e22e1c9318c3d1736314c7b9966d1846499cad1cc392b45596e5ae965aa9c35384a4656b79dee43c2b2dcb6729f62dc4b2d56b599064182b59cb9b1ee55ac67f38b5d16e1528614b8dd3294150b6884942c9e73527c79c51e1839a4782b57cdd31ef1491e9239106ad5b49cc7a4927729be4d569aa948cad57109438f56a992061a649ed56a78dae22cc9c956a599fe39f468056a38b9215342d455bfab7e240a9c1cc75190655cc9c18c949ea7560477184351ea54e560609394a1ab130496f50d1a1a24352b50c48f27f55a7e34f9131136645ca948d2df1dc5440e88190fb25225a768a48c1a9e030b64780569ba51e4a42b4cc7c123bd5a5e83291deac37244411f961aad2b241c305950ca443400491056939022124c2814de7a60a379a8e8c0d923a14f0636e93c0ad23108c2869216a34b156c8d2568fa09a202c8994f8f84963e3ab46d0b7242d55fe304957e9f4b391c7d2557f892255fab45d04d27e94aa636692a8acd311c4b345689a74a3b949fbcc8f054e32429fad3f527ed5a1e71793f6ad0b4e4c7d554bb991e32449d294bb21255a0e2329220a13b1b5c84e51d99d524762b40c5d70bbe3b9ab3fce331c6242dc283899327e958fe5be963f16fd51de85b9477085a59f64cd8506acf7092c8244e419c823934909532f922208fc99756799de63b9a8d8c0e5236159de11a8f7caceb3cc41615473849e1daca394f839f064e5c7735381a2064a42b1ec9030872433a8ecc9091f0a264c8ec55c78bee48829c1d07318d5493e9279050a47b092c9f05645ac8a4df491e93832b8d5076b22941ca6ff591491e542fac8a50baad1d5a32c8a4dfa8b7d16f2c7a4e02a20d63d22de5102925d64527055236b22948ca523568c9485245a2de58f49225267ab46499a831d5a320c5440e8b7963d220549268b7963d2491490e8b7963d2485522e8b7948aa48f45bcb1e9246a91345bcb1e94889eaf45bcb1e8f569ebf45bc7af4f5ba2de3d6a7f3d63d1fcd48feb1e916f247d3d76b1e8f5ca83758f4a0d8b5116c94956ad1963d22de4954925500bac8a402a828d64520a159cead18c64ace358f45a7566fac7a2d32b36d5a318cd59ae86283b122f559a63fc932c9f5b1a6c85b903fa07e140a86ad0d51f5a3fc2b33c9112416254c8bc5665896642dc278534f8c7e4d3a89ec4b310224cc49fb50fbac7a568c8b790fb2522591c89e542dac8a4944a165663a1022d9a73ed5cf1de6) (q (ReplayFast.packedGroup 6 0x37e4ae6903907120f6c0e982ed060203b44868fbf066e5ecc4598901297a1a0c259884f06a62134b488eb31dce3bccbd757c38d365e04488860b22c65734176890d11665f0cbc0891122c60bb448688b30602074c171869b0c1637e4ae690390712235cbe0918b1f7e240434184b32d223accab78f67290a08840218045291e3cc4a0157c3af8245eaa42c2050406469ca4282cc9d6724047598429242d3efe1718389263a4f7ca138ffd049a3cc416d95a9008a46e47df8f2f08564032be0c7710ede5df497c97b11201547e84b951f1dc9458e8b491629f5f0f6c7d7562582625892bdfc505134613fa7d7c1d32bcd37de03a92149fdb3b8485a9624a5774afc95d8ee0adc737ccb7150a38982513a8b1c3891e7a458aaf1c7f908524032925c9111166492aa42c24d2b51458ebc089051222182c34d92292f02458c48289110c161a6cabb89012dee4f7ca42824d24cd56c60e98911116656c47ac882124ad55de3419576ab6356c441195e32bc9394648688590a8e208c7ee5163af02244481c838911ae3cf4a338ea523320b8c08393ef1e624f7c8b182cd1202132c10787ff0d06401c78984291d0e169c38d900d2aba39448518ee71fda463c77b869b0086043c6fb8905212e42d47d750b392221994bd590b32315550e488860b2a855416b199504af7b03b4a6c57bb82e605b484757b9ab523b840228fb8af6f049477257b39c0a5ecabdacf132f6154fe6fc953ea3231fdc8c854b58992202ca5a57b39bfa0cda747ce8f121952d67f2955eaa8b24442ff9544ad7f521cb5f8c94ab1b5634a5a4e8f8a9a460474785ae9d6710a43fc890d11662164a5e94f10e363acc85b519191a622c48c84f238e0a3c8abd8c6830966401abd7cee51ef2010c11057ada63a0b5c16757aba17a40f2bd4c90108e23f02bd1c4c92f455e9e85e95dcaf4b4fbc8cc57a38bea1a6c97357a18bea1a6c8ba55a9821256a2bcfcb0d276d37a61e78de8af3b343c884579b8eb62472bccc0e329b15e5e8c682210dfa1d44392551daa3a33fa918c13b24615e5617e967aaf030bf4bc057938a9a42dabc0d7812cf55e46b1d9174af1f4d84a0385a8aa3f01d4a8f575f83aa5d7c8c6578d879e505abc5d5550d0646fabc4c4270e355e1e48283d101da43e28f4c67d2c2a47a2966d63b026a4b3498554f996b653e4b5953b79ee25b849db966e9e431a6c7905785820e04e407491d0a5470624951578382123b8279ed0bd1d49499e1c494672b523a929e7c59f0b32426abc0c2fd03ee5e04480868307123a9485e84b3200e1a6c8b48904aa2724347188e350a9a544c8c055a9820e3b82951c0db211d4aee02292baaf0307dcbc088d72546241430592fb225d4a8ebc081f72efa40e409a9639121a22cc42c92a32b5257346fc839b06160e547ee931d1f9215440ae82e3257e0b3c85380ad021254aaad4c1f7071256a4b058ea4ab5358e4486885903ee0e248cc8211026a44a4ad493cf1c0a38346fb83ad24ce3cf2bc0c1f72da1499e1ba8f4f06ed415e2f590571c9a394488a9266aeff17fc33e8e70aefb1dac12793de9ce347a44d191829c7b38f47389470aef72e1c7ba56dfadbe3b82b9ad5592e69568e61e95a2aef3155c2a1959eaeef38b42a7934ea3db2404212850d23d9568e63f95a2a98b240425e94c4aecb526cbb2575599063094baa577589264812bb9c69b27e95dc616882e105915dbe1e196d4aedb0e0c487561d938a5872bb5cc532cd95da663592929cef58c48a39650a003400473b8fb4aecf594492491472c61568e4848c1b2272308c629966d2b455d967b896e0a91b30bc4848b67120a306ca4657638dae1c72bb0c1f323c15d7e37e87290e4947d64848c2f22725a6ab26c90912061a642648439219e59348fa575da7a23bccad5575b920610e48679256a9bb0b449a8557b99c224349358c892af55d5ebab94dcaeb3242461891492df14f9e0f993e6aeaf1b3c7b3557baa4255eab1bd42903da027c0509636aa0f10e4a83575598725af2925d2af1eb157fe3fc95fe9eef234c34091829e030efc780500ba0163ddaabdd57b24955c8646b8ff6a41b58ec2ff920caa131a7c48486fd09922034a8484392e415d4e481843910225d2499d90cf2b015d4624684fcae9f04d4a7a574d917a5a62ba5c4391cb95d2634f8587260656047cd574783aa1ea414b569988de5a62ba2d0d7277e477aba1d393295e41faa3bce2d28ed3fde2648ff69e9332547a451f59212240c34f880d23e95d06aad8c3cae7f3a34773536fa6064dba82dc99d20b5403e1da8239201d5cf66188909184a50b461c8c1b22925b6a7c5cf110529542e86288b32a154d3e2fa934f0c413d9686288b322f13c6e78d8f64ac9b5934a83565f879e597c7c54e419c823b9aa7dd4fb2d655cee55a959715655ce62e985d51239531648087f9083e5312811d32f1306408a87fc67f21fd5cde7ad924cae6b30f4b99cc532ce15cc678990f8ae57092cb9552999f3a3e82811c23f204541ee6738cf51a12442483d8f1b25323d92b88d71118e55bae61e8c532cda49a4b75572fac624412b96cab5261a2acab56cc89252a5ab2b95c3cf24195ca621c86a72ad55bae61c96712db6321cb755299a2aa3d1c6818d052036337c94c5727983650b2b92d2952ae95bce5a98b5b1ed65bcab91cc891931) (ReplayFast.packedGroup 6 0x3f9abe4c30105fe4c72a67c1d105fe59527dfc34b1fb15c5698197149f43244446b876b22f53cae2be8f2a9ce7241434d9378af2f4afcac892b2a7cf1fec16a9742aebf243c1c082fd22ad4aa6a1592a89d17426c8c98e8b21cd568e617955b2b455b7671784252cc956c695f8feca9132da4a444f23902212243dc4e8992021fe4744533589824c2a7f6d15d1fd9487e32492aca08f243c1768381235937e660d91f4a01f240423691eea4a349449278f1aab8724248cd896b1f9d5f1680e857d2f8a5704ae157c58afa4074be2568d85fa243aa0fc2db283d5ab6b38926b2d5945ce17e94daaf6f361c7bd807323894ef65978b3122c2240c9de97b6a483182c8c25663a63a0b5411a82c49f0b1d344318f84a83b33c4a0e52459cc6399477c4fe7a936494c59396e1249a3f9cb798b5324864914b3192409d1f132c803550b884e51aab57d5672e015f0e0fb97c29ee713247b957afa5f25dfa8f7c9010ff210a48f74f7985c6010c0228f31294146d606d83492369469e48888b3234d3f2e1dd8fcaaf8f3f94afa510f920a03b4887557788ca57828f0d2f71dc55e6e3ac979aaf875f0c176916923c14c4634f93109e030db40cd8f00a3c34784abb89112f8e513c48251e1af864784aee51a7a55e45ea8f0c1070212132425982e31e6244cc480517981b2423aabbd7c32bba041c0848f892f8655dc1d8963b05ea45e430596391209428e2a5934eaf4f036c0c9815aaaef5f0cbe395772f4e44bcb1c8904aaef5f0cbe397a72da22404abb869b2c722412966c4bf25b93dce34d8f72af870b8cbe18911121a22cc96695cd2f8e428c8bf8f59120a0f848bd86152c7647848d3838903a60c0417f80ed066e4bb47bc97b525f21b34a5e835106a65eba7bcd2ed120a4c1487c8f79010a08840228ee0a1474b348f084b32f8624448d397c7049e1d8c3b8876f25f23a7448290a32f6a4c14171838903a60c0417f83db2c325abc02282209d3b1a6c3059576a59b478425986832f862444be39169204e241295dc82d105e1692851d63b1fa147868f095cd12022434be191a72f8e0b5c851890506020bfc95d50a3aac6428a8f0c90d234e5f0c48091e122d22412bb0c2492ec1478616b89112f8e428c264944ea1472444851944f049e132c9fc56bb84465aeabd6c13516cd5e568319268af870bf4be189012f8e12cc34191692f2a409c48257c3a34e5f0c184830b2f595f0e8d397c305c6092c16b82cf23c2027c93357ad85c6092cbd64eb39b1a36447595583ada6560a6fdc69b1bf53ace1859266a34f243442c86d7234e24043fc84290e361a0c74484b32aba3acc17e91a72f8e240425992cd1d3a243442c86d70ff210a438d868307123cf4a858e8f22e65a34482900f1d553ace48888b31d662084ab492f91d1d3a7648084b30ff21a0c2148e89121a216436b8e9d1bf24be4747968d208e52f4ae6889922e6487c482517389661a0cbe3869b22e5428e488944f21461314925547d922245f49858f1328f9416e84b822f2b593a46748905b2669469e4868859234e1fac36b8f232f8e0e2417195b12b9a5b7417e95b0adbb2444ab188b32efa52f48bd917f2c7640241ee96dd296e010cbaf55b1921a0e2479e95b127ce469aad8c9112efa2444be39169120a182cad853e784960b8c48688590fd61b5c7918389245a37a40e983cf27ce528402197969ecb151c7f253e7af864f9c1c48f3d0ebe1fac48688590dae5f1c264880b0fd23a949338703259a582c7758f651dc639cc728912f1f4224128d3c90d0dae469c9ef824906023efa8d3d3df0492093493351918d0a46426fdc609261542ce98e82c4aa7f4eb4ae58ee6af8319f42a885aa9c6f11bc9a756bb838e463ab9ed6db2e7a5aec71b963f2c615f1ebe397c12bba04240838f30af835f04a9f89112f8e42cc6fd8301049a3cc4ad4838903ee469c171804503a60884ae689010d0612cc1068eb2a1675f1c0fb838928ce3a940838f30a76f526c9db57c1af8e5f046fd953f1222235c0fb82ed0602243436b8fbeab1b5554ac657c1af8e07dc1c494671d4a041c79855f3956a148455954af8b9a16a2be3d7c72b9a07dca57890109661a0ca9f891111ae5f0c1c482ed2a62243445996911d6655bc17181d305860b343ff95f32f625f0485e85830b0242cc8d394cf07ba082c3d594090442010ca4755f39e261a6caf9890501da0c046e290292f713ace48686d71d655f1ea5789012a7e24444dc868303ee12cc1c48f3d22ea1a6c8b48904a95f54fc48888d703ee4f7a835c8b920d55d8e36b88b32ec652bc21092af29e15f16ae085acaa7f54fc46b9794ae375b4cb8d55238ff2548aa09d3ef233154fe0fb979504964f8482f84cb05fa240434189b903ee0e2479e91750d3645a44824df98f0e1e047ff5485a09a0b32bd9c90109661a0c743968d92021a0cb4657c383ee5f0abc0c90d22c721642a88fdcadbb24140e980ed2dba0cdabe1d7c305da458abe1c2e32f8624148b195cd2f02244481c8389121a22cca5e97b322c65e04a4297c31bf15ece480868309665a4475983db03a603b419b97b306a639f46c997ae9bf337e448292bf2b52573481c8911121a22cca5e838907b6074c18080ed2a7e4c7419b97b31dd2504c1a98ee51ca24bb4a38963b22f55216bc0891111ae0b8cbe1890522c6))))) (q (q (q (ReplayFast.packedGroup 6 0x478c7b38f15237d50f6a1e8ee4a71f50ac9c756cbad9643e2becd7d91219613ea43984da0e63252c25c07b02ba57441da917ea173020c85c58499e2e03b489a5847a5f21692acdc6992065485e90b955d2b35519e48781fd28cd6116487838105fa46b2c21c90109664c9ab0cc3db2c316106be1890eb07f243c1808ea4b07b582c83b583baaaa401abe8c80d2fa1437e3b890deb07312cc2649771120160de48882fd2cf560d62318f96a873240c1c09438b01f603c392510d85ca4432c19c2ed2ca960c622f848322ed3f8e0e9929caddb5bb47f1582fa9365b5a8dac90d2366256c8da53078dfe4c1ac16ce331c625cea9ccd08127322412c15c4b308da1fe428584290d0613c2730c54d109e20fa735ce6b1cc25efa98ccee308664c62c14d42b1fca4f8448457db85a65f6ab81d275161a3da2745d3ef06e9392e7258e8aa7cf0b5c9f35763aec6243282bc5e720ad5d5e48587f92ead5ee6bdc8902adbf3cc4b6f5637ac6e243aa4cc1352931605e17e9816afff5ffc4804f579eae5c0ab8ad715120d5cc6be1890eadbb38b4b6e573dae7a2422b8dd71b1221499e933890eaeef38d4bbb565facbe2442a6ac6fd2a020b0ac13c133304d600ec01890aa43f3b5490f4f859f0a2422bdbc13b2f6d569e0fb890e9d233a147484faf87163ebab5dd6bb12113ace759890eaeff5dfc48351b5a36a24326fdcdfb120d4c462599310af635ec44835785860e5e1287fd0ff120d408e8118910ad335a64485572bae5624427bbcf77120d57feaff890aae9b5d3448557d3aeda21a2b77c911231227248bd5207a40e2412833d0671221464642f9190ac4b0be4b124e719ce2241aabfc7652afd5a863b296a0a457507c9154f259e4a323ab85d70b2ddd47568ea8908a5cb365c6c993bca57336746cc93bcb0470f6c1475825920e17fc33f8e70ad1b5a3489452cba596243ab06cf130d3643e27e0c90b03660a74ab2539fa73e5042b89c90d19c25c4a856c42b237d4b2e483820103fe0af416092cb040207fc85a90aca59724449659317214e02148e28f15257e3f02876c3db1d3542b610081ff215a240c8768d8d2c1a43b4c1290ad03ee2424a8082bd0562608c95c560d9fda2432a3ec4c925b14ae63ba8eed1206242495c94d711ae20243f487ef1202242c073807b28fa4bdcb06547da61651f478989cb2b324b9413e944f21f151f63ba8903020e039c9858f1307b60c041c0974f300a380484b947cb04b43b477690ad120607dc48492b929ae235cc128f1112765f4c97b8908afa74024be988d703ee2424406950121da3bb47e995f51202535c8048ee322ee3c547fb82c1057a0adc85689033046242c08380e70562569cc02835506f60e1c9d492390332066c0a894d4ab4f3bb4a6b890b01ce235c7718fd3201245dc78a8dfb260a569c7d89589052d6096856890303ee242487692b907b643b477694d7215a240c0fb80e711ae609477190091bf65cc49855825a5ee2422c11c8d70ed61fac7fb52b9a57252da876c1f705825404959808511ae242440684c92abe43b448555a191ae5684c11562d9f6258b2856c90f040207fc15e82c1120e42b448781f71212241cc12876b2a02235c3f58ff6a15b24449659317214e02148e28f15257e3f02c12c3db304a241c46b890f03ee242410081ff056e0b04485857d22da456c85a922f1faa10e4406869f201242b4aaa942325fa5f5c95995d3296e2432c13c08521d960962648906b0473f4cafa4db3a31e36cc8c65041921e45ecae69040b043369c85a565bab5241da920d24112213d0e9e48f32a50311947e84e119c220a6c96a4df1a24260146f84fcf92123f3c498918ea513387c710847d25124a0430c8f432182596a8f4c90725f247a2997c9112da64cbaa8fc90b00f647f48e58ded1c06547a838c7c5100a41c2c0fc5550a864dbac0ec33f12920ceac0dd2b32b396066039813302b937363a791dcafb719f4a0f82d51202605421494832fb61c7a6ebcdd71b9a467ac0bc3d12e9d3c9664893a51e49430621984c521815bb60fb8908a9ff53fcb7680c12151565eacb97beb02b1514a225813ab0e562419d581192160b5403891fcb01f2634390580d92160ed411f91fcb017241409a8f54b013075419b5807a072471ac02d1211b623c12c01c07930030a848e557f5afea2442912c1d124495ffe98e94651dc15ff62be9570aff724342a888b51d5d43268648904aff3241c46b85ff29a647a2bfbc91111ae1dd4bfad5431396516abf9d2af12215fc62ff88b523153e864598fa0afdf235cab755f792160b7401e95f69fc724241718f2ea9e353c47f19192afdb43141da9188afd75604a54508d90ba42328d5d0bd23555b5e58e8903161a4584b6b55b7ab6e0cd2bf4c7c70f962472bf3c273191d5f967dc91211b624f72adcc1d32b715f8e48385ff25415c0eb8196b2ac1f242c3f5890d11662164b0796a72ec55e6677290a92f315f8664b9486afbf40e40d8909b10b22432beec2292b595f6eaae8faaafb31544ab054d59e3a5352bebc1d50dc6580abeac5ff1dc64abc2a4936ea407241434d9202afa73c4c98557d18dfa557a9cecb5b28f22ddc9ce57cf8ba2049448157cda93e10e479757cb836e09aa8d8cee5212e46c2bbcce212ef13f9e17181d31ba55c0ea4d9253164e5b845ae923f2e06) (ReplayFast.packedGroup 6 0x4b4c8b08b0d01b23bb4b1c8d37068e0d249b99651184a43bc61c96711d02219489b8d0f25ee44e4a3896db18e65bac80d8cf106de0c5c60d8ce123ea5ab2b75d54f05823284b75957b18fe0c6cae886d7222a427cac64e81920e6294481869f01423e3cc5398ab30de04c4747988918d62e4c5518f5b24a62c74bcf96d72de65acc93a8b6116a64e74b74955b20522a3c5869161068e0d249b99651184a43bcb3882ed07b603aca0b8c2f2836496c92e8c3d24c2242c484843901b23bb4b1c8d371d02484ca5d85990b3e418c9358c2f18720d2c48489070996406c67892f72272542492894711942338418d944b1a1e563430a9233091e4e32a96c339067a07540e5976d2b7e3a049098d0f212617448d88d9526e659446128909087230bc89c8fe12a122044650938d98fe5baa928c909120e44e4a8496db194231cca908c8924ee3264a9794df19ee341c9288d0f221161be48398a512061a7c0508f8f1d1e629c5518f5b24a649d4a0d979f16c2496c5a9939d17265ba492e96391a6e3c0404f83db05da406c67892b31e623b8487081d129d23ac460d986f121631acaac938d314a027c0508ee125663cc4a7481d1120e240c34f82ed1e2e62b4c0e83132a5a0b8cbe694e7211554b648494e72a594e36a0b939106724e344848c2f2eda0df41a4831d06320c7c89c8e81187a5cb4ac68ce124ca314ca8494bb0152418cb388ca124d645bca9096f324ee5acc6118c392db631cc6448c992a5e537c67b8d0724a2343c88458a9920e6294481869f01423e3cc5398ab1e02027c1ed82ed010601d40c598a9099604c407591d101b205942c5983ab1534acc7988ee103a253a4c3798a91e2e62bc481869f05da0c64191981d2eda0dfc48492ff2a5962be0ad831d303a15f4c56d76d06fe54b448458ab899615f4c1d58a983a201d4176939106720df418e94ff0632056c90a819928c1629e48384cb314a240c34f80a11f1e17fc9904f8f92061a7c1ed82ed12223e3c12581ff03a253a4b33832306324bfc916981d06722424bb68f172a59629604f80a1299e3fb2c51c9070d3e40ca7c7c91125923e3aa77c6df0d8a53bac50cb751715627e6d994a09b4f210c424891cadf3242461791392df1412e4888239209545ae48483012a8245ac6d38f2eb13b2cbc59885db0bc224728cbd19712194bce45992f29d3b4be474e5679ab9659e2b16c2352c595aee17196baa48f2d4c8409246ad0f38acb43589baa82369c7dc54818d12234ca404f978546476ab43ce2d2d0d42de85b8f96b13307dca5551898c164622a79c3cf29e5417682e8910a32f3f24a6889cb232d384e70992e29f2f19fc7cb5893b126240ac4bc90f06fe625a841c90f03ee420ac4bc1f71d496256482869b09263a0ac49c38b1e094a6694c8910b12314444028502b11f244446b877525b55fa6bf48c909f871fe47e1552daa5a240a7cbc46b1f2d623697c988b90b21544a2258898cfa508cae958878e321c5c2d25885a93e10e4a374ff9875e3e9ab5bd511275a5adc9de53f186de4fc28f8c46323e14ca63bd93289bcb0ebc11c83d5075137ae6f58de51ff1620e482860b298d52ae17194aab103242c11a930eb02b1604c0a57b388521692b45c2e32d162422744c9010d0610a474487f92bc63f1436792f92f6561fe967831326d954cea99890ea8ff0364a3f587d90b246029f6c67d27d95076a9794871e1e5072720ce811c81541e788869f0992541ac3dd0bd1d494b369668906b003242c03b9800b0f33c5ca7b5349a6924692c3bc551308d5fe63be877f120e4be4bfc587581ca0cf2bd7d7af120d61ce1769156b0e326b42d157e5920603b41c094cf010656a4bf2586f86f20d0cc0e586d9202470c065964eb0d75404b198ffcb0d3413440682c8ac1358244854ec390223c829c9d39320fe1f54773522d86fe0bf49164fa7879e3e9a82ec3cf20b9397e9048e5f2269435e21c90d6b087610c48753c785aa4ec2a5fc0e91fb145768ae8dbab087610c483503585c640d2807c901264e1a2c238899f23dd610ec2187710ede4be433e876b201e50a404f8e8f2f921a6c34f89051206533c1c095a92231403e3b8876f25f219f42ff8e7111a62354442876b049e610c9f08909201e154445a94bf10b21b5c97b8fdd107e567c176834b1e2e3a147ec94f72eda240c34f84391d4e56fc9e38ee7108e3aa448e88071fc1403e3b8876b049e4abca6293e125ee2422a5fc5510cfa22d42ff846f0c421964734865d1cbe38cc715934f120a52fc42c86d7201e3f7441f8ec30aa221647ee867d116a11bc7198e2b269e2414b1c890e9d87432c46a890f2322093c9f089091fe21b5c42c876f0ee24be4176834b07b63b0c82697bf086a10e4acf89031e2e5362761d1332a024dd42d58ec321c9619e21493eca33f122c3e087b89bb7243c8b58ea49ff3240c89089311ff1373e6e78ddb233d59e69d696792779619621c88110d4e124c27f4f25a0de3bc4792586383960a741484df19be261860718ee4b0bf203437e95f4a6bf4d7c488585d92221dbc8d3585b92221d8c8d3535fa55e22d4b77533da67a4d7ac2cd50120ed5d7e9f7975eb0af2164bec5855937a1c8aacac4cb1ffa0b54aca585386f60e1c48d505f83ee417a9c3c9090e9e4e1aafec1d52bf94f9617693e4b0a324244089012a1f3)) (q (ReplayFast.packedGroup 6 0xf3cb6998beb2032164c80590b9dd64be2beed7dd0462425a82dd6e928955f76bee905ab21345649e45907b1d651e2c82c3d1026a62fac33c68b30cd640e92696c2b2031084c3b58ff96ce5b0ac7ec9050d3244d26ead42b25d14c3e48384c9204d51a6485823528d24c3c6ea8ee4b1f724145b4908131f32dc4bbd58f787ba0f44bf852a9a5523b8a7adcf5b2dc259bcad29736b1eb4d24a84561dac3a242abb2cb0d22c25d92b34cb0d1ee1587636b88bd2c3a59a284fcf5d213d639e7b598eb24b63b74c7358f39ed663ac92d947931cd59c662a9670a20f3154883566d98aa59b2930cc53220d556eaad9260b1e3556c61f5559aab24982c77d559187d3dd65c48f74ad672e24b595703ae062d7ac76d70316c1506eb81941aa4eb49d45af58eba4ea2d827b5d27528355106a208f6a9edf51047b74f71a8822d72a4dd49b1ee1494ea4d92529eb73d6c7b852c5a7de5db48cc54efa9de3b8a70dce171c355f9604297e4a87b50f44844df19be2240aa5ac8d72969363e6c792c4abb717ecaed58b5b16a47e29f8c2ed27e14e4e9c9890aa71f38a49c75661acc2241a98cd58126315de63079778a9835304483553591ae54d2967d2cf120d63861b798e0a40348044815873b0e6243a88fc0e9223d62b61c098aca41f483c4884fa19f422442c44d555311151fe098947e9ff308e47fc5857b0ae2432c2ece2730b960e62659838afe35fc4488549985de5262afcd5f912215a0e3b896829fef3c4c7888506b03f208cc0f52b7891a182495b583b899660ea748ce911209390672e8e409e131bf43f58f091fed50fe37e943ea98312f4a6058e9a10e3b8ac3bc67d30ed4ce63bd9338a13f496c84f58e7add23c2a84fd09f1e153f464828b69210249629a4cf5b24a562864828b692102628285fc0ed217d3b764828b67228e6282c72d76d0702422a967c58722614b1696292ceb1c7638cc7289091132227444a87710ede093c487890725f239c476e82fd076258e4482869b31a604ec984987f12064d242ad84390b324842c3fc3cf121e4b5c83b987f2b51638ea3898e512121dc43b7942b0842241c97c8f52a913490ca4458e5913a22543b587710ede639448098e3096e3f42c72ce65121d638e82f890eae272ad42918ab2a6cb3384935952126ca5c4abdbcd8d2f6d5aae09a92a29dbf1a4476f54899cee52227cfc1ed1f3d399612593e0a11f37d48474e5b9cb6399490258559f566154b5558e1a7de10a48065573a52a55ca812d0c5116640941d458df826a4e6ac6ecf1326153f0648582351f815016ac09404b1b724443b188c520cd636626488d72fa1635e171911cb1ab31fc87958d384963e9ac68d183134a45d2c67d3ef06de1c92a1ac0db212e50d2c66d0812c616136636890b252a6132c65d5cd2231632648898c7920e12cca27555d920210a4aae504599fe340442683512cf13a4e67f8d0110965474bdf84fd1d263ca448e8517288552cebac94b32db542e60c582a12171588e48096232089631699b9742b1872444125920ab1830f741e7918ab0e70e04c394f359b1a361c7bf8f34accb19fc2389664b17f0ed4947c2fd075159ceb6d96732c8e4a3ac5ed63131774b94ae596b8abb7161caed53fd92161d8c9fe4fb5920a1a9c2ad8fb4b17324443bd97f49dab241c8148ed9af86240ab41c6112d053b7697b8e511dc53b7e76f8edd1db23b542e595c11df162de42c935aa0a7242c0399052b0e361c42d458b5921a151ca5e86c91dc562ce66f8ce526fd62c60ea9654af1b0bf4bc64eb183fe3ac297fc0e506920ce2c57d541282d42be03d90aea40356fc4d49200a3a3388c70f88590842611a8b7c4cb22e1539e327818f12094e3664787d3192153ce11c94f2a46724443b19544a89730c4484926124ca5a74aac525184565f72796c90905c63cb2bbac8c52ee954264818b1d22c25bca84fd39d2dd157463e08f22ad8b5b14481557ba0124c42c17d82f1edd5ab630e8b7ea3eb19ec344891caf272404bd997932089447e78b911f2115594eb29890cadd71074a3557e9afd2323a931c2d52165483e1d882ef241d498693092632c8e30f2bd6cb8b2f5a2dd2740d04d101a092ca964ddb921e0e246ed524da9364932877c493102214229ebc0ed31254ab633f8471117a5dda6d0c587219d487e3a6874b243e368495656ab9f565aac9eb54e1aab2499461e906329c154b69599132ade72c9cb705751ab025d44771545fa8be5b5e16b90b2b0df2e4cb74581f9c4238947148613303d5e7ebb6987ab14f0f0c95150f9921641fc3fd90f8a393242c7728fb1039647247028f869f1f60149ee9120a1433c548504fcbaeda0e04481857d2425537616c94dcab5b5ef4c0e83391e2e62b2b90c6fd2e41386e70d95ad1f9562a67fd87b50dc64adc77158a5920e6294481857d3152241cc5289030d3e02847c798a731562a8c7ad925324ea506c58e979f16c2496c5a9939d17265ba492e96391a6e0f6c1768e8f30de04c407580d9282e2c34b6b8909185e458481498892de610e4547890b18d65accaad8c3d24c254b448398a512061a7c0508f8f314e62acc3781311d1e62246358aa31eb6494c93a941b163a5e7c5b0925b16a64e745c996e924ba5b5cb7996b32ab60bb41ed80eb282e30bc61e926120c6242421c8ea7121640a454786850996) (q (ReplayFast.packedGroup 6 0xdbcb1b51f1885247c48f4594b9d6256a2ca4d2b320795dde2a888b510b25ddc9ad8e33269d379698b8de4a8d3242cb648f7125ca4ae455983c328d1651e743902ab187308ca9798f13185448e48782fd224565162a8992a9e8f24441e782fd241545568aa8d0f1e8d570e3f78fd32e413fc637d92aa9da71dd4a1f5187901e461abe5c3c32f955e0e34f94a4a2cb240c48291651e0a3714bc1592d963a240cc7a948b325959c686598e3115544fe48185cd227d5bf64828b6921025bf2c8ed91d19c94e4e9c9901ca8675ccca199670a9f34204a7c52b196e23b1e84096069e132d4cc905573aae6521aa11c3cd0792246a6d5c907217a36ac48888d702123f544815943a9665c9aa85c8592ae24f24a858ee69b57241c4888dab1b52368c6c58d891dd2361cca186130c162414a11890b1e122444804877d1042508c48588b320ce555436690f91d8e197c34189010cf21a1446b90a110b21c0caaf94b72f165ffc95882af1da607547f8979b2b853c26486969f1222235c7848908a8471a0c480942305aa5e2aca1c9070212240c48888d7217a48baca0d14518fe320a7ddd1b31f75524603d9490a0d741ac485593f920603b41ed82ed2fca5b2ac9ec38127c964ee15f8ca0a3cb54449de58358cfe60d286bcedd16a64e72759c90f03ee3acac77cc2331dd42ce1d79666a0472444b699022a98f531cc41963b20b15aa69e48ee7084e61c2c3ed87d121964ce1d89932b1bf4dd49159012b267634c98498d3027258e448298d32c7664e4c9998df121204ec21c89070d32092c37d8eef25f65aa481492291202598c8598e811216507cc7186c726ea55a486b91e4b2730ec477798d302765d82c99c3b11dde634cc99930931a564de9739046b26b235c98759338276596c4815529a042515ca0f952912015d86bc29533a566596aac9d593121559362be96a8ac4f19f47955931a7de411ac6fc90731be1a6cc6f993112023bbcb13964c9f130ec47c4564d83da241c97d860b06de2424481954f2c9a07b417e88d72a665d84a14564dadea5934a14593183da241c97d868332620bf434c8dbb120564c62599006b25f4becbd8566f89960b12bb0d31d1bc60f3cb0b58df8496637a7ffd41f058d637e17e890507a2637a91cc9070bfe43fa964cd89259248e285bd0b7120140aeaae902aa87f1fbca1f4f3f984a4412944cfc11dc960669de96c8b0db221c4478e70adcb1a74b724fa783e204249f84f89ada63e247d3584d920e17fc9905573aae66132947c3c907564a3aac5c69b2b15593eae691190702243a913c133244d579e1c095e6a5571b2495553cda63a50a2781c8411dcd390621c8e4129495a5e3fc909cb21f643c483515999fe212c680538398fe4e0a9b7c1f706fe4662a87c9111ff65fd29e8d3d12a1d516e488877928b550debb5919b2cd9422e25992dca8eb027ca4b5117921a3b8497a80d9222d4a7e8b091ffae6e5b0ab09c1892c254d8eb3c96c2b18732646439915ae6659c48cdd64718713d467a8896923355a7e0fb83db2d3e244417681d3322a630c1889362ad3f0f6c85f890305da505c78b89070d3e074cb4f81f706fe15f417191ff0b924a7caaa9475096624042658fdf121613142609915211642a46d996c50e761cb439b97cd1de23cdca3992c5058e4d143fd859b26ee4dd4363943720124dbc43e9744a53f5a7c17181f7120e51d4259890109963f7c48584c50982074c1bf82ed322a422c854965907b642fc481857d282e3c5c6d996c50e5a1a7c8a0873710ca47fc7788fe30b92172c79b93df28e64b141638f31268a1fec8c88041253e166c9bb937522b208843638dbd286e40249b791c110fa3c54b4b547587b642fc48189070d3e0dfcb4f81f70afa401c17694171e2e074cc8a908b21520b8c6d996c50e5a1cdc8ff90290b3e167448098a51fbe242c79b9344acb336e4b2c529f808208842cf859d044a4d12b4fd2cb120e132446b83db217e240c34f837f05da3f8c2be9229200e5a7cb1d86150c264a7c3b58fd328ea242c774808529d54a7e1bf83db217e240c26488d70d3e074c1769915211642a4a0b929f05c636cc40696330fd23c0c9e6807b2abe242a9e6c7ef12013c0e3f88db32aaa453c0b481871e064f3411782211b5a593c26f986ca8eb555430986150c1613241ed90bf12061a7c17694171e2e074cc8a837f1fc61dac12787751fa6242ca3a8ee908660f0ca7592111cba60640399289063a47f479f87f105aa16747ff53cda79a4662845c2e303ee0f6c85f89032f9a0bb4a0b8f1706fe241c2be869f21165134704890b1de6074cc8a8fe3312e3cdc8cc92c506220c4cc6197611daa4f2448086cf314a459cb37918d1b524afc770592da2c25b22c95c8592f6557be2c395eeab4b243c95990769f17141c9998f8aacdf1cdc3968724adc32dc45ad949ba9365b84b3795a5249964a60aa8159237d5626ac39589066d649e8df80bf0966144c81f59258bea3a8a9e3c07b278d648eb1893bd2d856486b8c96072d66647e84098feb23b521c7928c94ab270b5496156bbad76564c392591b95465154a455919961a3d6ab16c2e31b2e071cb165917961a3dbab5dc90903ca5aeaa0ac2ff039e5052c8ac37f30394dee42c937ab227214c77e5911921622f48f15877a5ae4fbcc3b8906b21f1a0c819590d8472) (ReplayFast.packedGroup 6 0x49bc9a789110bfe241446297f11042208c34d958125cd49be480890f269e5eb44809977121e4d3c896810702123cc49f08909122222d485e867d08722c7c21a8c2f18fe32845479253161a526cc7585511726343c2ff8d37120a2d9cc738edd0d365ba49738e8f098213d4a1492af156a2a8c60d8f7110b244e4aac961f29f65dac6118c392db6441c643926f254e54bc7879645290e63549c18fdd26f637e4176834b2ece60c4a7b57ada99e4afcad45831821a2cba896c90f122222d42ff88d7225a45ec90e882329ad4d3e9a7997712222404487983105c65f0c0fb890b046a50349f084cb2ff25eb2c18c90132ee243ca4f934f122224242178435087260c4c21890b00f60b54127867d0bfe3ee41c09989034241e4bec88211122208cac092d8b06324044878911306224446f9890eb063242c03d823505aa154445a85ff07b63ee41c09989034241e442c97d92b9a208441192af2f7a455cac098312822460481c94931c26471abecc90b00f6601cc2b92e320720f04a494df38aa222d42ff83db10b21b5c6f997d923023944ae68821255e5604bde9831282137ce82382ed062e5ef2bd6c91111ae4b2cbd65807921601ecc039856a74f4e9c9f25813a2725ccabd6c911116a17fc820534fb2ee2404482934f0716243c0fb97c31d4a242cbd697c920c94d3ecbb89111212264c21c8435085e19f458689050d3617fc480949f2f5a4d3c127984312160b5403d99891cae208444888232b0247aa9a7ca8f24a63dac5b38905228e4964a4d98eb1dba24044888909121e0e04c378c1b24be30bc89c926510b232846878b1f0aa222d42ff8d3719e2662c48582d5046a01ec551998919be4d3cae6882110464abc75295811dd660c4959944301d2604c8db94f71be650449b991811ee21b445b88ee72cf25dec739924930194d3e66f8aa312222404485807b116a33c454792531ed6451c92c8c1b24be30bc484913924ca2164926949b0aa219f434d8d372fe22314c2b97fb20724d3ca4991c702aa0a8414e93bd2db25b249248b712b925decad194432d4a62cc83e4e57b086242c03d82d510b2154433e88b530ae5fec81c86c9269e524c72b815525f2611c74793b0b01b5724ad158b389964ea2cc4d649208d662e48788b50bfe4fec36b92af30ae63041769047062e53dc7c38f1703aa421c9c78ee2b0df4464be49428af5b244433e88d7261d661695798daa6bf24442ff98b926bd3c0e77e88431e0565decbb8135121e65dcb1d8901120a1a6ccc297ad03ee41dcb8ed7c325ce5c7448557ad920a2424cbb8435330a1a6c487963b2f5a61bc85e92e709961304480963b3316241445e85510cfa124c17e869b331259eacc5c90b26125672c37c90f32ee4c2483b57ad920a451c54792531212661cc7599772f5a3dac5b3925930de497461799850d36343c487963b1202662c85e92e71726132c26084fb09ea50a455a8aa32532306ca7d91392ab2587c611976b185e30e448491392db6441c63f8c8724de4a9c650952f1e1e19f412582fd086a1a6cb1d98b30aa20bf445e99892cf562ce48598b305aa01ec88e88b5072e4abccc091cb278a6032cc5c90f32ee4c2483b53c5863e4f12cc4c85905fa4abcc368fdd26f66124cbe5987961a526aaded5bd2779661648299772f4641dc487813902764acacc1d6c9172653ea882cc1b2e4e4414883598192160e5c03d91fc9c7f4e0ca43562f921631b4839962eb16734e448598d5290e4df482598b2b0df63acbd6986e9c8b391471f871ab2ff58c4b6c8f6ea39333fc680951d2886212c9f1533db12a4cf2c00d801239165f61a594f6b2f74ae4b8058cda49a5b0cc664e439c8638fca35597391ae5dfa8b3d50122cd538660d94e0b2f350a46fc520d8cee1a3c31e8ef8b2ef243c1c082fd32ee19f442c8551329e474490685510cfa474442c890f32ee65e436b88bd05fa0f3cb9598e332e64abcb0b909aa41b24141e8824b2e564834b0b98e30aa2216436b88bd2302426c728912910424abca08958125bd65e648782fd29e565de485890f05fa53cac06c90b05aa21642a8909b00f66032b8ec4cb2e3965d6233876523bd65ce9fd890aa14738b471a90a2b2e33e74a4c596f921e65bc891963b0bea17fcb058fa3120947fe58693ad23fd65be9739122b2db540437d942b25ae4be42a293ef288965ae7348620a0cb0b8c0fb9064b2d342f4ca25967ace631ca85bce33216d659625992e72bb9658e2ff8910a5632da49588904a5332c347b856b7a9362da448296b732bd51be9a49907161a3dc4c7d54e1b20e63ccb7494e0b27f527c78985b9327e58ec2fa85ff120a243ca378fb90212244417e9298b2c34eb4b58595f96e23b1aa10ccff1a0254744259420b2bb5b6c883595b8fea1d2c38f502b8ffe0b548154ed3897e3b4a835c90b0ec641aa769c8d71da56566ba09432b2af4eb48785955984647a2b5bd6c92d6e3dc2ca9d6e92ab2587c83193652e6631143a88c46a5635b24958595191ae4b32b8cd6c92e3163e65ad98f8b29f390c71f85a2a17f0f6c85f594daa224f42905c3cf05de482ab85c1d52e1564fec9f890d329a198cca75165920a0e0407683db25a24592ca7c67f328965362dc869b120a243c789949f21163ee28f4d8f13229603681c980cb27f243c34d85b91e2664fc4825637921e)))) (q (q (ReplayFast.packedGroup 6 0x243cc9c83af05da3ac416a869b070217fc80392e725f23cf48ab8eeb00f6080477091fd062652fa9b2cd3726c950be1399456a8d32e4caf589050cfa64d4487960512165fe416a8aa3269224345868f5b31d63b74b7498e719c23284687907318da31fcc929717289e5dfc58f8a8f0996130485e92f9249a51a4c6b9993327253ecb9a8c1b1a6e556c6438c2320c649b464c96f92a4250bab9acc1b121230bc89c9734ac0b19f44878381120a57acbfc869b326a5814a14986f02163a3ab02d5eb120a581448797c3121222e42ff92f727761544c218859255e662c9bd8fdd3182042c1a582ed29ee3e1c78b81d5271e567a9ddd3bb121e5f0c48492f72bd6241496d9605117217fc44982fd31c654cc2a8885933164dec7ee810b069664e4c3c959eaa6757ac48292db121e0bf41e788932f86242497b960507022434c9c8ee31dda553478b93912a66361c7c453bb9a6e243caf5890519e25f0c4849139183619f4c9a8ca11a1e581434d8c2f11720e048a38b672ff22e4c4868ce105da406c9dd8b0d1ed23dac92c948d15463d6cc7596f12ede3dc454784712f6260ac21487f9214665b4b6e8fc725f15236482867d326a32846878b9318d6242489c8c2f183624148a38b67161a3da47b592591eda49948318c7f293663ac76e96e92c3e5ccc9b293a52976523479595a2aedf2ad4559937301965dba96dd5eb120a19f4c9a8ca11a1e581448797c3185e242445c914716ce17fcbfc8b93324a513cbbf97af163e132c26290bd0ede506c929942925b6496460d8cf1330e44e437d998b31d62434670901b32722c3469b95d72a8a4934b7883dd11825b2474d9430a91b338463f8cf126ca52349fb9818a8632cbc59894312cf2164c2f790e52e113efe1768fbeabd72444125890f12220bf41e79048a6c74d8cb18583598465be2ca5c911262e430a7f7ccff1a024eac1a997009bcb527c21c8fb8a98343f4a5957a98872171abfcd7f9201e242abfcd7f92f5232845c990731a1e661ca608de51fde24047758d0f0966243c1c082ed1d62652cc4b903d201e60d4a80820118da1434af5890f270624242148eeb24a63daccc398eb24b6306c7b68c2f1d62118c839867f18fe4884bbb88951a6e3fb476e9952abd73fb44824fef920219fc2ff8463121a22d42a8862119be234c46a84b324a6243c63f90b7201e60d47f7885932d231b428691c9313257ac4848c2f11262244b278cf1227234dcae394e09bcb5fe448094d3201e2a34bfc890120525ea46508b93121e4e0c6f28b93151a494c7b597f9120240a458f998731d6496cbd4890f2706306c7b68b0d201e31b485b84291a1e08d4839945509660e042ff8ca10cfe31fc34d900725ce659497c97ab3262242461799392a0244e49328d3720c649a4ab68ce12a422a8c94c913b2dd2587cb998c87193254bca6f937f19ca521c87996f918463d5c9d695cb203d379648283db01da3794085994b2f6a0214b654de5a0e631fc63692531ed62c7ccc398eb24b6306c7b699072dd255648319269120a2c34926890f05da343c1c0903d2bba37944848c2f1a6e44e4b0f8aa32e665adc6438c2319325be4a9790f31e1e521cb225409921a21642c08583281555b6214867f0d9255b4cc48fa91e2a5ddaa60c9010cfe5fe42ff94c10966502471391f108c6243c96e9027120a40a49858f131f7250e46d880ed07b642dc80798350a1a50744878381120a0f6c88680ed096617fc96e823530e60db497190211bae4f92a0ec90d116a154442c96cb0c425f94ae695eaa8135fe4bd7890f07025ea42ff890109664c2c789867f204e24141ed910d17262a349299029163e661cc8396e925ba50e4c798d0f046a41cc6508c7f201e31b458694d3249a61cc1b7836d18364b8caac8aa32812418cb5b8c2f327249a4611961f1a6e5be495390f32839664e1b79872b32356a489254d3921a154445a867f10b24744c0a940aa3e324043ff91f0aadb1ffc16986fb2ad9657ecc3929932bd5b9646a96e4aff360dc48757a99202243c25f97a911ae17fcbfc904f29a64b6cb8b890522d2570c48457a9921e244417e83cf2f52242c11c9048a1a71b5486955bda75a572cade50b7920212cc71890b6a54f31fc953598fa1523eba953d2a72336321acc6cc7f24da49a4643907318d665528cdd2612336441ab45d0cd271a5a2abb7c1b52edd62cea8e9159123959063eb96d929115a2eb9c9556a91f323c6488e572fb2523aa00ccff1a0254749d5927d288621344259401054210bcb4596412435568e58f924cb02730bc48497413025533604182a129994ece18793b2a5eb4bd49c8580d8d365d42acbcf112b2d3f7e1718fdea97f0bcca5f524996e23dc4cbd96c8a38f092c1278f58ac0b1dc49fd54b3984a30e4a595381a2724e02a17d52f29be50bc8799604a9cf2dfca738b7c9c2736746cd93d0afb338ac71695aaa40738cc71a95aa9caf364c6ca93d09c8709e49a7583192160b5403d9457300d4d3e88e809f2a5949be4809977122249bc9a7890f30625eb42ff90bd0cfa093cc21890b05aa39c4448888500f6390c482869b1cae4b9c747945709f65654164827504e6480c1ac8f1729b560c685e9973122149be9a78901121e5eb493758d590b263529c1c2ed1b7565d64858f9932e963569bd8fdd06960bb4bde526fb2ee) (ReplayFast.packedGroup 6 0x5fe409a9314a22722f41c0968d07a203b442c86d72a024c5c10081ff1f52444c98a823f1f3a5d3496494112766534298ac551117a0e04b4683d110b21b5c7d183a931aa0c6c9579315302e65d2896c9112ff21dd4896535fa6be5f0cbfc8909120a57ac9af923310221a6c24988bd0bea3dcc33e8551255a12cc93784ff0dae216498d8e372fe2241434d88bd0bea4de4bfc57f19f7a540497d9182a46724444629232a6bf2414bfc890b26be5fc4bfb97a321054d7e48495eb120a5fe49af8f7312154d7e9af8435098a3b0a7b9c2fd2ff2241434d83812bd617d433e8f732a0208040ff8f630982408c97c91829ec719f434d85f523d5408e48492ab20453dce33e85f51e7a3dcc7b1959cabd757ac48290ef2fe25f0c48557f18d3607dc1c085f52ff25fc434d85f505fa5c74c4b57f19222231445a97f125ce3a94be495cd2962462abf8c9110996130426294b12fe143beaf589050bea5fe448484930d3643bc482869b121257ac2fa97f927e21bec37f92a92a020b5426584c12b3a3a44abe52a9a5ce3b0cc2c926f122240c4c4653f192124fc4482869b2ff2124c40885f5255212ccabc933109ba138cc2a8e730c7e24447c982fd047e4122954c909120a1a6cbfc8493102217d49378ec30cce198426292a9118a39cc95593432ea23ef42a494072b894aa6bfc8905121249bc76184cb2bd62444ace820103fe408a877c90b117a5a8495684b30996199c33084c524de43bc16b81ed2ff25a8445e84cb098a0b1495481ed30794aa6cc28910a1df43bc46292af3092577c95482fd0a9239449bd834b29ed43be48586d72ff22424408890509265efcb5088bd0d360e042fa891105fa43bca8086fb138650acc2c941325ae60f4c3b85492f82535416293611c6e4de474c8e0b1c2a3e6477386e123ee3f84a0888411da216d475f886b202e17c4707810d0252508ca6c50ef9222242c36b88bd120a1a6cbfc8909102217d4877855110b24de2956c90b117a1a6cbfc849310223b0cac5903f24de136c26e84e3255a59947cc90d2a7e3241434d97f909260e04af585f503da4fc426584c1098a3df4ace8e90a7e34b9c76193f124de65bc4888e732c9e58a4bfd8fac9d23090c48888c52fe34abcbf850ef8dae22f442c85510cfa24247d48e3721dd4de6482849305fa4de431f8e911f264604824920f261260f2877c8590aa219f448497f921de653ccbb842926b543be34d89091f7a392498d866721dd38de7198e36abd72414bfc97f705fa235cb3d56f998465be4639540d89921a6c9854ebf9d7e5f4a98dc4272635432604090c8a99710bc28690eea167244411f90b2a38b4fbc8d65605aef6451cc7d5445a7de5112bfcc90f2ff258148e2890b29965f24a0682ed2b9a57ac11a80ed07b60e04c03827304ee0cdc485890d00f6154445a82d501da0f6c8fc9857069a40e4a4983c1029e05247088184b00f242c16a9806a81b08d4a0692cb2239532eb0297f9121e533ca6592bf2b51532eaf59605121e0e048e2890b046a5fe416a94cb121a01ec7fc916912124bdc752820122ae4fbc2a888b507b65ef4a6792bf216a4b8495994a302ae3bb4c00949328163bc481c9857230222449cf54cbac0a243c1ed97bd2b5e57acbfc91c512160b5411a94cf07026294a65810b2b5265cc038942f0591532e48582d5046a411c81e831306224b2ca65827305913fe6bbf857d217a24342a888b5121603b41ed85ff1ff2502426098dd1f1e373c85c51c5ac0a243c1ed95eb11724714ae682ed121a1544c6a51c5ac0a243ca6783812bd65fe48e281ed1e7a65cc88c810727994716af591c530861544b02890f07b65f0c48488b90cfa533c1c091d131aa4abc77595a922ae3a94a8093851be54716b02890f299e5fe448691c5021256c28e2c90f2ff258141ed97bd121a0e04c39903d062a5e5a9d8c1a122193b7617683db03960d1caf358e787820ef448d4fd1a8363f429b2d30322615816af597f9121e24141c0867d2c0a242cc9a936525a24f34083986ea6cb4d9469b95eb2c0a242cbfc98e700f6154445a89050cfa64d448782d5046a41cc6368c7f10b23fe446a88d327c2242497b8edd2c0a242caf589050cfa64d411a97f9121e0b54c73807b10b21544758998928ae041c08595a9269e4c742d282772762050c8e24edd9dba132c2609595223a4abca0598312ac23bb413b9039256647140a494929dbb2e4c482914716ce2a8c9a48f6b24b2306c7b68c2f121244e4932906324d219f4c9a8ca119be54842a888b51a1e1a6c8039409091a646481f98eb1dba5ba4b9a8c87193254bca6f8cf126aa4726a8e91591e524722754cea9107d3fe62a888b5289e5dfc26090bd28125246b249872a6cb57ac482960512165fe416a823531ce01ec9b288930aa22164c189491121e0bf4af5960512165fe4c73807b120a19f4c9a823505aa66247fc810733024f149a75491aac240e4a485365a89e5dfc26084c5217a5ebc95799890d92615ac73d5eb120a19f4c9a890f2c0a242cbfc823515464d246508d0f20e631b45c98c7f121a0bb45868f5b31d6639c76e96e91b764f8460d97352ab2418c9b29605121657ac482867d326a08d4bfc890f28d224341768893079e64e49dd84cb2b024474776954d303601bca1795e4a7772434af596051216241433e82352ff2)) (q (ReplayFast.packedGroup 6 0x242cbd6890d121e39cc1c09805274d4c3eac28ea311ae19f49878904a8b71514ae2561ba0e649acb9192732c3559be93f966eae2f49acb91933ca7d32cc4b3c859327d14fae0fa93eaafb3320cbec96bca6bf2c347ad4ea392225eb4486890b047e0ebc7a3890ea7870a8c8104ed7a4f63b5a768cce526fa3b449e1928ba4fe4a2a871c4b9267141d69b3961aacf7406ca6f56a199ca3b42ac2d7ad121a243cac296a1070259ec81e81ff040256c2739d0bd1ce159eebd6890d2b0a5a8448782ed2ff20424083967b2f5a243448795852d4204240ff95b0acf75954798828522655a86bfc8905092617d4487890d12165f0c484881107020bb46dd96a130e640f4a8093852cf61d8c45c8e73118a5a649b556a1921a243c1768dbb120a1a6c2fa97c3121219f4bfc90bd2cf639c47bb88d52d414166617890922724992ac2d7ad121a243cac282ed2aa6243c0fb946728ea499aac2d7ad121a243cbfc958505da5954c529058a98f595482cc2852239561648795852ff2241482c88c50d365eb448694c71ce6242483a82d521c63a8cbd6890d121e64cc9af4ea3921e5fe42498811118a3a8cb8b977f26be160485e86e30ef21beca2d8e9f1e8a411c3dc917d319e15847a58ecf1d6e1e24400535f8cfa409c26097aeadf3306cb7c5057a4da320ca9092592c3749dca97927f2c6a59be8058d07268541664829075121e561416a97ad121a19f44889059047e1a6cb3791eaa0eb242448797ad121a5fe483a88d511a6586c82b97f92f5a243448782ed1b765a82b0dd7ad121a243cbfc90572c356356b9a926926ce4cf6a90952f2fa749dcb1a8ed7a4fe341c945cf1b26874424927561baff22424b0d8ef12f5a243448782ed20ea561416a89051ce61a6c462849321c64d0cc248ee70dc201ec1e194f7046a52541a591cb20720a8c8fb561b92125eb4486890f05da36ec83a88d311aa5fe4b0d90572d4149e63ca879926e94df69be9278a50b4df467c54dfa9be49e2768d4df19f14e1e6448c9aa4db321c9365259990e326a7b5cf6b24b13d767ae9258a4b73dac92d541ba836496a93fcd3724fd493e69b924e9cdf34e493f57dd9a72493a8bbcf1522ed6406a0f87e105914ed646b8910a0570b4c8154e179c2e4ed2720ce411205390e4b78e42a86b3654a1a4e379c5638da9b2d365120d560eac189109bab389c6ea565bacb6243aa3acd8d28e9386e70c8e1aafcb24ecbf253b187b24ec2ba6d74d121942ce8598906adcb5b94483559bab36241acc9d993121d4f5e9eb8902a417482c4885697ad2e242a70fce1f3201494692897dcac5b3674b16536fa6de243a6c7c2511b1d576e34f95daa71f389c9c757799c525de291fcf71247d64d6c9a8906ac9b593448158d1b1a2241ab65d6cb12096496c928906a8833dc4a2058cba17a632aa3fc2f328fd6176711985cb2b36564c094f71a9363dc282bc2ed314a5954142911cad435a8440887630bfe19f44828e73118a1a6c24990e331064d0c902864326d610bc213905723ba3ca442a93451cde50aab0dd7ad121a243c1c0961b01da4e9ab0dd7f92f5a2434b0d85ff121e0e0448288c50d36124cc2493a785aa08d49d34fe9a7de3fa2b3dc90d121e0bb4b3d561baf5a243c48682ed2cf541d64888909121e5eb448697f905aa08fc83a961b2b0a416440883dd298e241434d97f9312a2444487867d2cde4c84973917530b216049c38f451da24a1494588dd10da236476b97d2acdf2444b37820103fe5b4aa65c69b0966532a9c3d38726795eb6bd6890ea3f3418c9355835983660d2c47c1d52ca95eb6bd6988f23f22444ae698d526bd47e617e97acb11f242c16a97ad2b9a5fe41c082fd06020bb4be495851222623c45a96ef23f207dca4b82c702124134a959629085619f49c4855130ae169493786c91d7a4be2c74d2f731d147e6bfc890910225eb417e89112b9a242cac288b52dde234c46a988f2f920bb418082ff26be03b41c0867d0aa2615c42c91f920721b24c7b88590aa219f448582d504024acc7bf8eeb3022534cc23842b325163de9319497048604249f998f720ce22fc9c4926f1f3a1c2c2d28ebd308d3e764848f9d0d9221642a8867d0e9e1c5486887130c42611c817845f26b53af633386631f354e2681894d29f3b24244088f9d271207543d98ebd066e5efc7948e7cacdf1324b3750b391aa1a8c8f551d1921220447f057ada6be5eb4bfc96a10cfa15448e890b307025fe4b5088bd0cfa15448e8968d1f660c6c1a5831726f64abcb9f96669f670e047d981d52ff25f0c48488110dae5a8445e867d0aa2474442c990521365874957926f1fc24c54b05983d2246444a98ad315262e3e8a859c911255e6352b9fd60b208d4c5e98b979e9c935714724973eaf5b4d7c1c097ad2166242c11a97f9121601ec16a94573312041c8968e42a167242c85982d5047e0f4489492c1063e6602bd6c90b07020b549af807b2f5a242cc8295852a0207dc11a89112ff2242495588110702651497c9031091e130493784fd0cc63fe2ca2d7f91212204445a85510cfa6514937951309125efc731996aaa2719f442c85510b4a3924bfc8909102222d47de95130e264bbabd6d7ad1d49641611f9904ae9b1b5442691809f3b242440891d6b1ab5fe43b18551117a63dcc6a531590b219f42a88e4923a2) (q (ReplayFast.packedGroup 6 0xbb46878c1b151a494c5a9905724ea2c34a4d939d24be2d6c48089070d06242c1e18c6d09663ebca2a901b227233845c99029242e5ba458f8ca12ab2493483197611b86409c4828b69210203b4b12949916e25a34caa91cd211a217cc9888552f4a43dc8d990bd1d0e4b740fb92b325a65ed4351963b185e60d455197e9219231cc972937ca39b2434b378907120210a448591cd304d5d86487890b121a08d4758976132623a1cad48f130d3601cc482922701da0f6c6e25761921641cc486890f2ec231fc6878683085231b4259901b304e54040fb973526ce54bc7688c8318e660d478492e525724eb48159802b04f243c1c082ed0d063a94bd58e870b4a1a6c7e498269b87241c46988d518da306c9298b5320ae49d4586949b273a497c486966f1f5e2e4cb74955920c624048148b1f249a485c650890f05da343c5ad890b078612cc80d8dc303ee07fc10097352a564234c98885521ee46cc85e8e872b524b4c789869b2fd224145b4908101da526485a8b7121925a3497298351d7a38caa95cdc3239b2a349298b5324ea2c34a4d939d121a59bc7d7890717265ba4636890f120207dcb9a8c2f040207fca808c1b20ae497caac9063242e32848148b1f1a1e242c1e1945520365d8483991cd2a5642d47f68edd154601cc9de973f2912584cca68df91c6554ae480890f040207fc0fb8c6d1836494c5a9905724ea2c34a4d939d24be241c5c996e92ab2418c8148b1f249a343c5ad8b6716e25a34a954e3398e64a54b918f491da1370e486966f120e2404487838105da1a0c214890b28263a94bd58e870b4a1a6c7e49827920a03b408483c31d620f6cad490b5304e370c6e2815d1e2660ea768cce11da22432c90d73f2a222d4c586949b16b664847199956a6fb49549be4e339c6656f2bb0ceb1321a361cbb050f1961a2a3448091ff21e1655e5a98a8d161a526c5ad89012e7e655cc9051e5a3ca58c2c82c4b332095bee28696fab20b1a6cb3f5217a5ee12cc46b904f2b854a063bf985e9b9b10bc6e655e1920212cc34192f72bc240249404e87a17a5ec29d3cc6d18e624449d3971711ae3282c70c9010ff24fbcc708e870b4e1b3c90b53a798da31cc935890b274e3b4c650961ab28f24042149946a7d75cfcc1a4f7b920a0f6c9764faf920e3ebcb3789092f86243a864c90521923b927d7cfaf2cde242402196ed121d46c648795a93325560e551973e9f5f2434b37890912163ebc4889583121d3ebe480890d2cde24244858faf1f6638244824faf9202243485489092cde243c1768fb31f5e2412be7cd9d2f9e46c2796c909071601140fc8f2c9f6b3ed44825583af0a0bbca3382ef2b063dec9f55667acf25bf2b9fcb53161a526c5ad94411ebe5a327d9d5dd217a241c34d97b0a4431dec9104f9d9f3a581ab46d60728c62d4cc90960731034e64ade5803921608d41e1980331023b92897c60b225d5f1e40587752f8d5cf661896b3275e5cf2a94cc831cae5af28e6c90b239a01e41508235207254a28e6c90b078601e4150823523995f2e7bf97cab20724145b490813206572282bd27524b54a9619b897b06694df6b918f4926f941d68cd9075254a415aca6cc1b184630e4ca6505385a6414a817d0391e2a1e648e6594dae4e5b6cca69488aaef240425d9576a74f31fc63992a7274d3ed63078fb4a1a32d4cb4d8e131cae4f44b1f90d0a8675ccca198e131cae58fcb035903963a640c4814ebd951a24045518ebca6fb49ac830952126f94346a8890fab2372a34c8d89009f3b41cc7ce890ab2472d4c9d293f732463e76a7395672975534e93094d2b23f5decc8f8f74b30b22cccc25929a26e5a2c4319212b1674724c5988072f05640e586916132053d167a28c72a9a731fc953926d267951267e49448a74f320c9d355058ed65412c08d2af2ce14df6672937cb1ef4514b8b57579f325d5aa23cce5250a615c93f8f1b288e493aaf1c6d710b2578ab37c90f2cde60daad0c80d0dfa568275ed45521f549be66f933ca0f7339c942907aacdf240c8148900a5174184c8e96ff19be406c76b591d99ca4a14c2b991d2515386e9a88e1aa6fb4a149be966ea70330bc9c08908b0af33c493d538985fa53ca83dccf120f543c68788f6ea93308fca4c50539216090482951aba3564802a95cc6d306a31cc60d8c23185e587cb9a8ce1121654ac678890d2036338448589091da63284839990d2e2d54ae63f998d254e41ccc86952a9da349ac83095211da154ae64192731e925f4a75bd0732e2d3b3e9299508a43b24443be921cabbf244446295dea8f363b4a3c52f5a5ea3b829a1ccf5201634249a14f4b98d65cd283acc7f20e641d2be9ccf1121a338480d97d2ab0b5d04ac258cf80f64ea2823c1f91e613d16a5998349d3f308ccc692a7267941d69349074a74f3d2493997d2a6274e84684547d81c60d4c7ec4ea3a09a203488e507ba4f641eab8dc27923955e8e77b953eaf5b3ca47735731961a526a8f2d6c323ca645aaf8d51d22b2472448e8695207d3e561c08f952be1498689c9260ab0b44e4bb5591d99e2341c6848cff1a024eac67a835332394c3e98795852e622422ac2d30f2b0a5eb4c6c8910af5b5eb44869585261e243cb1c890531b20bd4bd1907703fe080415e971aa0eb548483a530fa61e03b475185ff2b0a235c33e947d2626) (ReplayFast.packedGroup 6 0x556476b89092f8631b4831890b20e649a411a8c312c3e0b8c0fb8b5b12021a0c6508eab1222646c259967926ce5c9c30598c71f6642cc68788d319be588c8e48cf126795c9e76b8903120e588448497c3121608d4b0c89049daf3aac48089071a1e515458f991b1546588463f8a8d24a6240cb9898eb24b6306c5c98f6d2ff22d4c9ce96e92ab2578c6369063121641cc9348ca1161a6484611995526ce3b5c48095e3121641ccb108c7f18da306c5c98a8d24a6240c58f973131d6241cbfc8b53273a5ba4551991b324265549b38c23161a3aac48897271a1e515492d8f6d2ab2418c9348ca11f66337c67891089daf60d4b008ed6ae4f2404a2a8aa32c4231fc546925312065cc4c75925b18362e4c7b689072ff22d4c9ce96e92ab2578c6369063121641cc9348b5b194224145b4908116e2645cb03963118466554b9393672c0254bc7879293046a5862949cdf925264a5c687907aac330b8c481838903ee45a4a6781d301da0f6c1809619066e042402290792dc640b28bbd5012b2958865469253163e5cc4c75925b18362e4c7b688591202241c34184291d562444551991b28aa12ccb34913b2dd25564b108909185e44e4af18ff125ee2044b0f890b18da4024bb5973320e608d46879177118a1a6c24994cb320a3b0c80394430b024be48189221206e403480886d1265254fc4188f0919e2337c6119835274d45deb108b1f19422da448289011d56244448389091a1e44e454692532e6263ac92d8c1b17263db4a2a8aa3323659a489d96e92ab230bcb0f976b2bc6242c636973320e65a5c8408b5332425cbcc1a963118e637e494a8cf125154ca6485881112223b8c7fd848f265245dc8c587b9218a0a8c81791cb0ffe4032945d8472cfa54bc787928aac432a349298903163e5cc4c75925b18362e4c7b6890128aa2a8cc8d966922765ba4aac89072f8631b4831890b046a41cc171838903ee12cc3418ca11d56244458699693242308ccaa96210c162314c63869b092642cc6878fb311a6401cc488cdf2c4616042c1987b23923fecae6918b115a546cb28972718e633c4b8b5621951a494c4818b1f2e6263ac92d8c1b17263db448094551546646cb34913b2dd2556448397c318da418c4858eab32d26484caa967d18462d4c5868ca1120a2da4b1090812e5e31ccb1898472a5e3c3cc2789011d56244448384b31fe24bdc8048d0f0d0642cc48197c318da2e4ccb48c1b28aa2c345518b1f32366484611962118e6241454692532e6263acb34913b2dd2655492d8f6d2ab2418c48590731942382407683db217d613e618975d252a613ccb497c310b210a465089111a1e647448581f7304d647666f991ca17f2404259868319e242fc7d28cdf2e2e34049d5927d109a44f4aae8693284165a63418911116a1544cb4988b20625774a045949ac4a6522871d0e331195a5e818988ca1d7216436490eaae57272c8be5943847a54c2b3cd9552e663c2470992032cf1452e48588b322953b5ea978f0f19e23b5c80d8cdf221354bc7878c7f267a58d4822927b2ca249fcb9391091e35391648587f90ec622cc36b907f266e39147cc545b83a636ca989d52f1e1e3b5eb7f8ed6a213493c88496012625393648888b30ec61eac83f567585c659d2800c9050ef240047fd4fa583a60e2c19b4f659202242c7b284710ff23e92983d2f9260e3b8a8f7c9010cfe242c7b284710ff2531445c91ef28f63934a2d588d9fe26232b21c5ff0cfe12cc81896429d57092c1e7890f05fa3aac48099432e560f3c487824b317e5a5a755d39b12193fae484890118e6578c6364f6592161fe48355697921611c4b4b572b84964174487506d98fe41cc8364ed9a036337a9dcd3b90eaa450ac27d295309d611e8399722acfb41cc93556979216638cb4b4e459c5e3914b3e4fdb90b240347ed86c9308d6206a319880aaef240434195232bc655dc76c8908b287243cca182fd2e5555de42c8901085255dc7b28feab287370c42c89010852241c34199431216638caf186d70ff222ccb5389090e363aac48797c3120615f4a855943921e0bf4a79575d961a306c881969b25724eb4bae52ed9b264bb2c5ecb53161a2d9c7b78905317a59428d8c8d7283255ea976c9051b364bb44a28de6a1e358c48f28ef721e1412e1ed90e101da664c82591b0ae5f2a345519916ac4324148408b6916a62a344808aa32c423dbcb979942a7630e1c9d85691920212cc3419690a1bf24043f690df2a09650e5a996db3286384c9019666a1bf240448384b30c2a437c8f54dc3921a370c176890e9b8759bc7d78dbb12195d866dd82ed121d597eb2894b2a0a7242c0db9052a0973a1c04281332c19409e48682ed2939534e61294b329a547965a9890516d242048f25921951a64827d7cfaf2cde2434813890712220bbc825890b1d12423448783812f0a46b4084965ea04f409c8408faf120e5d84c6c8ca1120251544869139183659bc546925316a6415c93a8b0d1d12370c487949b211a2da4c508cf105da0e04be1962516b6343c8ab925f185e2dc4c7d810924ca587c5c9976b2c0e2a8cc1a8f6f24c258c46fc8c75121a406c670997131ee3a7a813cfaf120e5d84486966f120a370e34d89011d12243c84682ed07023a1c8ab5775aeea2412887d7e5221d554eaa997b8aec359bc4878381121a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e74b74961f2ed612cca2a8aa31b8652046508c7f121631b411a907328025ccc934936726264facb00598db28e306c6178b9324a62d4c93a9731273a5ba4b0f94ab16b62da45b889052102581c6119835254e44e482b8f6d24ca5daccc68ca12a5e3c3c48094551b865cbcb188df91c7e343c83d95e32c5d651e4809837328e240448398371d564e2c81494ab1726494c5a992752e624e74b748b5b1d56426cc4c8133026205bca6797b8b1332d9c5b8890128aa5cbcb598c1b20ae3db4aac8c2331e250dc48398991b864564af18c1b331a1a6c678983718fe242c636907332aa4d9c743926eb28f40a4481509ba95660dc4808907096607dc1bf81d31b863aac48281330262533cb2a95a92b9a58a4814969f31325864bdc824f046a3c4cb53909aafef1b5c45994bcac5f31fcb1754ab9d5652ac48397f71202651c48286992c7612fcc875947920252ac4838eab026a2444b1d99472fee4d4c3f188d70e0612fc9b2848f208652b2ca3ceab1b86241ca55813512022444b1d88d70eea5cac25f87ef0f621fa2bfbd7f71d56651c48489011206241cb1d8dc3295604e409d890f0fde569496695a92f861f9c995890aafef651c484890f1206241ca558dc31d565fdc48283db026604c407694151e5a3b82ca3c9031202241ca558ed31222243c17e8eab027604e437e8381120212fc3f795a5261242f4a098683328d52ae75594ab12025ecc09a8905120e1a64b1d84b3321d5e462ad9084af67243c481838129560bf47559309026a241409d89071b862404b2d92d730f63bbc9f786832f66151ca41869b2f214e2e9848135120a1a0c97d84b30d365e42a55c90129564e2c484972918362e4c5a98907271659bc5469253163e5cc45ad8c2f24ea4e74b74961f120224246e195e318da2c34926967912162444a55890f1d5644e482b8f6d24ca5dac551945509661a6c74399211d8660d4a4f838118e64c94ae198bd1bf14e2e480938b29563aacb1d89070d3212ccc87538b9206241c48094ab121e5f0c485938b03ee0e2c4888eab0d365ec479e8f2d20ca3724aa0538b9202370c48394ab0852216448784b31d861cbc39c98990e3d52aea55891120522402a55c9011b8652ac484938b29562424482908116d22e4c5a98dc315462404a2a8c1b151a494cb988b5b16e2581c61199172c6250b47f58df924ea6284b7498f1220a415c7b69559286e578cae1538babc6242aae1cca11a1e33c4ae154ab921e2404a55890112224e2c76a8c6ca957244476a890aa71733c46878c1b172624148408b6916a62a349298b1f2e622d6c5b8960718462a8c4809455322e58c4a168c73271630c493a98a12dd263c488290571eda5564a1b8ca11b865d74839928a9bb73cb4aa0538b921e370c7558905026204cc9c589031202241c6ed97c32b52242cca1842910b240e4a55900c9bb7240c1c48eab120a04c4099938b120e58a46ed8e8918d9376e7558905026204cc9c589030712376c65095dd19be2a349298b5320ae306c5c98f6d24ea6284b74955921022da4b988b5b16e2581c61198f1286e2a8c4809455322e58c488289111b865734b14890709660bfcbdc8f131c8a204499896872886343ca168c7319e23adab95c9112e564612995c90f328640e49954f49a0e63d22755ceab121d570e636907325153aae75589072b86588487589012a6a2442875c901120e5884755891121d63ebcae1890d120a5a7c48488d72bb65682875c9011d56244448395c32c4243ac8d8582599be58d2ae1c903120e570c755962112022444bfc88d720625f1c71492f93049570eae189071d565884480891111ae631aae1cdc31202241cb1084bf0fde3aac488868310b2570c48396211b8655dc485890121d62414755891127ae3742ae1c9090dfa651c2c085832b85374611a9618a7af21644808683120624140768381097e235c3f78775101657d4382900932a263741ed93d7300a46746e880451be23bdc70097933216550285bd6c9216e54fab10d621121a3aac6508ce11f5e36fcb3489071202242485b901f1a1e242489c8c2f18362a349298ecf31d6496c551890128aa64b489d925f24ca240cb948c7f163a2c348b0900f2d8e242c6368cf12c0a41cc831901b31a9407e259869b122217fcbfc92e7118a3b0c2499031299610d433f842932626054771901f0c7e39fc31d5669920a2da44809455151a2a8c9af966916e236fc4849139185e306c7e8947924be4994b108faf28de587cbb5900f18da5cd4755890d19c2242c650901b1a1e2e4c763983518e633c475b4dbf92023aac4839621121a3ebc6df91af1222240c259867f0bfe566a8d7c4b3122217fc34d92e72bb936feb1089052d3e2432cc7c90301da0bb41c481f705c63824cc78043205a36fc8db91af1e264b9a8acc901096664148ac951d28865bec8f68807102647d284dc90b0dae22cc3fc909b23264cdcab4871b301e10947738eb52296436471e84e5200d49be6878ca12bba49ba7c5d27d28860a842868f8aa90322bc42b9480a80333fc68093ab2802213440993f4a50b3394942985724fe33c49a157279c7e511a945d2952515646e488957f33093b5e48888b331b55886b1089011d5640a4488575792161d8c4599756ac43588463f925312062c7cb9898eb24b6306c5c98f6d120e5fe45a9939d2dd2) (ReplayFast.packedGroup 6 0x590e48084b30d3e643abd7d0bd25f2632cb14910aaaa32444aa897aeaa7b2404c9b89112ff2241c90e8903120a3aac48780ed05a607b4818824f0ef20b3497c97b507b60a24b65521daff2241c48885ff1d5624043ba88d7243a54f4b21908b2c9e240ac9bc901120e12cc48885ff2ff23aac34d890f326e2404bfc89070d3624444629031096619fc2ff88b529a64be48ba5937921a3cdc1b789092e5264dc48154d392221de44109066a54f17346e65437951a2a8cb9f5943835a650ac84c5cb0b9e6422bfcd7f9120240a448851e99b323654071993ca983530463957f9951a494c4818b1f2e6263ac48397f916a64e746e18c7f19e224447558901154651548f4943711ae243c687984119420e040f68909185e5d8466f8b0d1726427cb74973f2ab65614ba092a7151a494cb9898eb2ff22d4c9ce8b932dd23aacc208c2f12025154551973f2e82427caad95852d22337c4848d0f1b86244434d9683320a5ec474392f92886632cb14910b29a616445989488a54f24145b490812e5e58c461294b329a64a9c8cd90452a5e49b49c08f0f2e4d50de481890712223aac48094371daa412c4824ed58966513c4885437a3d2240448894371daa243aa1bca8d24a6240cb9898eb120e5fe45a9939d17265ba4480945515465cfc48898c7120a42045b4972f2c623094c78909f2ab650dc34184b3209e47a4b488cdf1b8633c47558909185e437ca598ca11a1e41d4c159442a3d32404a2a8b1f15462a3492989032e6263ac48397f916a64e746e18c7f19e22444755890b18da47a446b97ef1a1e3284617976119be2e4c586909f2dd25cfcaad981320c649b4cb49447267a5804822965ea3d3240448891e91d56631c482890f12060bb4b12890b25a2414cad48f94a3d3242c8398c7f18da2a34481890128aa241cbfc92532e622d4c5518b932e7e63ac84f939d2dd2556c83192691a1e243c66f8911318e24145b490812e5e58c461291e932d249cc6e889011222242c6368c7f1d56242461794b318e641b49429601242e3282838d04527015126776944925e156164848c2f2b093aae7559071026a243c4839619302a589c8d7890307022404c0a90712c323aac176854b288a07fc10090b4a88b4664c3d9444a35f46bc48489012c32241c87f89112d2e2432c0ad0711d5604d4480981520522442c0ac90121fe241c48896190cfe60544858f650ec612e4aff86c723dd6056480890f120646bc48490ff120e2444b0c9697121a0bb4c0a9031201d605648789011d5658648d78909120e43fc83889112d2e2434176890307026054bd2820103fe42d2c0ac90f120258648d78909120e43fc4889697121a0bb448183811202241cb0c98150852243c838867f235e24247558149028e04cc09892b3207a5eac96b81092b523dfc77781b12fb6520cc7091fca01f5404a1592d727de6052838d61920e2403c48551efa5f247ba838c90f120a24048d7890921fe5ca483882fd21c608e41e79048a1c7240487f8907235e24247559071073a586448289030702438cc9993392906605498497a4a6730e041ce867f2c764ce497c9175327e4c1cc0a93092825438e4809619235e2424483890521fe438c4865071920a43fc4809619120e3aacb1d891120e2242cb0e87f908e2577ca62957f11724ff4ae6947b1cf639d4a228149028a474a838c901120a46bc48490ff2e5241c48d78909227230bc60d9619120a451c9298b671ed62c7cb9898eb21ae497c9328b932dd2587cbb58901120e244487f90e319c22c349268ed319424c9cb728d0f18da5cd4b3e95212626234c85b94fb306a31ccc23952f2fa541c648084b3120d42de48290ff120e5864755963b12025b2485b8b2f166241c482a869b0c865dd2989c9011222631c48250ffac32241cbfc8903120215f4755963b21fd487648888d72439511ea978f0f288e3b6498951afa35e403cb0c507598fe41d28d7d1af121d4b6625992d8a35f2404b0c89070cfe3aacb1d84b3314646bc485988b05ea3aac48194671d66577409f94eaabbb2404b0c8903120e3aacb1d84b331165774973869b1209622e48691af12025864c4590bd210565a663f907326cd46be8d78901205224428d7c901235e58644839969121a242c755963b0966663a8d7c9031202241ccb4890d2c3246bc4825969b2d2240c48098672c3165a648389012c3265a4bfc5619921e60dcb0c89092956241c46b89010fde370c9408fdaac332404b0c94ab120e235c755963b26215866487961912062404a5589071d5658ecca888d7071207dc75298c712063aac48281331bb5586648094ab0fde370c48388d725023f6e214868325ee3f6acc6ca8d12022a8ca2a8f6eae5f2404a2a972ea957243ca55998d121260dc76a8900a9572404c1b90291202241c25994ab121608d4cc696ed293e24241bf81d305c6370c75589032c3224145b3869b27fe3e2cb9e813905fa0f3c9168de91ef15cf660d8c3117262a349298b5324ea5cc49ce96e92c3e52ac5ad8b7115462404a2a99172d66308cb9e92a718da415c7b6955920c631fccaa926d194233c4b008d0f262566366788907331a1a6cb3798371d56240483b89011b86578cca35077a6123a1c83b59479a1e241ccc6869b1202641489c8a8d24a62d4c82b8c1b17263db4ca38c2f24ca49d4a5598372e62)) (q (ReplayFast.packedGroup 6 0x1a6cb6692f922e9506eb81941aa8ab63b4a0d57efae6263b2c7fd91931d95f3e06d8d991b2a42a4be74ec7ae323b1cc7f96b2aee712ccbb955f19c26395cb1f51078ec6467c9b54f49a52a611c7a45145a6ce611c8a29106ac9f54bc9b392593246593abc3cb69120a42047b54f13921244e49345891985e2424b609890b2cf3cfccb3566da2765764b364e17b13a1f64b404f45985e3d12bfcd7f9306e243abfcd7f91c2e241409a890f05fa3aac48081ed205264bc4818f132fca5e1ab27cf3f32ce320ac48d13932b9663689c96dab08344e4b5e510798da5af270bce17120e1a6cbfc8eab1202243c0f6992fb25e241a70bd837121d5e46b8c991eaa2b5454bc84e19ac622d9cc8b57cf9b2a3664be74e1d9c3a386470b512f920e235c89754759b0e51d2bcecd092f3949b6683979cb1e33094c784e6f9a1e39ba93fcd0f24fd44066879100aed75dac936566dacda49b2831d06324d949a6bb59268a4d75dac935513bacda49aa7b8cf7122755b26b64913aace759cc8835543ace631d2b6dd6db18e950d646b82c2a207440c9c0586fb0de243acc2d985122136766ce9434a81b50344834dd59c5237527a8cf511211387e7118e1e9b1f362c6c757799c4a5de296cd25d20b1370e84f9058ac872c34a205791af223b8abfcccf11d56240448897f9120e590c6e192d911ae23544698ca11a1e550c481976119be2c342599841331a231434d84931d0e6244b278ed718da57c44838eab12224b64bf79840abe3242476195f1086a30bc48084b328aa2a8c3418a8d24a62d4c93a8b1f2e624e746e189111d562e4c8039437213e5ba42c0955b2b0a65647fd8eb720ce31cc45694b32a365222cc6cb93151a241c96c8eab1222235c48781ed2a86240c586964316a62a8c4809455288224148408b69331a57249298b1f2e622d6c93a939d31f65d5c61797412ff22424408905724ba556cac280ed30820b4c259976119be0e046878ca11b8633c48788c252966466c1ed8235059a0a2414296cb29b60cdc78995cd26624a2c488969128225fda945d07318da31cc94590712e2d5d5ec20890712224b64bf78eaab083240448384b32a86240cb218dc32ff2242cc2089092eae3b0c21a991aaeaf5fe475595431206241c48892d91216610461788d72d22590c6358a8d161a2d4c551890128aa51049299275163e5cc49ce8b5b2ec2337c6878ca120ae33c44828b6931f64204cc6925d20b2572483198131726242c8a28905210231ac6e189111d56240487894b318e65c5c9d59756aa87241c48892d9120212cc34f89b9321d4b6696c89112c86370c48588b32ff2241c3b1954328ee240c48084b31d56243c0f6917f25ba244441095cd12062414b1d861525f25ed488752dda5ba41028bfc9112c86370c96c890b11665fe4483876328ee240c48797c3121245ec309861523c151debfc8901120e12cc34f947712224b6448587632c86370c459917f10421a0c2be96eb2af545febfc92d92c86370c4808911121622cc3b1917f0dae1fe472656eb92165bac20e85c91f324aec7b352d9a5b2243a878ca8d161a49345b48b5321e14b66b218b5325b22a34929973116b649d49ce8c2f1d56415c6e189072ff224045519455161a3a74a20890516d263ec840972f24ba4164ae495852e822e4cb188c252966466c8278901120e12cc48897f925b224243ba943ea09f32846878901120e12cc488904f2ff2590c6e18e9d120a1a0c96c8909102259bc6788eab29023fc497b91e12bc240242478c6d1ce663748598c733326379466f8e932c3547867f891e0a5b34b64480902912214b66483891125b246a4b218dc3120e5fe448889010c165fd4c5c877925f21a6ca8151a9920a3aac481962506de0bb41bf81ed12025f0c8d490532f6a554a96cc903120e244466f92d92c76182c30a86132f86343cc499915260a244448392d90c163aac48289032f86624c7045915ac862d4c929973116b649d49ce98fb20ae49745b48b71120a4204b9795c92ab631b48318901120e370cbfc8cf112223aacbda8b9325f258c461298f1322a5d6463992891b325b9cb0d97c719414a2675589051c130b4c7049288aeb33fc4bac589392063aac0f682250086650e171902ca5b3241c48197c312021a0c75596431b865fe47398e9d25b22414ca1890301da624c02290b506fe60141699897224a593caa08f7f2dde01cc86291fd0366432484b8deb02bd3a7648897f531721de474e5643920e24442ff9643326e24347559761120564dec9b890512022444bfc9031120e19fc2ff8eab116a243c90e81ed2c86240ca298901326e2444bfc8907243a3aac48781ed116a40c433f85ff12060e042a897612a7a11c47c897af2f6a240c48292d12cee4594c10964aa2cb4594481553d920e4874755891112062404bfc9031326e243c1c0953d2aa25d84546945515464d7c929990717265ba44828b1f16d2657c58680ed05a607b4636989b1d564874ab7589b921230bcc09989b2ff22044546890128aa2a8c9af9253326e641cb7498f32ab6418c66f8eab120e243c90e81ed1942343c5b48905096633c44888663217a632cb4393312c52510cbfd8eb72a7e5302c4dd7b507b608d4b6582890599514e1c0890b08e215447c897612f5e5ed4a67964b28a642d409997e505120a04084989b2235) (q (ReplayFast.packedGroup 6 0x56ccc2e9256a34b218c486834b2f5210e475357a985da53dc78b97a89b1f44e4b20890f120e1a645c991c71186230446289b707ba6494a86930b0afa1a1433c8b530d06132c834925324ea363c21c9765273a5ba48d286c70d9e495c2ad9223121a33845478ca11726241cbfc97c3185e50a460d961f2b05488eb268ea7289a5eb4ae0922327914696483890d2ff2338434c930b09963284a1491a4a447201c911575ba4a649d49ce8dc32dd210e48b08b1d1d4e3934b1596d5a9163b1a8dac90d078606dc8da96d4a34b2e4cc928b53120e54343418a8f24a649d4bb2939d2dd21a6498584c1087215f489c8c1b26ea1beca15855b234a241cbe187372eb54696617961f2b0651347eb859d2019560e9298b5324ea496c7b6926505da406c63f97f919e247a474d968926e649a4a90927724fe3c6c927926d2c6a54bc9b3995d2b064eba6c7d1c7136e56ccc2e9580ac83241c2be9640b0f73d5c732d30f163959064838699136e48a2a53c1cb1d360d1ca5353d585da4f94bcc93d4a41b59347d5857d0d3210e4ac08ea70d8e4f049ba97ad279248348725137985e306cb818b93276e4e74b749757275e493476352ddad164b7489b4e4d921631acc9498132f2a3932c77d8ef18d6242c63f93af32ba5dac7f496bd2a5e320c9c38f0f29665a6c8308c8f19224fdcb458b312c81443ea138c1aa38f5fe48e38903120e221c88795011cca24244db83dd0dfa1bec48782fd0702616496b987b020e0424b7b949724ae242c72896172da64db41898d8ea38f221c43d888b238e443ca808e6512122234bfc89b707ba241c34c86fd0dfe1bec48782fd2266413421c980d1dda4b3c2c3855b234a56548c198ad1f92187c48595551d4a39442cc966b289a5c7c084811125e9443e483910f0996221ca27510fa21e222cbfc83dd10b2243cc5f890b0dae61b444389b7281961b6a14986d120e242c8c88e651212221c43d888b118623044db83dd0e961d34834921f2b821a3c8c192fb2612585c7ee93370b2255a49f18ef8b0db4d149ba92b51ffa4c24b0b8fdd0b421654c3658bf910e243c17e97f9136e53cc09d8139281a606a887d7f9221e242c11c8887136e0f7448798bf027604e4a06981aa21f243c732890d3266221c43d888b238e241c48497f9136e0f748c8961702764c2497d910f120e3994c6c8908a21f50a4162941f30da495c33c906926ea40e46c7965b120610e42ad91a50b3251326decdbd221d399673289b7110e5032847cdef211d3996bfc8e65121d518672a9152ab7b4c3c5a9890f1e022e4cb038ec7268e2cbc59895192b7a2d9c0948d9b00ea020c9d8909728c2645c5a996071d8e4d1c5978b312a3256f45b3812907b6518470d891aa16701ec0cd83c102c143c609590f0a61f4c3c483543f921210e44828ec3098a204434f943f1f6a5d4274ed6351d3939ce5868f692a12240c8b08b1d1726493495855e1a03649b282ecdf9331952064878907290217fcb1d824b20b95206483930f1206241c34f84c9264159beae2901d0faa642296ecf3310c64b72a1fc9091fe264cc4865673ad825a72b23d9592c8e5ccab4ed95d2d3a59ca94fcb1d253e240a827c907261e240c34f8e8f28515cbe7e5934ca2ab65a47f452bbadfe4aea880d10122a93a7683092bba4da4e848808d0322ab455478d4e4daa425bae9b392772a5e49fcb1a98fb1e353fa69d78c7f1fd14106483930f120615f433e8e8f0589443e6d78220a08f5b04cb3969d2d794fe6127876b27f14d2e9a590471ff95ed68ea922b0e494b76b458559242610c484953fb9f32146c88a5875869261d28b1c90d0dae458cc21885925ee20849fd96529c6f154433e8e36a2ff540437e8ffca8ef4ebcbabc90922725e54b9a93672ead442e48688212215594e95796531dc5646e9e593bf0c415c5eafe93d3253941c6487836b06f24662abac42b28d53d264858c6d2d7a3d22bd6d3e32f5954a6a9496069fd33fa47169258a70f31ac4859295270e54bc938957529655fde48193c91dce3a147995691892623149b5529f961a4a7a7b0c9030b9a3d82a94cb672d61496663f8c6b12164d9c92c952920a15e76bce8cf12741529ea538f32aaaf240c9d294bb2126555c6ca84311e663f2c78b93e49fd331accaa93af2fb331ac485936724b25f648494f25ae6e3b1a837c90d0afa41bc79284270b9a036c2d383491fd15d2e406974aa517029c85c512b86fe44aaa57c427295d4cc648186a727b5466e48184390e9e109c2e6938523ba57f49e991ad09ee0cd485e93d4b22f030c90a524998fe41ccb5a5941a74a49f2b07c90b0ed639447f2960eae475c8cca09386b2f7522ccbd596195462c347ad9961249147fe5518b0d2e6e47fccbd524995463d6c924597b95465b0ccbd9916a50f4a1c29650f182463b92baacc6b2eaa242a805d07318fe6574cb4952f1e1e5af48055825b04a49b2789cc2f2e823c4ab5fd92326c65afab27d95520c6548493b927f1e36493c936964f2c69415eb5e93639c26480caf89362aeaf54bcb5e9756aaf7235cabd500b99064184a594eb7adfe49ec93f8eb720155d5e64190611e1e52cac7dd26d249d572692799692b0952ceb7f927b24fe3c6c75bd24f1db349b4bce8ed9274162eeb0398bb1d8d5616a979437ac6a49b2baad36724b2648cbaa56cd8d06) (ReplayFast.packedGroup 6 0x241cbfc88c311824bdc6c794711ffa507c91b915323b65ff4ae086611d753bf63f990e5203a218c7538efd0b8e2114c3c5137920e471c4db857d226e3bd4ad98e1910b256cc48389b72a1a19e46d390692aaa15f4bfc96412dee1a64a81930b1b2a243c1ee807b05aa47649e3911d237e413494684c124ae363c957942b0d92404c3908ea1042642eca494e199216617492b4ef597264ae458693b71ed263ac89b992516a64e74b7489b7120e15f4a8686792ff25904b7b890f07ba2434670901b05da47a4adc8b1d1b8649347638ef5046a4d7277ac9b71b4e241c2be964119421a648e388c518fe33c446184391c9944de4838b0d1ed24ae49db98eb24b636646ca96411942243c34c8b93238e231463f97f919e20f7489c9137227222144838b0d1ed24edcc75925b0afa559c6ca8ef532265904650890f0d322e4c8e388c518fe5fe467883dd10b22a8c21c97b1151e3dc4b74925d22a63ff426597c9309a4b4c5a9973f2ab638644db8da720d210e4483857d1b2a243c34c88c311824f4c3f990e5203a218c7538fcb28fa3bf270cc90b18da41cc11a91d92f2a0b34617904d2e8213f4805862d1c325b0289bc90d236a0bb485491e92c12242c636912b163a306c83982d5046a30bc7b6904124ca2d4c89b515390b256cc43c8885120e1a64bfc88c3118226dca0f82d705aa454c91b890b0f1e399c8ed900d0df638e48198ebb2b814766bfc81d331ae0dfcbe495b6b2275fe4b898439156a2acc0659511121e241c34c88c3118226dc2be8da72c5640744318fcb0b8e3c5c2ac93e52e76243442087533225369e48388d30d0a5432af9d5f32e2658ac6d388412e7538de8da88590dae241c8c8890f11862304a8081f726b238dcc1697132c564074431874d1dfa47644218ee69c6f44e4487964103ee30bc60d8b93110a46d4af18a8f24a621e444195011c6e2d4c93a925b1eda499436b935920a232849068aa326bd48369298b5324ea07dc6178c1b1726471c4628c7f19e24e74b749757275e2a8cb9f4e37ab66241c8c886992ff2230c460930f1c6e4834c2651dba36a5fe4b2093d305aa5a9c6c7887905ae241c48791db0dae10e444188d30d32230c460874d10a21c6c428874d10c63b6c2be901d084e3a9c77e94f1108a5ea29e9c907121e59046c791b523b61b5c46997f927a64274b82874d10a25ed4a14917f0e495c16483890f2c82363c8da91db27a64274b828907121e59046c791b523b64f4c84e88d309963aec922570591a65fe4a14917f2e095ed676d97f908721a6446188c1013e5f24bda857d203a092415d8ea71f9656a475257058dae49143a593749d77201c75d9782a7a71a64bfc88c3118208d49f093d310c65c14bfc88c5046a4f849e988630f224adc15186d70872234c34c88c311820f74a80970f03da54043959374ae1f39acb87911d2e72503c81a84fd09fe199c33090911d76400c290957523795c16aca8ffd22665f24826979f2f065c1474757398872220c0ea95fd1baa3eac97c981f1ea61084c06570f89960ad4b8784fca7a71e4495b88c505465fe411a84391106234c34c88c311820f749e995012e7241344038ea324365d1c2658f111baa3e1428392f91d9a3a3ab9cc4390d323f8473591d503aa1d2c7d5940f0ab25ce427e86670b8d4f4e11a9595226641347f084fd03aa503a8edc6d72ff221e4469914b246e1e9c11a97b52ff210e444188d31186230476d874b100e476cad9885925ee603477786fb21b61c949e997ad30de4f34083964caf6b5fe49f084390dae1a6446188c10afa216480e924510c61d347538efd0b8e211478b94f706025f2417f93cd22fe5ed2922c8c31182407442c857d0d325fe4ae090031d1e51acab89245285245fc21390e6a36b4584487890d05da33844838d8f2272590465086991726471c46297f907ba15f47f49223261e5f0c6dd8b53185e2c3460d8f69276e63ac9ce96e92c3e560cbd88a8ead031f3c3e89680a447241c34c857d163a234c46188c108725ec47538a8f2c562a8ca454fe9961a241c2be890f121a0bb467091392c82328434c8b93238e2314bfc83dd1ed24edcc7596c92dd23fa458e930f2f8636ec6178c1b2c3e560cbd88a8e9fd33da49db98eb2d922e4cb7489070afa243c48682ed19c244e4b208ca10d32471c46297f907ba3fa498797c31b7630bc60d961f2b065ec45474fe99ed24edcc7596c924b62e4cb74925d120e15f4487890d05da234c89c964119421a648e388c518fe5fe467888c311825934aab8f292d723fa479985cf24462e4cb748f69276e63ac92d890d05da406c670890711a6328463f8235236a4f8460d8aa3185e4b64b0f97b12c5649a454795211eae49dc9d7927f32ba5722911cc6b2a520dbc0f698ad233154a6486901b19c233c460d95592f2a548493b927f1e36493c93696352a5e4d9cb9a99552d3e54a2ae4d5c91e353fa6b74890d05da406c67097f919e20f7478b862b282e2d9c61792d92d62581cba08f132a4249dc93f8f1b249e49b4b1a952f26ce5ccccae8c6b275e46d460d4f2988621d3c21385cd1d4e3ca48ee4f9d983630bc63f8c6b2e6a418ca90927724fe3c6c927926d2c6a54bc9b38f9d1fd146961ab8ffc9b1f230c6c787f311821fdc48789070d32471c4db950d0afa19e4ae0901d20d2218c42a8efd234a)))) (q (q (ReplayFast.packedGroup 6 0x1a64bd88a8f136e590489b81ed087247747788c1b17262c347b493b731d6496c7b699131b4e44e40fb8c2f2a0232848e388c518fe33c446188c110b246ec3f9901d2f822d4c9ce96e928821c6477e8679154655c4b9f909328ed51069a285a70cf241a28b1c90b120e15f434c97b1151e243cb20913703da47740fb8c2f2272306c5c98b0d1ed24edcc75925b1eda4994c898ca1238e2314678916316a64e74b749399154651028eed1dd121e590489b89070afa1a645869161322644e46509073154661ecb208ca11c6e337c4628c7f121e44dc0f6913903ee30bc60d8b93161a3da49db98eb24b63db49329073120e15f434c97b1151e644c5518f712dd2587c9349521121a54048e38cf122c61b5cb9f9359275e6574b75587b98da61ea8eec90b23ba363a71bc9b7121e590489b81ed120e4bdc21c81f7185e44e460d8b93161a3da48b093b731d6496c7b692653226369c2be950119421a64bfc88c311820f741768e37241a221444191dd20e60b54551987b18da46d49e987f30f2a1c6480e92b71dfa3f2ca5395150cf24f549e08ef32a1548360f68427120e15f434c97b1151e5fe44db96f7324a5434aaa93c7121631ac828920c9c6f2e4c483857d0d32243cb2091372f622a3c5868f6922c24edcc7599132ff238dc5518f712dd23d7c1e182d520e6518c17681f7185e07b489c8c1b24b63db493289b71b4e540465093f718da5a2c33c9069268a4fbc42c8fe923665bdc820568b936e369c483857d22c2230c460950d110a3fa49e9946b0fe640729fbc9070afa1a64bd88a8f03da306c5c98b0d1ed245849db98eb24b63db48e388c518fe48349f695289c6f241c34c890f0afa0bb4b2091372f622a3c0fb8c2f03da44e460d8b93161a3da49db98eb24b63db49329913136e369c65088c307ba242c6358e37324a543490693a527ee5e64b45587b97265ec45478f69276e63ac7b896e903ee30bc0f68c1b24b63db493291c7118a31fcbfc8cf128ee61ec90651dd921e44dc0f6890b18d638dab45d0512d164b74218874f1d2a4772a31c2ed07ba2dfca3196b92c7e189485484310396639419f56eba0a25a94b754f6b9ed6496c8a38b5324e94e6666f890d1b2a364c635890b185e31fc7ce93ab24fa52ec9cc960728ed4efe2438e6b277e4f2c8f34ebb9bf24e1a89bd137121e3aec48682ed20363384b208ca1120e1a645c991c7118a31fcbfc8cf1118623044db857d1b4e6134c87903316a62a3c33c97651cca50a48708dbb1e6e0dbc050809f1546445cbad4e659726241c34c9137309a2d4cb208ebb121a26dc985990f151e5d9492998eb273a5ba484f90330cf2220c442890f0afa456c6d39161322632848e388c518fe5fe467888c311820f7460d95591cca2434bb282ed2036338465097f919e20e047528b0d020e0424088941725ea51d4551923e9ccb2c74b268e6520e60b5411a8eb1202a0b34b318c6d209a3bb421c8e5d301a3ca477386fb278139964858c6b1cc944debfc9641121e3aec4868f0105da241c1ee84cb1ffa44dc89c88c52c82241c265890f2ff250a460d8b931ffa02c454792532eca63ac92d8f6d221a36b46dc9943185e499458691612b2a3aec486901b19c2644c65091c719e22a8c91f510d920e5904aca890b1d7646d289bd13707023a9408981070212044488694f725ea5374a7f806f033212cc8e051379d76241c46296412b2a132c48797f92852458460d8c6b121644dc6508b93238e31fc6788b1d2c9a3b3ca2a94bb31da3db480a8b53228e649491191a6a02b306c5c994551eda63b4486901b19c24e74b7495592f2a548493b927f1e36493c93696352a5e4d9ccaa8ec7161a49328d3d6c92dd254a2732cc1b1726494cb20890d2eca63ac92d8f6d136e369c483857d22c2406c6708ca1121e1a648e388c518fe33c446192dd24465b24b7495592a52451c8408b5316ce3b1cb27523fa4a663ac7af8f712dd23e74b8c923f1cca2d4a820d7f9121a26dca869555319e01ec9d48d8eb19f242cc6798029d7759044838ebb2b2a2e4c48386992ff2590475d82d5118a08d48208b53121e2a8c9a48b0d276e63ac9ce96e9322615f4bd88a8f2e7e427c97b88592b6626dc6d391a718da10e483991391942471c63f8cf11186230498592d3110a21e44419069059a4f848268c2f2f066034a3b86c90df6436cb049337202a218cbd651a7921e5fe4b208ebb05aa08d44838699234e565421c82cd209a13f424695b330525e0c9ae97c911a61b5c03d88c3118226dc2be915320664b4c06590691cb23bf49ba51a7920e471c4db985d251a469c4448771260654528d3c9b7251a471c4838699234e13049854ebb920e15f475d547798364994a3b4ebb9d76242c8a996412ff246ec95a8ffca37756cc485890725ee51c475d8ef110b21b5c459890f2ff20f74b53914b213a46ec7298e552b024abca1593c1271e53c477381d505da59347308f869ca7241c34c97b1087226dc6d39641121e5fe481992d328525554834900d26ea10aca1591c11ca6032c2834ebb936e369c48589072c82243c34c97f91186230449e96f709965f24747888525a610e48348efd2296427475d97b52b813bf642c8efca2a721644db8da7121e241c34c97f9118623048a9893d2dee132cbe4888525a610e49e990691df9454e42c95b32c82) (ReplayFast.packedGroup 6 0x306c89c961f24d2411480d82ed23d23a6c9b9973f275e6574cb4952f1e1e49dc8af8c7f22722d4ca0d8b932e0664649ce96e925b241cc6178c1b2c3e49a4cae99692a5e3c3c93b8a8f25ca2c3493f96511e3637e4927998d24da4924b7f515faff24c3c1768e9b2c7e01ec16a83c323d2457c5a9970332324e74b74961f26e65cfc9d7995d32d254bc80d838119e2560c93f8b0d19c23c6c193831f249e455c19e97bd24da04345b396ff165e43ec9c25045918a31fc79e913923ba2c7cbfc8903261e2d4ca0d8b932e062a8cc8c939d2dd245d44db940d31ae4b648398c2f1836587c93482d5046a0b2417297711f862a3c03d8ca1238e33c466f9521208a36546cb92e527524dcc0cd8199161a5cfc86e965124ee624493f95c8a08b26dca068ca1118a31fc79e913923ba5fe4481930f16a6506c5c99703154664649ce96e922ea635c96c9073185e306cb0f926919be548448682d5046a3f0c547807b208a337c4868b932ff24774481930f16a62c7cb819919273a5ba460d961f22722a3c4db940d1942241c8e388c518fe33c446188c11b324ae4b7392772daa234c43c888324fe3c6c927926d2c6a54bc9b3973332ba31b49d786d71d8e52f4af9948aadab24346cc96e719be241c97b9139136e503465091c7118a31fc678944f098249fc78d924f24da58d4a9793672e6631b49258e5128e141167d89599136e503465088c518fe44e48ee8b1f2ff2240c9878b5328362e4cb818aa332324e74b7492d920e630bc60d961f24d2337ca90890d046a0b548e38cf1208a243448392f7136e50346508aa32ff24774481930f1726471c4628c7f19e2230c46091911ca251c4b6a890d0dae337c5a9970332324e74b748c1b2c3e44e4441957d297a4d64af996eb1baa6572b6ad44f0982492a822cc6d2e6a402ccb493af2a5e58d493d927f1e36493c93690451fde5b529c2d98d24913756b9f93ae9e7b45d411a89b7281a3df2a2fd73f1d8e4ae49b9540d920e235ca065175846a47744818381120e5fe4265809f289e235c8ba986f25a2041ca2f5175a3ba5fe4481930f16a6506c5c99703154664649ce96e9120e132ca2788d7118a08d49f092d9185e32844418879110a234cbe4809f20e61a6c63f89b707ba306c89c92f72c3e49a48ba88c518fe44e48ee8b1f2ff2240c9878b5328362e4cb818aa332324e74b7489070996513c46b823527c24b648398c2f1836587c93492f71942220c43c888511a65f2404f8fc3151e0b5434d8381238e33c446189b707ba42f42c08f3d235a540495993ef01d2380419a833d03aa37549c2938f1dc64b7c95b87990f2a49e472593e90e921d349dc98a5062e5b64586973f16ce62f46709103275e6244a90998d32d241b4c7d5175a2ea4b4c834951b25ee5fe4be4809f05aa0e04758931d2b523bb4c1f80e9297e46b4a808335292a07549c7927932b5546e486951b1e2e03a4843931d269e4acc777936d29d241347719039301a4adca5e842f20fa5042a8dc90d10b25fe4be4809f05aa0e048e388c519e2230c1ee9391066a0cf498e95a903aa3bb4c1f91ad1baa54049a285a11fb9656e95b8ee2b1f74924a594dd5a27231b4b9999692a5e3c3ca4a890d19be3754b1a8ee324f6123493f903f1e364724c7d5495862652527e1c8c5046a41cc5c997f923ba240c9878b53163e5c0c5519919273a5ba484f89070d360e048e38c7f19e2230c46089b70d06631cbd88e87326a234c4428ca130de4f84617913908523f0cbe48f3d235a54049f796cd32b631b4a8d94771d8e2c34b9b4fc3920e47744818381118a5fe44db84b30d361a0c743993530de10a489c823527c230bc65098c7110621e4442990505aa41cc5c9930f16a62c7cb818aa332324e74b74909f238e31fc67898692afa3ff4b7d820103fe5b3463694771f865fe49878aa332322d4c9728ec7161a5cda7e1d6b92c0e4d1c5b38fc3257e42d4959954129453f0e11a8fb1300655944869039316e216499b56cd8852241c25995e32d9a2434c988fc2ac8330bc89c941b18363db49329703121a337c36b93592e6241449ce97952dd25484b9a96eaa3bb47744879641226e07b460d8b93161a3da49db98eb24b63db4c8989b71b4e241c2be913903ee30bc0ff950119421a648e388c518fe5fe467888c311820f7421c97b125ee2a3c8b1907300f60b5411a8aa31ee25ba4c1c95550cfa19e49d4973f20d25f2498e96f728ee3bb4442888318da49e495b8ee31fea47ec9ba81d521ca218c753911f29b560e65c989070afa1a64bd88a8f161a3da49db98eb32265fe44629641121e44dc8b18aa31ee25ba47af823505aa01ec83989b703da10e48ee8c1b24b63db46d3913903ee30bca808ca1238e31fc67888c311820f74acd8e8f307244747518db727520b9476f84391de215f434c88c3118210ac6dc901910b255c4a3598b70b9e4f8c9df5019aff206640cd807b0afa0f7448682ed20323c7448d90211c3a052c78693ef268a51042e590689dbf46f406584ff1e2218b43138b6716fe3b7ccb090692c0e4754afe947710c60a4463690e51f2e400a8b1c9070afa1a64bd88a8f121e590489b81ed03ee30bc89c8c1b17262c347b49161276e63ac92d8f6d24ca644c65091c7118a5fe46789163203646ec6708aa3247d46ee487916305da31ac48589070afa)) (q (ReplayFast.packedGroup 6 0x13244835363a75e4d8ac08c8b330215dae72f9376a59f184c967545b92120dfca2d58fd8c164774c7e51bf817e144c8df53f381424fcab5fcb532d7d4966cb49258a4d3242489c8c2f183631fcb0f92692ed641cc7a54e179ca24bdca385681ad02385c3ea989c9c2f5a0470b4eb59d6a3ab48c0597b8eea2442ab3d16112055ace9878b53154664649a391ff2d654d8e5a99362a7275accb0394e71edd6426c8490e992161b548749392ae5f240c2be8ee7279210c4b978f32a8db240c7f99211258a551c9e44dd9a3964ea46ec946c9eeb2a8cc8c9347269249d49ce977b1eea559cb808aa332f5459e9a291670e354d069a09318a297638c8a556b987622c74586973716a63c94481916132ce5bf4a448ab51566544428f80cb2d7258c494f8b672d564f4458e97371e4a240c8b096bd32ce4ebcb7e948918624cc4b805363ad7a4d8c823533f90225d1499f8fe0a4575d1491596a6a3576114ad293ef29a24bc29bbd3771c5e575477393ef258a46aac40d7193101461e46a8865118e461a920c91123ba49028c4d189122163e6482908116d22d4c9a49275314263e2a01d1392e653f3e1bf983ea31347748c45537922222cca389536a2d75554a86530fa61e5fe2ad3c23527c13c967ad8903163a458479251dda3ba2424ad3890f23ba242446282e303a645ac481838b1b665fe49878fcf1e5a0f74a5c8f3128060a346e98e0729fa6184adc8def1bea5f24aa08dc11b8e0594aaa99352ce945ae483869b22d6477448497f9136e627cb7a858b121e0dfcbe48ea4b13f45acc4f91dd12123e948e397f91eb245ac4db928d120e1a6cc4f91dd121223141718fa503a6471cbfc88c311820f74ab199352bda1324485890f2aaa3f4ca1282d506fe5f348bd8f11231e141c27e92f32cae22bc2708e950fc61f7c81c8209215a5e6c3914f599fbe242c459977d1eb153f67e78db329f9627e486890f118a0f748ee890905c60dfc17695b903ee074c19f989f20765bb28b5d1dd1212231417181d307ba243c1bf81f72dda45aca1388d7120d45ae48682ed2b720cfc81d989ea84f243c8ee890905c65fe41ee93e1049a0924a13916b263a505c6f09896a84f243cbfc91dd12124f8411a890b2dda07dc43c88851f4a0f74a138ffd283e48dc36b96a72076216499b94f12ad25e2281dc1f720760bb46d494169f4b243c8ee890903ee0f7446291dd1212573489595b9282e0dfc0e982e32dda627c7528da99bc236a479858f99eb663e2c30cfe730c23e92c62d41f05aa63144854fc392160b54a495593921606c4ac94e9b85da47a474d8fc2a9730e0418094b8ad5f2a8c5a98ec72c0e522ca73d4e72d5d5f86bf092492ed13c0e43188531e0562065a9977b3102647abf3d4bb2fce56daa74c1ff29d15a16b429374b18b243436b98c4af7b2d9c94f4fc3a7e63b92bc8cb53269249d4c7a939d163a240c58691612e6e5e42a3bcc2f28ed62be95f98aea3bb243c8ee97f912064c3c5a997031726241c8e388c518fe33c446188c1136e0e045519919213e4e74b74940d19423f0c4858c6b2f8630bcbde890d1166590426580a1013e5f24a2788d3110651f41c081ed2232466408382112dbd51f6af1913910b21b5c54794bd266e57cca3e94bb2e7e51dab20d7bd23ba5fe45c98aa3120e3f0c4db940d238e23146788cdf121a240c9878b5328365c0cc8c939d2dd2242cbe192d918d6328484f8c7f28525cd4af1913920c62a3ca9096411b2a365c9cc93732c85590648686d710b2337cb7596410e9e109c8bf941f0e355ef68ee8b1f2ff2240c9878b5328362e4cb818aa332324e74b7489071f86242cbe192d9185e31ac4db940d1942427c8e388c518fe33c41ee82ed23d23a6cbde893d05ae5cd489c9063161a5cdcbcc8c6b2e6a306c617890b2ff24c3c5a98cf125ca3aec7639922af335a24bcc963f28ee3bccade592396ce648abdec9b7281a5fe4bde97612852477448197bd2ec2395c9728b1f17262a8c4838fc3136e503463597f9261e2d4ca0d970332324e74b74890b2f864b644628c7f2e6a418c60d8c2f1942427c8e38cf11ffa08040ff8b0d2b625cdc5b397193176648a9f9c20102124fca75dd7f9257e5894a678fed2b524acc9f95923a8ee4ebcc9196bd1d755d8672b92e5118a477448191e92ff20bb41ee8e9b26e6406c58f930f16a6506c5c99703154664649ce96e9120e3f0c48597c325b230bc63589b7281a32848e38c7f19e262945b39761268e306cb9a8f9d161a418c67097372bc662ecb618a8f275e39dc86896bd270d5ef68ee890305da23141ee8e9b23d25fe49878b5328362e4cb818aa332324e74b7489071f86242cbe192d9185e31ac4db940d1942471c63f8cf12d1258fcbde98a516ce5d849a3975718365b3abdecfc31216241c34d91dd120626dcbde98c72f623a1cb4188852ec21604c3596ccaf7b477458f97f912064c3c5a9941b17265c0c5519919273a5ba44838fc312165f0c96c88c518fe31ac8f496892f2a0bb41ee8e9b26e6406c4db940d1942471c6788a8f2e7e604c9b3952f1e1e49dc93f8f1b249e49b4b1a96ff19c241846418f45317a4afca6797bd2b520c5cc394fc3936e50346508b932ff24774481930f16a62c7cb818aa332324e74b74941b238e231463f8cf107ba41cc7e18a8f22ea635c61792d91e7a) (q (ReplayFast.packedGroup 6 0x58ce41189072c662084ac04fe7ab5e0b8c12595af03ee5fe47f3968f2c72241c46b92fb302e242cbe18903245e1854b0794e51e9658cc34f94b5121a0bf41e881d32f9a4bf472e82992f1a48b478b92291bbe51b403a94509fcf56bc0fb9639120e235c97d981712165f0c481922f0c2a583ca5a82fd07a23f9c1719229282d52d648395af302e242cbe1890303ee4bec46b8f4b0d3e48bc9678615296a074c17197cd28b620349915229920e56bcc0b890b2f8607dc97d963906fe3c5c0729229287950ee734903eab5f58e448495af1206241ca1d84cb2ff215f4b19902519e2219434f8e8f17262a8cc7a8b1d31fe61345a9939d2dd2370c3429029151e4b4c8b098ab0872605c635890b026a37f4650890d19be62cc42c91312c9a4cec63f99292f2a2c34a908f2524ee604c9b3952f2c6a49b48808d03274241846418f452ca22accb80973b014a0624a289546a26356bc48189072876132cbfc857d2c664094486885925a62424432869f1d1e1a14c598cdf19e22e4c55198f5163a63fcc268b53273a5ba46e1902922c210e404f9817121631ac84081351bfa32841e88b69268e581cc0991311dda607c2a390871d0263342d885011c8e61c2898cb932b5e50ec48384cb12061a7cc268b53302e31ac17e857d2c664094486885925a63a3c3429131112e21fc814890b31c604d46fe8ca107a23bc471392df2b5e240c483943b099615f4b19869f1d1e2424c0b890b1b1a16647998f17201144c6ad78903120e50ec265857d2c66409434f8e8f0d0a61345a992d32052605c4858c6b026a37f46508b9307a20bf49679131289e220430a8e31120e242497b8eac9c63243442c8ef192062424432857d0d3e2434c598ef11c5a38c471a854d2fee4652778ccdf121a2a8cc7a8b1d31fe4e74b74908116d24d1cb0398131212240c67888652eda370c2be869f08723a9c8b097f9319a38bc778913f1e2e0cf47009097233a468c7fb8f111c8e5eb427e884b0e6a52f43668f52b19b2da454790811212424c8fc8b0d2a42633493b8f452e4654bcb1a926d2202340c9d0906119064a5463f938110224264b8056339126226c8985025920e56bc481943b0d3e15f474789090872484cc0b890b0b3258e46c6543ba8762424ad789030872241c34f98171216638c09a8dfd2ff20f44a14963904964afc4869025256648ac7fe9633283e3c5c728914b1c4e4022a1dc9092b5e240c21c89070d3e605c48598e3026a37f4bfc83d11dda03ac2be94292c72092c48690250dae48ac80486fb1042436c9ac8fddafee52f2804d817121658e448688590dae56bc48189070afa04d41e8824b204a242497b84390d3e5fe417e95812cc2402480391312aaa224c7ee94bd279e3f247e5943b29863f627cdd5811f363b8a8a5c90d1216638c728885922965a9ca1597629b1b243442c8fdca6b74d649ad4dfdb02e242c48398d9121156be48495af1bf9361ebfc8d871b1a027c7cf4dfd9bfa5fe412592bf29d256a4b2d97f9070261bab2dd8592ff24afcad4965b05fa04d4a79890b2c72243436b97f9257e0f441259025070247148d598e32f3e241c9599797325e3bb47e493591fba504497b958111364a426fed8dd2ff156bebfc92bf2b5e07b4a67965aab5f04d41e882fd29e6242c12590252c725fe495f9039070256bc6fe81d11e7656a47a78377235644a41a697f9257e0bf409a96392b5e0744ad483d104960ea41d68e8b308964be1c082fd225156be1e882fd2b5d4f9e1259133209a13f426595811ffa1bec9f35633920e58cc34d890905fa4becc56919927de58e44869087325e243448382fd31c64bdcbcf8ee31dd6533cb2d592f920e1a6cc97890125f60f4417e89032d8a59348a088652e9d5e7e41098b1b1624e3ab19c2fd12120f4448396332f3e4b14c0589032ff210e434f886310ca4544b1c974fb1c6241cc6c824b22664134ba7890d0dae22cc8c898d9120610e4a2685cb0d3e44fcba28f4321d2507c8728ffd108e3a3c2cc9180a453241c4818439289a1a7c17e88d7099248a4ba58fd511361664a36580bac66241c484976d05fa3a940848107026a0f44076980b23326364bfc960b224e44cc94783ad2ff20f4417e93b1257e0b84b2d891b03a23834af35633ac664afcbfc52a3961a3d6ab19c909120e58cc1e882fd070203b49c8965aac67240c2be96c4b1bb241cc1b98d931ba58ec987929f120a4afc48582d5046a58cc1e195931fda4a8c9f99802ac674a7c48298dd2c7658cc1ed92ecac67243494f8905257e58cc48292cb299e0e04aa095a91d4958ce485823505aa203494f8905120e60dcc6e86130c2a58ccb1d96ab27623d2c7748dab27e64abc8048fd32a3e43141de83c120ce0f749f9890b00f60b544828907070203b47aa95891dca4264a4f8439236e43c48f0970b26ad547e987890b00f658ec8e591fd2a3e0a7c14d8fb12072066c0cc9853211e03848fd81d528b20cdac6ed6ab306e4a7c482890711ae4ec495f8f4b26166374a67838101da0f6cad496cb1bca203434f8f1101061414bf291211e0a6014c9e95cd2f9255046cf890d1f42242c16a807b046a46fcac4819b1bce4b8c0a091caad574a7c48292bf2596533cb2d529fb06e4a7c46b8906a53f60dc7a5944e9e873d0c4814eadb2664022c4ed009122145e609891789e97) (ReplayFast.packedGroup 6 0x24427dacfb51221652eb38994aa0d741ac4884f47ace23d1a905d67124153fc67f88910b09b613448855efabde2442b41d683122142868508910ae435c844885197a32e2442c0fd81f122162aec558910b15362a448858d9b1b22442c41d8831221610ec218910b06f59c4c1b583bb0762442be8d7d112214cbeb38932eafab5f544885191a3222442747ce8f122139467288910aef35de4488577daefa2442bd8d7b11221427684e8910a8e751cc48856a7ad4e2442b4ad6951221430eb3890c2ab33566448855b3ab662442afdd5fb1221557eaaf8910a993532448854b7a96e24429abd357122151c6a388910a89f513c488523ba4762442969d2d3122148de91b8910a05340a44885087a10e24427fdcffb1221401e8038910a5d71de448857518efa2442c3fc821122161ae4488910a2971dc4488539b8c2a2442c24c76f122148c641189109b0f22d44884e8191a62442b05c8d51221634e4dc8910ab5f184c48850c7a18e0712c83d253320e62847679275261e2d4ac71d0ab2ffd4e262658906a8772414243943b240959c6b38890ead57241434d848d240959c6b3896ab2ff24e2448598e32b5e2414483869b0c1659c48ee82fd2f862424c69960b1d023bac04f813b1b0e48c478892f730920f3c9cd94db121a452c72881d5283e3b8cc3593569d0359c4740890d31a6582c08392b305fa61fa740d67131a6582c08392b31d020bf4c3f4e81a712242c36b89072ce25f0c48492f705fa634cad488b31dde041cbfc8e81217a56bc482869b0c16477472892572ea25604449842f25d60f3c9b694112979634e4839389121659c4be1890907020bf4ad7890531a64c24c6996712f0a5692984c90d10b23a94ad293091dda4bc47e492f71b1a442ca2488932b0237eac69c13b31a656bc48291dd2ce2241c34d860b04b25fe404f92311e226124741938912165f0c4848d8730b24bdc77598e311665d7c36b98112e8664041e7828322e5634e48683b131a54e26bfc95af120a241c34d860b2712235cc0d5389a71248f44845389a71256bc94f8904a71301ec1da9389047e0b548e58e9d2f6e027c85392c7047e3a740ff990ca58f44cc13a827307524b1cb698eef120e59c4ad7890523ba45cc78b8f2731d14bae482848725d64812bdbc23f1d3a01ec1da938905aa472cace82c9261209d413b83a92f6e429a963d7f9121a56bc48289070c16503411c8e9d00f60b5417a83b5027604e498496d32a5a4b1c0d8827304d54e26ad78905120e1a6c305967123ba4e241ce83992d560e04bfc82391d3a5b4c9c894e903a2612412e940eb1a32164c685617921a0da47dd5671ace2241a897cfb52b0159c6b38890d20362e4c8978c1b2b5e241448197f919c22d9c1d8961729e631ac86788d711aa234c4498ca1247a092cc699309121230bcc99913322724134551943f269263d4c7f8c7f19e23dac86b8f6d2dd24994b9a92692a4249dc678890308722a8c5c9912f183656bc48286992ce25fe4670890d0afa4f6c97b90292aae603454793670ab65534a9792baa19f53cc63596172ce224341d8901b079e2e4c8978c1b2b5e241448186990c160bd4bfc8ce123ba2d9c86795af120a182c48186993035433e650923d0496634c7809309121230bcc9991332272413417082e515464a3421c98f531fe603467890d71c4a161c867855b259e5ba4b8a918331ca553cc7e92091e6613ccb0f8a8f06d2186c7468ab5161a43d45a997e722c244ea95dd2bb2d725ad2c0dcf4b261553cead7890512061a643059671121a0bd4a79813b0272606c46b8f4b2615606ebfc890d303653d6758931cac2f59c448682f52ff2242c11c94f3027604e4b0b88d73036564c98e5617ab5e241448186992ce2243417a890b29e604e4bfc813b0c164c2c2658f4b303544beb38890d2b5e241448197f90afa44bca1480a12c2d36866d08902ace356bc48289070c16503448189072b5e241434c9671121608e4bfc95b3247a3a74484843905fa0f3ca7a990d027604e47778e8125ee5d42b38c9071166638c48195af120a56cc8ee860b0d32369cb3896332616566c46b88d51126092c1e78679120a593417e97f9120615f434c86d710b2456c21c93e71cd23eacaea81ed22664134afe980d21b65cbaaeac6d726b221647d595d526b63b9c77e85a12455585e0f6824b079e4894b6996169cd32414243903f1cd2481a915c84726f54f9ea80942b091a4f9ac68c427201958cead7890512061a64305857d2c66634426597f9049648ac9ae8e9d03fe6432915c4cb2b5e241448196711166638cad9922b22fe5184a15522baff2132cad7890512061a64305857d2c666344a1486d7049648f4b4a88932ce222ccc7195b326b2560421c993321b648ac7ee5633ab5e2414481857d0c1622ccc7191dd0cc258cc4555671920615f4ad789050d32182cad989092ce2224c4108fe722de535c82f5671921256bc482860b2ff222cc8ee967111ae48f2befceed0a8e5f7c98e57b7813e5eda720c9030d3e390274ecd891b16080493156abad565fe292ac90b00f6241c46b94e5205237666f68dd8a2774d2493a925b1eda499458e98f5268e581c9d7995d2276548493b96bd2e464954a978e9cada34edc58e8b93249a3b1a7f3c9070c161a648b85481a9025fe2ad7c1352b5e5fe47f381f72da1))))) (q (q (q (ReplayFast.packedGroup 6 0x1514b308551121a4c3c48196270d3e10e4b79890b0dc620447c698511f565d1486297070496482a861c551121a241c98789030afa1a7cc2693212f4258ec8618904acc34c3c48189070d3e5604b30566fa3be241c33e930f120615f4b13890b1f6e1884b3787f31f055f8e483930f1206582c35097e2af03242cb83890732c619f498789030afa2434bc08e1f0dae610c42c85512fe6119cc8886211d6a39b4724532faa5e49c69388eaaa28b65748a2531f985e6244b609144ab3b4d9ca978eaaade7241c98789030cfa5bccace890f05fa5bcc11f8907261e240c33e931f31455676cb198a2ade7241c26597f92de65204ace823f121e0bf474e81ff265d5bce9878b1d161a3da448191612de65154c758907249a5b245c996e925b2132c33e857d121244e4bfc8c2f32c6243c91c84c9098a13044d184392efe2a3c6508f771d4e582c16a8ea3209e241c26089a3261e24244818439098a15f4bfc84cb1d46658c33e8dd91b0e3fc442c85512f825f542d88fe10dc2646ca854dd9a61e240c48396270afa2424bfc84c905aa132c7518dd924722a3c4878b93163a2c348b0890d05da41bcbfc807b121a07b47be8f35293a08f406c81532ffd41be8378aa31ead41be48389a3261e24244818439098a15f4bfc84cb1d46243480d8b1d161a3da48b096f328aa63ac92696c917265ba496c8ce1121e33c42648c2f2e82589c33e82ed20de65e4cb182d51bb2328491c8a8f2272306c9d7995d24d65484755952f308e5af488e917f18da0a1c55197072a4e466cbb38fbd16d2646c23791dd233e1514c54504fa09e44748bf8c1b24d20b841728aa32c3e58ac48399630cfa4c3c481857d2c4e24246c388590aa25fccc8d950b1f561b447549012ac57243467082ed2a420f0c7808eab2a5e65a4cae93af1eae2ad455995112c56033406596171dfd5d9ebb390fd120936b61b781ed23313aae670890d19e2406ca1b54dfa9be3aaa6ecc90709962ad4484930f120610e4559982d0a3e45fc7de59799942242489c97f9185e6244b60926b2a4249dc927926d2c6a54bcc2399792db53c66636890b20e647e26cecb0d249953e64828b6929f162be9a398aeb24b4c3cc928902a4ff2c34a4d924d24fd564e485823d2b2537b603d81891bda3674a288f18a7db42b49f68dd89b5f36bc6d691c2b15f2e4cb034f2d81da5fe448483db1e5a62bac81d69f12195c665868f692a12240c8b08b1d249a5c64c8157dda6e2138c8e1593baaaa628abc3cc2f183649a48aa984baa425612a1bd277286d561693b9584a86f50dc927527fa68e62eaa01d95d28064ebc63697c3185d39becb49585ab0a493a6f1cde32ba53aae936924ea2cf459c7554dd99bb247f2b48d52710225a4298fd31f120d39ce9878e72a49f493c737927e9fff1fac7ff5529aa52243abaed75d1bf14b7696e8902abf357e4c258910a07740ec48758cfb19e2402883d1dd220d5abeb9896aeb18b0b5cc625653921a594c48851e5a61e47928c3c69d230d4b3e48392cf12216296c5297f8af035e0448854e9849253a28a2d14532d148e691c8910afc75f8c488577faefe24427bbcf77122145b68b68910ace759ccc485047a08e3d127f7cfef2ff13dae7b59786af970b5c03d97cab1032d4cc40505ba73a427c82d4dcb8492372ac94c9070d365a0c97c97b09b9708d415d8dcb04965fe498e890f32525fe4551824b120e0aec48797c90d362e4c98e8c6b12164e24c9d8dcb2fba3f3c9339149217a2c748038b0d0cfa40a48b08b532f222a3c7928c1b32aa4d2495198eb24b62e4c7b6955916a65cdc487837f23323f3c6f097f919e23f8ca0b8fd916ce09fc1378c7f191e5e549b390152a5e0c5c93894b319be4184b278c831fde5944cb35929b25256a41c0983eb253241c7e6869b2712240cc94990f151d64a648497f92712240c99d8c7f08722c745519349120e3f3495198eb0d362e4c6788c6b121664ec2be8b0d1fce60ecc268da722c24b4cb268ea72c162d4cbc89929213e3c9482c979530264d9ca979271296641846418f4529122accb899701014a450c85597bd2c6161f62a6884f30f93c6e5868f24af43241c33e97a0a49f493c78d536f92162e4cc7a8b1d28aa3db489c9265120e1a6ca27919122c26134c87960b16a62a3c6788b0d2f225b44c7751498142240c48782bb07023a940838f30a29b41343f282c6afbb5f74be189030d323f348a682491f9a07b4bee8b0d1ed25f0ca8498eb163a5154481857d0d32458411a8c6b229264ec5c99389263a5bdc6d3924d1546643c99092d30602582cb649791151e2d4c92e96d12ab64dbcbee97c312064e240f68249263a0c0413f933b05c6505c7978da9312d4dbe63f8cf11e6e4dbcc4b9071121a337c1b98de1282e09bc1e583d7191e5cb4bca96512a4263c4b9993672a5e52ccb1a906124f6320c93f90471e3630c492798b324d94536a1493b51e964c2abeec235121559c6481930f16a65c0a927d24f2ce25f7286ac9110c2a4352c84c9110b9a507c4599909229944be8978910a30f461c4884e179c2e24426c6cd8d12213f9e7f38910b023604448851dda3ba24426d3cda712214fe69fc8910a09f413c488540da81a2442b48d691122155eeabd8910a20f441c4884e6face239ba8f0d1e1122140068008910aeeb5dd44884e879d0e) (ReplayFast.packedGroup 6 0x6574b36505796a6415c8235725b06e5c92887d837221d5dd6c1b9774a1ab60dc86a50c3b06e430abf0d8372fc16426c1b9908a25f60dc8974eb7b06e3adac94d83732515e06c1b9780a30f60dc8c34e17b06e385a8c4d83723113636c1b8d8ca59f60dc9674fe7b06e3f9aa9bd8372a6d6046c1b9810a3bb60dc8ee4da7b06e369a9fcd83727f13936c1b8e4cadd760dcb7558efb06e63baa3bd83728ed3e76c1b8f9ca02b60dc80a540db06e5032885d83722162442babd8372ead4e1ec1b9386ad2360dcb4854b3b06e52ca805d837201555eec1b957aa20f60dc8835435b06e50d448851e1b06e4782a69d83729a55caec1b972aa00360dc8004ed7b06e3b5ac64d83731913a1ec1b8e869f6b60dc7da5985b06e66127f8d8371fe1543ec1b950eb1b760dcc6d5683b06e5a0ac5cd83731714286c1b90a0ae4360dcb905197b06e465ac0fd837303d62aec1b98aab10760dcc41583bb06e60eac2dd83730b56176c1b985cabf360dcafc57d1b06e5f42920d8372481419ec1b9066a32360dc8c84e8fb06e3a3a925d83724953946c1b8e50aef360dcbbc577db06e5df2bd8d8372f614276c1b909ca8e760dca3956a7b06e5a9ab4ad8372d295666c1b9598ab6760dcad955d7b06e575aaafd8372abd5326c1b94c8a96f60dca5b516db06e45b2a38d83728e1513ec1b944ea5a760dc96957f3b06e5fca91bd837246d432ec1b90caa05360dc8145087b06e421a7fdd8371ff56276c1b989ca00f60dc80352ebb06e4baaba8d8372ea161fec1b987eb0d760dcc35597bb06e65ea8a5d83722953f36c1b8fcca73760dc9cd5527b06e549ac24d837309148c6c1b9230aa7360dca9c518bb06e462a740d8371d01582ec1b960ab1a760dcc6953b5b06e4ed28bed83722f956bec1b95aeb2c760dccb15609ac125fe276cccdf286d59b6b368f18b15f2d4c4828b69210262ba93dd7c31d9d5bfeb7f927b1db2493a828cc7f121631ac8289794a28b30bc4848c1b22724ebc8a25673a9362d4c9a399692ff231fc9c993af2ce6451470992032be265fa6d9cc8f20a209b41bf8db2b08f5f0cc7a5543aae65e76b5098572f3a493aaabd64d2126555c4329200b2cf2c34b9b4f3f98363cfccb3954318da5f0c6fc5723ae46611c48558bd96ce62f4b4d536396a64d1cc5d9362ad37306c5a9969b2be25d728a3d34924ea4d7c9ce527f961a526c926927f261e451c481960722c25ac293fcb5324fd5206ac08ec29d57560499d5837b06e243aa73cb6716a647fca7358c3921a338479b95211836630c755548fa7124ceaa73caa32c62539cc5e5725a76a50a2af0d3cd05f236b2b3dcce1121a5a84b3d95e1249d5b4663f96d1275e320cb9296bf20c2523cb4d56d196a63b1c9b1510f920a47747e698952d21556692e9559221e4b62ab3d5672da15b865b396e0aeeb241434d9774ad1331fcb449366a3f365548fc57d998fe65a4bec55d985c63ff46e59132a0c7418caec91f8a1871e0c3c9917cafc31e143cb917cb31b31fc4848df9331a320cbf0584b98fe30bcc09915520c6612ab79c90f2de6242c483890921865204c6c50c3b06e241c98789030afa242434f90c30dfe1becb308cf117262a8cc7a93492c2a10e47f9855b31e62c74586973731fe4584b6496e92562589cb79890b2b7e424c6508c6b22725c1cb29947718fe549c99f8908aca71c34388870f2ff20b5c37d86ff2a024c3c48189070872242cb2995fb049e51c41628da1314a2412afdc6ff0df61c3c388870d2ca6242cbfc95fb08ce50ac77690e12799594e485890d2ca6452c233932cac2b242498789032186219437d89070dfe5854a808ca10d3e5bccbfc857d0cfa4c84b3084cb0a8a50a47fe95c5256a16c4c1b89072a9a4c3c4819627121619f42be85451f6e424c5c98b1d154663d4a2a8b0d2e6e63fc8b096c92dd23c2c34f92a118d65c1c8c8906b247661ac63f95292d5a59ba861d837261e240c48396270cfa15f48618fb72d3231fcb79890b12121a7cc268cf12ff23a3c8498b93163a2a8cc7a945522c263fc58697372d925ba478592d9194231ac89c94292e6a47e473996f31216242498789030872241c34f857d2fc64644b8399632c4e19f47db90932b8a172c5c98b1d154663d4a2a916131fe2c34b9b96c92dd23c2c7538c6b0d8e6124b37968508de1e2cc4390e527921b749ab985123ee31fc7648b7f2a5139ceac0947726ce39cca9795ef24e15a66b79890b2e0e2424987890308722044a9396991f79430e9878b1d154663d4a2a8b9312064584c7f8b0d2e6e5b24b7492d9120e24242be962719421a7cb798c6b12165fe42a8890d19c2430c2658f8d18fe50a4b9a92692a4256747c68b93261e2a8cc7a890322c22c74c7f8b0d2e6e5b24b74945525b25fe448390c3099650a49348c7f2de6242c48492f70a8a598436385512c4e092c8628ea11f565bcc4858ce1194254846358b93261e2a8cc7a890322c22c74c7f8b0d2e6e5b24b7497f928525cd448396271c56424c9b3952f1d553eae7d598dea18b5bcc4858f8d049643146358b93261e2a8cc7a890322c22c74c7f8b0d2e6e5b24b7497f9120e430c26594292e6a242497b85452cc21b1c2a88ce1121a515496c962719425a143fd8ffd329633c480d99832f0d56768c897e32aae5672862d0c51e8d3e36483890925ee)) (q (ReplayFast.packedGroup 6 0x2c3460d97351f3a418c7da932f163e5c8c93f924d275e415aa19c90d20360bb46788ce1120e50346508b93120a240cb1e8fb52eda36b47ce5897920e625c97b9253120a241cc4b8583098a5e845a992751216243c5c98909186249ec82d9432b12f5fe44868c6b12162d9c9298f6b120e2414487940d19422e4cc4b97f9120a59c4670890d321e2a3c9298907121e1a6ca068ca11f9a2e4c5b395d12852132c04f80a11b965bd4bd092d322ba4f84740960b16a6240c58e964d1d9e49d48b08439291e3dd46e1934719e2406cb578c7f1c995746bfc89071216464460d9671121a31ac5b392531ed62414487869b281a32845c991dd2cfe5744c7581f72f860dfc9ef81d321ae240c58e95571b9649fcb74955923f2630c63f988304fe3c5c95255d1920e2434b3f901b16ce494c7b58b9318363db489c890b28e23384482890f0d363f348ee8c2f2de649945a99275273a4d1cb7495d1098248d42468e83325224144838b932de62d4c9299275281a2434b3f939d2dd22d9c9a391391ed6306c7b68c2f24ca406c6708ca11e9a33c47ce592999e264a2c4bc90903ee5f0c17193df24f62c746e598eb21ae50a4b74925d1836512cb76945b05da0dfcc4b903b1b524f9493f827f274a47e463f98c2a8675fe4483940d120a243c0fb93df1b9650a460d8b9324a6242c93d98eb21ae5ba4b0f97c3163a31ac5b397a116a64d1ca199063120e50346508b9316ce241499797231b3a4d8a7a6c42f1d8557464859471120e503465089051f9a2e4c8ee8ee3285633c47ce8811312a1b8cae891072ad23d32b3fcb0d2935441e4828fcd23ba2044c4a84930dc6441ab38d7f9120e503448690bd2c6e241ca068ca112162414487857d12065f0c9878b53172659c458f97311b8631ac9ce96e92e6a418c4849139185e306c5b3927f275e5af4b91932eb2532424670890d1216241ca068ca11726406cb488f9cb21f5fe44838905121e1a6ca068fcd23ba12ccc8797b1120642f42c0858332522414483869b1f9a12ccc878903261e2d4c5c98aa3228e5ba4b3f97f9120e241434d8fcd2112243c2598b93321e240c9878b531546451cb7497c9319159febfc98c9120e503404f89050d3612cc48793b5121259fc7e682351d3a643c481930f00f60b548398b6716a62a8c58f9919268e5ec42c18b9326923dac78591dd121a4574af8930f16a66464c5d8b0d2e6d57c6af88811312a124ca659001221e4fd49e19368abe3416448384b3120a1a6c7e6890f321e57c4481592992165f0cc949683121254dc486963708521fe4c988fc4a113243c9da8909120e2414487869b2f6242f42598fcd321e240c84490bd2a020e047525089a1120e0488c5089920a241c34d84b32cfe5ec42c18581211238b471793591f5a1b246da58c9aff22414483869b0966243c9da89092cfe2e4c5b38aa326923dac78590591f9a643c481930f00f6503411a82d520e62d4c58f9919268e6324b92957d059261a4b7d9089121a0f0c81095f132ce62eaaf8cc2f183631fc4849139281a3284b0f94032be162debfc8905120e503416a82350d364ed4b9289092de601ecabe82c930d224341e190210b025ec45479139185e2d9c55193491ed62e4c60d8f6d24ca2d4c8a396e924d2587c65098a9a65e2c34b394e79ad664512810d7f925ee582c740823505aa24147e691dd31065dd42498279243e4084135952724f240e49ba878d0f261ee4c6d8e79306e62a2844c859120e241434d8fcd23ba10a43419089316d4ed6bfc8907281a569a9f9d3f32ff15036a0689030afa4ed4a0689032fa248babecd0612f39496692c8e2d2fb15f46bfc97d112123d2c486940d12064e6cad78fe526821b24c3f8859214215f49da94e509923f34482963b121e0dfccb18d8d2abe1fac0fb9451209a4294a2d96bb212d658ebfc963b1e962434a068903273656bc7f293410d9261fccb1857d276a53947e68905121637b4be88909121e0dfcb16997b2ff24e6cad78fe51e962434a068903268261fca0c94ef1016243cbe8890903ee1324ba893b512160b54a5b81d50d9242842be94e51f9a2414b1d918d12061a7ca4f97f9121a2164481857d09fa39743d993c92bf248447e491971d0a5aa28c6d18d1ea20b9c15c82b327da0f048e7925128a158b6487890903ee58b4a6682e328b63b92be8d7f91e962434a068903273656bc7f29341296e0754364987f2ea2658c850857d276a53942648fcd120a58ecbe8985f2e424784485941f046a37b4a8383db2c06618c15c92189faf240c34f857d1e663f5c2cc859d22164c62852c90906fe074c8524f4ba76a3d2ca0689030afa3f0c7f389049f873f0c7a593b52fa22424b4f890eb12345845a98b931b3a5bf2b4ed69d312145b663f955b2f2a5d04b60900a9f875fe448583c300f63f0cbfc93b5281a240c2be94e5099245b448582d50d3e0f0c03d81b12bea08d492a93b5281a240c34f84c92c764c2a92ad83724aa2442afad7f9263a5bd4b1d95d2b2f7202ccbd940d120650649da95f50e0655eaa2ed7f9121606d41a3945d1bfe0ceaa66c3db046a5332a06d7f9281a241448798dd1e594fce9f995b09cdf49dcb9a8e6ea81b3f34a06597fa0da4924bce55f1a6ce4cbc78c97c31e25480e06b92f0ac8f4dc472c549d81b20be4a4e5841b08263c4b2397229c27) (q (ReplayFast.packedGroup 6 0x242411a8ff50b0250ac26291dd218660449ba98a90e9e441a836cc6d23965af413c972320da4924787967b2f3a524466f4dddaff2242448291dd120e3f34c4b944f098a1304c9291fd321e581cb55807b09960b5448795551bba47cc9d490ad21965f8486198112b9a403448698a9211a167cbd38fbb21ee4dc47798dcd221d47f61e197ed2fe624326eed7f9312e08d403d82d523965fe44838905289e132cc4b992500f6503416a990f2aaa47cc6ee8c6d275230bc5b38a8f24a63dac5c98c1b1eda242489c92652c0e2d4c65082c923fa380c5518ee5228e5e9cb748cdf161a5cd4b7093931e324ebca909774ad575aacbfc990f120a241c487989700f6513c26084c509960b547e691dd2aaa5e2c858946527525f2cc08972b2fe6093cbf6821323f95aaebfc8b93321e2a3c9298905324a2d4c93a8907121e625cb5590d72dd2427ca27940d098213146508fcd23ba2d9cb4a8e7112062c7c85e858124fe664caad890d19be6044a878c6d18fe41cc9da97953026539ca90997fb2d23d14cbf57cbaff2243481383c305da0dbc06c8fbb1bba5f2abbad6bd2e4654bcbce82792491581ec4b890f17262d9c5bf93b52de62d4cb5593472c0e33c4c4b8905120e3f34bba907318fe2d9cc878a8f24a63dac5c9890f276a5bcc5a9940d1546451cb74925d20b24814636979519424824b048cdf2a4224346178b7f30264d9ca97979d2c6a4924c2b9047249e58c49368fef161a3dbab55cb0d29354826c4b8907120a243c7e69775276a5bcca06890919e241cc63f8b9316ce2d4c55191472dd2481463692531ed64974650913916fe51dcb03967f268d48164838905121e625c7e69775276a242490292f723ba1a6c9048f172d5662a4a9c95372fe656cc2a38e5112064dec176997cb1532e4c5b38907121e625c9da96f316a6503455191472dd230bc60d961f321e2a3c9298f6b24ba41649348ca131514816bfc8907120a3f34bba9897121e50340f69595289e582c740823505aa0b34826947526ba2d9cc878a8f24a63dac5c993b52de62d4c34d8aa3228e5ba492e9059185e24248398c7f23ba481424396ab25a24c749518b0d268e4e4c789974133222c74b2694e72b564c7cbf5d7f919e23bb403d869b281a32847e691dd2a5e4cbc78795371c46160c21a983b2fd6472493b924f24da58d466f8de32c6d625e48389051f9a47744859897261e240cad991352f42456cbfc8907120a47747e6890b312e4c3c48195b3226a513cb05940d121e15f434d8da72a72593421c97ef03ee5df4aec918b0ff6642416b95cd272e484c39b9376afdf5fe45b38907261e3b3cb798b53268e643c54792531ed62e4c58e97ef21ae5ba492e9059120a33c448184390d363f34c4b857d2c9a369c8b0890b23ba31ac487940d1942513c969960b28764cecb5798b325ba56ac63f94771c9a07b4a14948519be372c3119225315a57828add6ab22b654dabd0d7f9120e5034482890f121207dcbd08c1b05ae5762bd0d7f912164c3c58e97ef120e3b3c5c98905120615f48ee8fcd312e56cc89a97a116a6416c6358c3121ae5ba45b3940d121e24240fb977d2a72462cae6927f32b2418c6ce8cf122c232849b197232a5e3c3ca5996d131064f7c0e9827f2b6944d626284c12a6d4c3e48598972a72241c482890f0d363f348ee97c312124c3cad99135090e396c9038e6d25ee51c48ef5135920a241c487890b312e4214be18909261e56cc7e691dd289e3a04b0598a3226a12348ad9536a26b241434d8fcd23ba44d49038e831e2e16ccab4890b2f862424a06869b210a10e4a4288592ff21a6c48597c3121210e47e595b31f9a4214c9d91dd2a72503497b86d72a6e51c47758e272a763f64c06904d100e459c49e8dcb059a54b4a8081071f521c848ab8ee70b420c5cba65485aff20b5c0f694291b96521427e516792161b5ca9c91670856109c2d090f91e063b2cbe2530f963e5fe4483890f281a0e0498781ed285261bc04f80a12f92041cb6f821125ad4c3e4858907312e24147e6890f2f86242497b8cf1261e2d4c5c9925324ea5cc46e18c6b21ae5ba4b9a90632272306c8428c2f281a32845b38b0d24fe49349d796bd2e464e1ca978df91e1e52ccb5f8c7f2a4e661491a8f4d221d4216a9c8fcd23ba131426098112a6e5fcc33390850a8e0e0478b8e511f7e4deac4bd7f918d6242c5b392531ed6241c482890f281a32845c998970b0249ecbfc9897121a31ac4858b6724a63dac4838905121e50346508b932866132ca148c1b22723db4b1e8c2f2de649945a992751ffe2c7cb9890d72dd25cd4831932f2e4649fcb88527b921207dcbe182e327be49ec4818b1d31d6435c7da855b2dd2497463f913f289636ccbca927f31853ffeb798b5322722d9c9298f6b1726306c7b68c2f24ca241c670890d281a32847da8aa3228e4d7cb74934719e2406c7ce563daff25034a148581120a1a6c7e691dd03ee5f0c17189032c9a58f47ff855b0e6e0bb4bb55433920e625c2c0890d18d6242c482890f0d365034650944f2f423a045a9967f28665f0c4818b1d2aae45847da8cf11e6e31fc80a5433920a241cc4b85812cfe494cbd08b5324ea2e4c6e198971726494c48289070b025e845a9927521ae5ba45b39347185e33844868c6b1216243ca068ca119e20bb480d94331b76) (ReplayFast.packedGroup 6 0x13faa25d23705915bb6aa19169163a2d4ca0d8b932e065f0c4858c6b312e5bb4c5096e924ba512c618969f121e337c4818cf1308e53e4cac90632a4249dc927926d2c6a54bcb919891208d611e4838aa3308d5bb64838fcd23ba5a7c4869539121e07dcb769473280a0f6c171890f06fe07dc833917d2b9a50d4a0b8da91d494fe6bfc8fcd23ba5a7c486953905ae5c949fc917cb12f5014bfc97c31216243cb4f890d312e5e8ca93837f30fe57348b48903120e1a7cc559389127a0284a9c81f705c60f6cbe68f311fc656e4a0b912b26664c7478b95312072381477293711de601d404193a323c641fc7b38eb92fba5d2440890a52dda081c79c90c72a915d26481869f27124cccba484fd1d1e54942478e951e824a1c2945897a7125a7c48697c3121654e448781f7120e45a4481869f312e549c83382e32f9a1edc3d884fcb12f243cbd1d7f9280a0b8c050837f2f92074c1ed8f312b72528489557c3a81a5fe4ad3890ead3f5014b4f890eab27564cbfc5169920e50148b4890f2ff25034be197c931ae242a946d28d30b54cd69cd93349e6350147f18f30ab1f563ca024f219ff610d4790545f96a6517cbd18ec69b97501407683db1b95517ebfc8b5328bd372e0e894e906260d02aa1cca1281b50344835903a80a5fccc8150b9aff25014772937121713d2663696bd1e92550a849c9092272242c635909328ed4536826914d1b960b326c8d6f924913c863d78f20a93b52744864d8baff2362c6c881ff292d5016bfc940518da241ca06989705aa2d9cc878a8f24a63dac4878ca1172641cc11a93b5121230bcb798aa316a6451cb74925d20b2565460d97352272587c935989518fe65a4a978f0f2d66458467898a928ee4a8c78b98572ff22d4c5c982ed2cfe4b0c9a3831f2d5e53dc58e585799be58d4c2b924f24da3fbcb9f52a3aff2643c5479897280a41cc4838905121e4ed4a06823505aa2e4c5b38fcd2de62d4c34d8aa3228e5ba49298f6b24ba5654c4a96b312124a8ca8098a92b6644e46508c6d18fe33c4a3b857d22c25cd4cb48c2f1836587c82c926b2a5e3c3c97b807b23ba3c9c72f98ad1dc61b249ac944324ee493c936963519be0bb4b3f964925864d1c8d6831f2d5e3f640888b1ca54f109c95356b3aff231b44849139120e50346508c7f17262d9c4818b1f2d6633c4a3b5895920e24144879897276a30bc5c98b671f9a5bcc5a98aa3228e5ba4aca8c1b2c3e242489c990f151e494c7b5925d20b241cca028c6d2e6a49ac8ee9895324a1b8c370973b225e240c58f9056b24b5fe44838905121e625c9da99252c163a0448496072b2a487c9519501102233c46178b9316ce5bcc5a9940d1546451cb748c1b2c3e44e4c878a8f24a63dac92e905920e65014636973524d632848098903163e5acc9d796bd2e4654bc78796ff2ae6539c6fc512f920a44bc99d5057aff233c460d96f3154630bc483940d19422e4c5b396b329164ebc82b97232a5e3c3cb7f98bd2ae5620e93e9436a5475fe4c4b8907120a243c9da8909281a08d416a91dd1ffa0b34be492a33106523c14282871e2e536c48152a396ce243cc4b93b52de62d4c55192a3268e2e4c8a396e92b2a643c54792531ed64974839940518da31fcbfc890922725bcc5a98907281a32845c98cf128ee2c349c95595aff22d9cc878a8f24a63dac5c98905120e3f344879897276a5bcc5a9869b281a08d455191472dd24974617890920e650146368ca123ba07b4968959528ea5b5ca1d999112062c74b268f1b2676539cad58cf122d95016bfc8907324a582c740940d312e0b545b3990f151e494c7b58905121e1a6c7e68b9323ba501463f9073046a4ed44848c2f2de62a8c5a991472dd2497482c8eef03da5c94968959528ea0b34b6b943b332241344818b1d2c9a3c6c21c94e72b565d047899485263e1234bf54eefaff23bbc7148b67321e2a3c9298f6b17262414483890f312e50149da96f316a61a6ca06823505aa2a8c8a396e924ba4164617890918fe6494b058e812c0e328460d926925ee487cb0f8cf11cf25fe436b885925ee54e4a0682351d3a0b54482869b1f9a477475892631dda51c4ac08ee3231650ec24692b710563a0c81f87910f2a49e478f95011dce0b348fb904d0e666032931d7f90dae54e4a0692631dc2540477593752fe61e0c8334e7999be394470b95212b023b8c24692b7207e49e48e4950124ee0b34927904d24da6034b1a84392a5e240c58f8e789ddf241c4879897280a5034c549027aff2243475890269c535fe44838905121e625c7e6940d23ba38a47138e231dde54dc48690271c4e24144838fcd23ba38a47119537280a62a2813d3cd01b2409aa02c907281a625c482890f0d36124c9da890910225014bfc9925312e241c482890f1c4238947769985121a53d4c5b5405a80a441c371842f2b16393c8bb91d6a80b2044a93890509263f348ee98950d365604a02943b26d56496bfc9897120e2414487940d289e132cc9281f71fbd6496bfc890523ba241c7e69897289e1314260992523fa643cb558b67151e494c7b58b9318363db45a9927500f6132ca0682d5121e32844848c2f227249946ee96951ce2240c58f90bd2e62435c8398235223a5ba4b59961f28064ebc935906d2ff25aacc4b890500f6241ca2784c11f9a377473892f905aa)))) (q (q (ReplayFast.packedGroup 6 0x5fe4aa1969f120e44e45b48f5d1836494c93a98a124be499458698f92bc62a3c678960b1d022c74b8c8b9331dd6096be1890710224bdc7288f9aacdb636c5c9966d320e5ba2b36d40d2ff25f0c48381ed31a659b46359825271210e434f98ab1c8208d4899904d2f064bf4c5193cda81a5bcca0297f9120e08d403d82d707b64b44c3193cd2156591c85c4e41a81a5014bfc98252f9207b4b368c6b28ea39041c09119299e56a2720d7c3120e5034bfc940503da6094be493890afa204421c966d18d63904bb6823525a244cc9e682852539390648398c52f8639043708fe0b04b5fe4b928906a0b306640cd90dcacdb59b48b490812ff25bcc483969f318a5f0caa194052f924e24740969d2c162e4cc6d8b691eba3c2c82c8b0d276e53e4cac857d25a662cc04f906319e260940f6838125ae446410894e92b51609658e98912d826104a978f0f24ee493cc529824acdb5fe4b928906ad3b5fe4a02890d257e559cc6291692de65a7cc6d8b0d1ed249d4c508b932dd24edca7c97411b862c74c4896c12d3a59b4a0295432ff2241cc6297c3121a6294997972520ba5c8aab3d4cf30fb0e04ad49948b1b7241c2be89072f861a6474098db30fa559cbfc940d280a241cbe1843930fa4f6c34c960b1d020b5cb9281ed27124534a428e6b295218a4799914121221f547a15567aace241caa197f92f865a7c60d8aa330fa4f6cc6d91dd31a656cc97b913528e254dc95b8791306e4dbaab3c90d2aae559ac3ed4052ff25034be1890727b64afc8ee98d3299e03b41c083db2b5261bcca4890d1ca2385c97b953910b21b5ca9b918b256e5734752833d2a0261f473353dba7b6241ca0697f9280a5f0c95f91dd31a6533c076838107b656a4c3792f7329224347288e172a72421442c86d7301a54dc91b918b25be4534ae695012f2e0cf49ac95bab2936524a02580daf86241c21c869923ba4214ad984fd091a54da9edcc9131b6559ca0289072f865034bfc869927b6636c63f91dd31a656cc21c9135301a5c94a4298a51d1e18a4246942b1fad6036be18907281a5bccbfc9169318a550cb818aa331ea4e7467891dd31a644d4a0d8c91183644e497b925f28e254dc91b8e2725be4adcc069569229a540493c8b0d2f2231ac76b55679546241cbe196f32a866314b4f91692ff2501448698a52e4a44e4a0d970331ea4e7460d925f24ca31fc586979124d2587c997936732ba559c9d74ed7aace51dac6dd8db121a241cbe18ed72a724774a6992311d55480676396e928ed636e48397c331b6480443189950d32582c740933b30ca36b43df909127b24fea6d6c907280a5f0c24988112eda0bb46d6952723ba634c3dc83db03aa1cc4952919b27b63c5cb4893cb0c75636e48397c32402218c4ca95270d324774c69960b1d0216dcc3288110926636c31d890d1d2e0bb488a988fa80a623c3dc54439a02510c41494aea4034804be18907318a501499d8439210a24348e881d53065480648397c324021a649ed8f992d22241cbe1952723ba5d4c3718f22a1034204a02516996a65bcec6296f2ad3f631461757c392126316a0697f9318a243c0fb97c32d3e24348b4890305c6569c9f0890b049e241cc6992151b1202846d2934b0ff6427472890291e2a59641bf81d3098236f4c9d91c0a42b5034bfc890f27c2093490a58c5aff250148b497c3318a4e2448189070d3e15f47479335259e243c0fb969f28b65fe48b497c3318a240c81489070d3e62ac49e890f03ee01eca718daf05c640b2a2dc90b05c60dfcbe481d307b6516ca15934d1fad6316a0697f9318a635c48558c5a2d2240c483869f20524cd4b4f8e512cb35fe4171969f121a54e448781f72f860dfc0e9945b1b7a59648de88591c2e4bdca1597f331895b9e5869566af875f0cb73969f2f015b9eb7390672dda3c1cc4b8b532e065f0c4858c6b121e2e4cc11824f308e4e74b7495b92d125cccc78940d172645a458e9703273a5ba4171969f121a54e448781f7120e240c8ee8fcd27f2575c8be8c1b1d021b5ccaa96112d02367476358f1a9f263c2adcd405121e5f0c48583db03a60dfcb4f890d2a72366407295b9066e5734ae786d72979608ea06890f05c6625c0fb82c2adcf5b9c83396ed16a65f0cc119169163a5c0c5c98903161a36748b08ecf2ace5b2484f96e92ab645a44818907087215f434f8ea718fe31ac485969f121a4144bca8e2b1c5e3d849c690cd10ca5704a855823aa8654bcb4f8cdf2a42537c6789634adcf5014a0697f920ce0b8cc4b890f03ee5a7c48696e70106074c1ed98231ba60aac12792371ff9419ebfc940d312e5f0c485890f03ee5a7c486952720ce1eac91b8ffca0cf5f0c485969f121a241c48796ed1022549c8b489030872625ca9c906729a6573491897f9281a5604171837f22d2240c34f969f121a3e6c27e8ee90f5a3cc4a25521586fe550479858f1a2d22c74481989131e1636ea9c91dd1f9a3b0cc6d923122695bb6c4b91692f86242c487890712065a7c48696ed19fe3404b7396a506a60d442169215281a5fe4a02890f2d3e2434b7696e719fe34041a9989703ee0b8c04181d307b65284c11824f055648dc1635215a81a5fe4a93969f121a54e4171921504e21f0ca255215a80a5fe4041818b00ea45a4481869f242a4dc499984c50982640c83387b10f6e) (ReplayFast.packedGroup 6 0x5bde63f96f72c6e243466f8cf130ba3d749af8d9d280a5034bfc92bf0702533cad4986e9b3b2c746ce535f95464d7a7aed8c52102241c8b4869f2cda4cd4c2e8b691eba2e4cc8396e925b258dcb7b8c6b12163664bb294f89b335014b4f95432f86241c4868d951b32039434f843919e254e466f83db18fe656483195210dae394470b92f72dd65fcc7718e2b0b9a52f49c794c31f9660226ced16921025bccb4f98c52f86550c4858c6b16d23d745c999072dd24b64a7c995920c654846ce98912eaa5b047a298412756320ca9794bb2fb16176483857d2c6e2434b7b890b2cda3f34ad9985d24ad5cae48391dd1f9a5caabaad1692f865a7cb79954318d6242c5b494f932b2418c89c95212eaa5612b1bd40d280a5fe416b963724ba62948d2525d85da0dbc0f69198ac6f5034b1b97f8adef409cbfc97c3120e5bcca0292d125ee5bdc2be869f2f6201ec95f966d24ba638cbe18907281a5bccbfc940501ca062411a933525ee5fcc1ed81ed2aaa60ec738970d2c76629c8d1827705065324c5a83532b5a260419b525d920e5034bfc857d0d3e4974c1d9428a04f5034813525da80a5bccbfc91692a865a7cbe189072cda0b5c11a869f266a4bdcbf98aa3269249d492d92d12dee641c5c996e924ba44e467883db0afa5ec45479161087241cc03d92bf2ffe3bb409880eb0602574ca158ee3161a5d947bd8ff529f261a49c48e8f1dca365c72c937301963d7ca5285072dfa4134788916d2fae31b470b92e89dcb5014bfc890707b608d47d88ee5299238049e78fcab0d35fe4a0297c3120e4b4416b823525ee5bdc03d92bf0afa1a7cbd897ff026203ac7bd966d266a3bb4a15830110b20f6c21c986927524f1c88897171dca5a8c3a4959730c55bdea0296f32ff2241cb3682350d3e4cd42be97b100f64afc8ee8fcd22d65bdc7f3969523fa5ffc88890951dda527409890ab2a2e44d4afb4e43a2d24d2493a8f5b273a2e4cb74566d920e5fe48b4969f2a866314551934924ea59b4636890b2ae663d49ce8cf11c8631fc83998db27125c945c98c1b1b865ba478d93af2ead636ebfc940d2f86241cb36890b1c8608d434f843931b6634cc9d98b303da44cc803904d25fa4f34bc158b3a2d25a7cbe18907318a550cb36890b1c86550466f890d20e631fc6788aa3269249d4ab998f5273a496cc6d8c6d2c163a0460d913924be4994bca952117264b4cb7498b31cdd390e48397c308721a7cb36881125ee5014be18907281a5fe4485807b05aa4afc11a95411d3a24347f88f9b1dda48c472192b3292e5664bef9564aae75fe4a06966d121655cc0f6947507025444a679404aa2356a4c375573920e5f0c8b498c52d3e550c89c8aa3269249d492d8b9318363db493298db0d3e5ec4547966d18da242c5869765273a5ba4b9a961f1e3255cc48391692de65f0ca0297f931b61a7cbd88a8f2eca2e4c551966d121601ec16a94f92e7e03b41c09511291e08d41ed95892ff25034a0282351d3a4afc16a8d8b1ffa4acc85a9202ab1356249b95511aff2550c6788ab51566032ca88996927ca54bc9978cdf1e1e3fbca1b5573adf24ebcb91957319e2402aab9d543120e42048b498c52f8654bc78792f715461a7c21c881119e24cbcb7f8ff12ae63e6c6fc981f2b66421cb188b690b6e3dbc8e886e12e75636e2be8906acdb241c2be90812f86241caa198c52d3e5bcc8b48cf1154659b489c98db16d23d7460d969d24a649d4c50925f24ca1a7c21c98d3161a578c97b885931f22a3cb0f986b2a82337c7288e17329261fcbf99581304a4b7c93494432a4249dc927926d2c6a54bc5c99672b2935f0c483986b2a822c34678869f087259b4b4e98db32925fe4a0694052f86241cc35823505aa5a74b3688590dae54e4c69960b209a3a8c1669389314a540470b8d8d297a4d14762918aa68b241c34f92d3200e168438e93451d824392ca4d94922d25bccb4f9543318a5f0c8408907154663e489c8b691eba306c92992753142497c932926918fe587caf18a8f1eb61b5ca9c98d32c163a0466f8e17297a54848c58ec52be63dbcc5793af228a54bcb7f998d172658c2aa0d40d2de65fe4a0292bf046a3a74aa083db1e02629475883c326ba4474bb88ee122f20b94a3f80eb030e4d441ab833cb0d745a4840969f120e5bccc6295432f865a74b368aa3161a3d6cc6d98f910b233c489c8b691eba306c92992753142497c93286d72a72582c7408c6b2e6a61ac9bd881118fe559c66f9337315e5e1c84991c9254d4dee8b490812d3e241cbe196f3318a550cc35966d31b62a8c58698f918d65cd4b4e8f5b25ee33c489c8b691eba306c92992753142497c932869f087254e4ca48c7f26f651c4ba2956719be62bcbc3994128ed559ebfc940515464afcb36969d31b6559cc77537b920e61ac551966d2d3a54e4c6d8e510a8e421c176937b1e2e65f4c775949af86241ca02940d2ff24bdc95f953931a6549c7f88f9b304a462c77698a50f564acc91b8ffcb0d75f0c48392f70d3e10e4b4e923130fe61ac4088f9ab0d74204b4f96f322d25f0c48397f9280a6314aa1969d2cda2164c69986b246261fcac092f72fe64b7ca2198db16d22a8c5868f5b268e63e467892bf22723d7460d925324ea628492f926531de0e045c994cf2b52652466f8f9cb1df5bcc84097c322d2)) (q (ReplayFast.packedGroup 6 0xb548e5927d22d25a7cc6295432926242c551934924ea41cc63f904d18da2c347218f5b1b863b1cbca99591e8a5484cb492492a5e5a84a6f5493a81a5bccbfc94051216243cb7a911d05aa01ec11a91cb04ea09cca498cdf19c20c3418f83292b1a5434af38902a09b4134c6291692d3e550c485890f2b262a8c9a4927520e631fc636927d161a390c7ad8dc31d8e33c4bca995932d254bcb1a954119bd58d6aa195212c6a537a93ed40d2f86241cbfc8d0119fe242cb7a911d04ea09cc150829d046a5dc4172807b05aa406c1a9890d24fa641482c9218a09b50348b4969f2a866314bfc89072f86242cb7a959315464d2493a911d209a08d4bb882e520e631fc03d82d518da515c8e5890d19be0f046788b0d1c863d6c6e18ec72f2a6564a9099692a5e58d4b7f94df249233fc68093ab21ba5be4ac3884d06a64e540cc97732221564eac997c3102245a4b4f98c52f865bccaa197f9280a2c347b4927519e2243c6368aa31c863d6c6e18ec732b23c64c938eeb161a46e4bfc91692f862a8c05780ab151e2acca448ff11d562c7a775ceeb2ff2503448796f5121607b48608eed292d3baeb7c8eeb1fe25c8c2148eab2a5e2a3c4818b1f1e1e59447f79277249e49b4b1a8cdf299e56c2c93d69f22d25fe4c6297c32a865014b798907161a3da493a8aa31eb6370c636890f1c86656478c84930d365bd4485807b05aa649c2158f35007636946d18d9f2df23fc442c97231d5654bc7dc8f0f02de05aca28914f30e2337ca0396352d4a537aac9c9072de65f0cbfc94051216243458683c32b265bd416a890f15461a6c176986512062c7c076838128ba5eec9b99651151e55ac743949f30fa57a412092bcaf775014b7997f901b65eecc3a5865af865bcc48397f9121a243c176890b07863f34b7a807b05aa59b4c32972922d64a6c85693a923e6563c7dd85191f92036c9f798712cba4dc2a86c9071f9a59b4a8651b9920e6314bfc97c3121e0804249869b2dea242c16a8ff110b23aac48181092372527ca4090052f7e1604bbc8547237a1464bc7917f1f793cd6bfc940d08565bd4487890b1dd607b48608eed292d43064838493121e4304a06890f03da5bd44858f351b1666447c050c1920659b4860950e9dd75a7c8b498c52a865f0c483940d161a3da493a8aa31eb6370c636890f1c86656478c869b2dea242cb7c8ff125ee5c8ca978f0f1d56240c7758907281a5bccbfc94052f863fc47558b1f10b21a6c5518b0d2dea242c03d82d51dda1604bbc92310a8e3dfc2d497b105922a3cb2897012e765f3c75782792b313bae77195812a1e3bacb498e812c16362c8e4987d1db13aaebe189072b663aaab7ad6f5217a15f448350bd92065fe4a0297c3120e243cb7a90bd07025f248ab93ef30de16042c18ffb23fe243407693890142027c485807b05aa08d41ed94f7299e595485a92e1051609ec7e4960d23965594acc814d207246048d0884f10962114426944f2d26575c74097acb0df241c8b497f9280a243cbe48aa32dea64645c9890b07b615f44818b1f01da0e04586973730de3b1ca2f8b2f25ca2a3c94593dcb0df241cb4f9543318a5fe4a0691692dea15f45518c6d17264d2493a99191b86242c8398c7f2f2a240c8ff8cdf2a42243c1c0939d2dd242f4cac99692a5e5e74924986f2df15bd648394052dea1a7c98e890f299e240a98ed7f9120e5014b7a869f120647fc48680a1121e4c7485a9125151e4bc47e4868332554496b7a89072ff245a484097c32d3e6314aa1890f013e1a7c48195a9263a2e4c551934924ea2c7cc8c8dc318da1a6cc5096e929f2656478c91ff19be54845b49124a3ff5fe4a0280a1013e47fc48756f5aff25014050809f121e5bd4b3689031e92241c9c490072bea1a0c54755f5a80a5fe48b490812f865a7cc6295430142243cb7a966d1206027cafa8fed19be2e4c551934924ea2c7cc8c8dc318da4e74b74983b29f2656478c952116d256a4892931c9e9324348ffd5931fd9449689291ff183658c489c93af1bf23d22c1dd1692de65fe4a0289072a866314050890f2dea59b4481809f2bea3fb466f890b307642d485795a9263a2e4c551934924ea2c7cc8c939d2dd2370cc699389200e31b4be48381224a455c58697350d064b4cb9b8f19151e5484b9f89072f865bcca0297f9121e4bdc48183811dda4e2448588111d865a4cac591e11ff6527cc4294ed20f206840b5907d1c1e42ccaa592d5261a11f477d92830a515cfecb4952f2f3a4924b7c945fade6517cc16973eabeb501448796f52cda533c48156f5920e6314bfc9169280a2a8c9a4927524b62e4c4878c6d12165bd4afa8fcd121a6284b7492d921564c749cd8c7f20e65e5496894f9299e63d2968d69f2a86631466f9521121e31b4485995932d254bcbce92d11b2142aea0296f3120e5fe48b4969f318a550c485807b307642ac551934924ea496cb7a8fcd31422e4cb7492d92bea337c48682d5121e31b49cd8c7f20e65e54a908f5d2dee3f044818b1f26e65ec4c8c8a8f29f2522ccac91e532fd3d768b49543318a337c636934924ea496cc5092d9121641cc63f97952a425cd4cb4952f2f3a49247ae96f8abeb5fe4b7989073076242c03d95932be94e6e48396f5120e5f0cad7939b23c13d768b48b0d1eb62e4ca7c585d920e5f0c34f933523c1) (q (ReplayFast.packedGroup 6 0x550ca9753aba7563c6a932d69f24c944e689c97c29f9b3f3448353359dda1b5c78d5825904e3c6a7f8d7c3120e3bb478d8e27280a240c34f84391fe26092b7bcf1b1dda241ca0289032cda5bdc34f9335251a56bcc2e5405a80a5fe4a06957306020bfcbe483812b9a389c95f94292b524accb148ffd2cc6241c77697c32ff23c6ca9c87fb0dae385cc6892372d4e53c2ab9d57303da0e048cc91190422042408396deaae73bb478d97f9280a55cc92988590dae4afcbfc94052f8654e478d83811c4e53dca6795a91d4a5404bcb8fa91cfa5342ab9c0ed2809494e92989072ae61a7c4838f1b1dda5f0ca028e271ca2385c97b93352fe662c47715253aff25a7c8b49543318a5f0c4838eed1e36306c5c9925324ea5cc49ce96e92c3e2c7c6cb8d9526e64b946c995e3151e389c728913924b63db49328cdf161a493476393af2806384ca909471120e4bdcbe15471a8e22a8ca448f3f2e4654bcbce998d23c233c486a9882adbf5fe4a0292bf2dbd389e17694051c4e43b4be18907280a389c6cd8d97120615f41ed90a90396607419c976d1e2e5b12713ce2730fa240c8b097c31e363bb4483966d08721a7c40892f7313a616c7128f9aa2c33c6c77697c32ff25014483987d1c4e0bb41ed8cf112064584b36935d2c6e578c54784390d3e4bdcc4e914b2de64dccbe78fcb30e9452e78d8eed23ba5cac8a598109c4f5f0c7768f1b22d24204a0297f930fa5c0c481966d1c4e388cc248ff130fe1bec9c7924b07b658dc67881d516d2628492982ed25fe4dcc8b095232a122a3c9a3977b2de745a4b4f97c32a866314a0296f322722c74a0d97033142306c92f926524d2587c5b489032cda2c34b8c93af32ba4554a978f0f1d6e66345519246aa733c6ca9c8eec9e375a7caa198c522d23c6c63f988118362e4c7808ecf2e064e746e196e924d2587c997919118d65b9c8a251919dda241caa198c522d22e4c78097031d9e370cc408f1b273a5ba4934932f19e2240c2be91912036306c4878c7f19c22434b9a984b26ce53e448397c31dda1a64aab4f019e022c345518e429e0333c48b497c3280a5a7caa198c51e3624344878f0127e644e45c9988118362c347b4927524b63db4932901b19c249a4a9094372a5e47a4a0694052ff224344878f012c4a4afc9599662a3d331acb9a91e92d113c06a0294cf121d406e80d890cb103243cb1b890ca6bb5bcc8b48b0d1ed249d4a84939d163a4d74c404f1b921e5a7c8b495431dda5014c62940d2ff23c6c6358b931e025c0c7678dc3276e4e74b74995920c624349979723314a50a4b7c4f01aff250144868f012c4a0bb40768381257e4ec476e83db314a533cb2a94f725ea4fcc13d828b29fe3a6c84b8df72ff161f6bfc94052c4a4afc959838105da61f46e59198a76f4edcb9b8b0d29354ede8b48b9329f22c349db5737ae6e241c77697c3318a3f348ee8f0b2a4e59b48c3950d1b4e490433c95cd102210e4249988f0f52445443191d0ae6f2c7c8b489071dda5f0c5c98b0d15465cdca2f8ec7151e572c9d699052d213c2e8b48b9312062c74767916126ba3b1a78dc90d1e363c2c4874f1ba2d2243c5c98aa31e365014c5282ed298d3c2e5518f0b204d531ea0697f9298e5012785d169280a5a7c4838b93121a2c347b4927524b6390c785955b2e8204c4b129889293a240c60d857d0d3e40a49d78e8f151e5b6a813caa3204e3df48b4969f281a5fe4a028aa3172624345868f6924ea496c7218f0b2ab65d0460d93af05da4474a0298a512194476b6d8a8f223a40a4142965512053df6a02890d314a5fe448382ed06de07b403d82d51efa3dfc01d8fa726025e2c481869f200d3df6a068f7ca04f45a4b4f8b93161a3da493a925b1c863c2caad9741204e306c9d7890709662a3c9c496dbaf86550ca069405318a4204bfc9169121a0bb489c995d1c262c341e1807b05aa4cbcb918235223a09e414282872db609acb2a92ff1bf206d44818b1d2c624dcc8b092429ddb3bb4487954112153bb64868eed120645a4a0697f9280a243c95f96f51216362cad4907315464d2493a98a117265ba4b3b82d51ffa4acc11a8e9d216a44747ae971b050e0a24ac8814d23413bb68b4940d2ff2501448792bf2dea242c16a8ffd25663bb4b3b907315464d2493a98a117265ba4b36985d1eb941ce5c997f9281a41cc95c92e516622cbcb7a890b00f60b548b089032a3204a411a911d05ca5dc47d898e7239541ceb7997f9120e3f34b7a890b00f60b5448790732b660f0cc5c966d0d3245ac2be958f01b6540cc675073a0e65fb4b8d55b3920e5f0cbfc8fcd2dea242c03d82d5121e243458698b92cda1a648b5857d2b665cac9758fe72a065bdc71d8a8f215a560455188590d923d7cb51982d26b562e65868b1f15465cda975c9072e561a647e692eb31724c0c8b895b32b014d76586924cae375034bfc96f5121601ec16a82352e364472bf6d0732f86241c48583c3121a3f348ee97ed280a5034bfc890b121e5bd488e8287050a08d495f966d26ba240ca5c92b2afdb62e4bf6972b2fe648c42628f20a0e75fe448397c322d26314aa196f5121e31b44858c7f20e62a8c9a4927524b633c493e97251836646489c8f6d273a480293ec907121649f41e1890d0d363f348ee97ed246261fcac0930aa4fb5fe4485823500f6) (ReplayFast.packedGroup 3 0x90f17265bdc60d969f280a2a8cc7a89032cda389ca7c8e172e555a7eb4f8cf11c4e337c7f896f7280a506cb818aa331ea4e7460d925f22724994b7492692a42587c63f8903266a59b4cae92592a5e5e74a1b98c519fe34049d5908106a64184a5d8eeca0c3418464196bd18d645a45b491dd1f9a54e48a5982521863bb2c12d82508424034be15169a2d260bab95d72b1e3553e68b494f8b18b6314aa1998c9c2f3bb44838e172f8549a6c629268aa73241ca9c9188a83745a4a0d569fad3e4eba830d54320c15c0e8b49702ac3f5a7cb0f539da2d24e72840d0812c615486aa19520aa5f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000020008000000004000080088000000420100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000020008000000004000080088000000420100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000020008000000004000080088000000420100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 58, 87, 91, 103, 122, 159, 173, 205, 230, 234] 0x44000002000000020008000000004000080088000000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

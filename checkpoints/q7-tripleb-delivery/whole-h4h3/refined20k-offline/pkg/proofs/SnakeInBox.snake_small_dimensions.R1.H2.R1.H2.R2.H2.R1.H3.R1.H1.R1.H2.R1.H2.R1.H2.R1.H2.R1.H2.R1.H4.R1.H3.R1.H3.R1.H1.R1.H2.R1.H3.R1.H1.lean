import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb956b236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12363f272)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xda1ac2682d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe45c124e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622bc568ab)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x114e2226a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xff5f73ec)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21a433829) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdedb624c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x109145) (leaf 0xf95eb25a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11e88c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13c848)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe9dcc252)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb155b2b4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11b62f26e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbe15c0f817)) (.fork (leaf 0x18622c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd159b244)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x137e684ce)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0xdbdb035e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c2b847)) (.fork (leaf 0x15e27c4888f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613266)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ea1b)) (.fork (leaf 0x10a175) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf55e3258)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126e46274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe6dc638a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcd593242)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x134e624c2)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2bc4f88f)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x111e1c436)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x6704e)) (.fork (leaf 0x1021e434859) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfc5f13e0)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f88e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13d8ca)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021c434851) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xeddd4254)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x132834)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd4da2246)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13ae6e280)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1a433863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12581a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x20230440841)) (.fork (leaf 0x10e18d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1338b6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12c8a8)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x125643274)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe5dc4250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17a2ec5a8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13683c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14620c11803)) (.fork (leaf 0x102a03) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcb58f240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x133e604be)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe05b924c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e440879)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x110e1a432)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12ce52278)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x108a0f) (leaf 0x148860))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12a824)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb355f2bc)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1388c0)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x106605262)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd2d9e33a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1408d0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21a433849) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xdcdb2362)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x10d18f) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc39867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc05792f0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128e4a276)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xde1ac2782f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe7dc838e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc728e3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13783e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xda1341680d)) (.fork (leaf 0x2022043f841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcf597242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e664ca)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43584d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe35bf24e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c4f89b)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc758730c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10613f) (leaf 0x12b826)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11b806)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15626c45883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b414)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13be70280)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe61ac31843) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xd95ab248)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2b44680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ae0e41a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf25dd256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba56d236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a8c4)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21b42682d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128820)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec578ab)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11562326a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11620c05803)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xffdf83ee)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13365f4bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 18 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf61cc35863)) (.fork (leaf 0x14224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110619430)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x4f01e)) (.fork (leaf 0xee19c2b837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12e8ac)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc357f23c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12be50278)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeadce252)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb255d2b8)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11c63126e)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee15c1b817)) (.fork (leaf 0x18624c41803) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x105e04262)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd1d9c336)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1386694d0)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 38 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102139) (leaf 0xdc5b1360)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e27c4780f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14266)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12d82a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13b8c6)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e23bc758af)) (.fork (leaf 0xde1ac3382f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe75c738c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728e3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11862926c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x102dfe3fa)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xce595242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13666527e)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f897)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1358ba)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x73066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf23e2)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc6d8623e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12fe5827a)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc29833) (leaf 0x149862))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d53a8)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x139842)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xee19c1b827)) (.fork (leaf 0x13623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x108e0a264)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd5da4246)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13b66f280)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d2394718a5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdb5af24a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbe15c27847)) (.fork (leaf 0x13e2444788b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12266)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf45e1258)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125e44274)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe65c5388)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3946a8c5)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x116e2626c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12222408809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1346614c0)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239464869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc4087f)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11161b434)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5d03a)) (.fork (leaf 0x1021e43a869) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf025c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc4d82302)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12de54278)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021c437851) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xecdd2254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e635270)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x107607262)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x123896)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13a66d280)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d21c434867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xdd5b3364)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23542c855)) (.fork (leaf 0x12223c46889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc157b2f4)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129e4c276)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac5786f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14785e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3cc738e3)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11a62d26e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba1540e815)) (.fork (leaf 0x12622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x122894)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1376674cc)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1b43584d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe3dc024e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2dc578a7)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf05d9256)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb8569236)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12263d272)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c416)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x124898)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x141852)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d639c71863)) (.fork (leaf 0x1c61cc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd8daa248)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44888d) (leaf 0x185703604))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb9d6c236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13a844)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe45c1380)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x17a2ec568ab)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x114e22442)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf825e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21e434867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xe214427849) (leaf 0x110619268)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e82c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc2d7e23c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13c8c8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3384f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea5cd252)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb1d5c2b6)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11be3026e)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14624c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13866927e)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0xdc5b124a)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xa213c2684b)) (.fork (leaf 0x15e27c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10d613424)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39867) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13b846)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe75c7250)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8d3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x117e2826c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0x2022043f87d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13f8ce)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf61ac2582b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe25bd24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3545a895)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13583a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6a054)) (.fork (leaf 0x1021e434839) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf225c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc658523e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12f65727a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xea1cc31833) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee5d5254)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde19c17827)) (.fork (leaf 0x13623445883) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1328b4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd55a3246)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13ae6e4da)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c31847) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12589a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba15426845)) (.fork (leaf 0x10f18d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10c611266)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1d439855) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf3de0258)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc35867) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe65c5250)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1368bc)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18620c21803)) (.fork (leaf 0x1021f43a86d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcbd9031e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0x102169) (leaf 0x145e84506))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe05b9370)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023f44087d)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11161b268)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x5b036)) (.fork (leaf 0x106a0b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xc4581300)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12d653278)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021c437869) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12a8a4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11a804)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11de34270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x106e06262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x123816)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x139e6c280)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 26 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21a433829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xdd5b324a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x11018f) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12964b276)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129822)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1de3ac738e3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1378be)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2022043c861) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x122814)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13766727e)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b43582d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe35bf37c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d4568a5)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc7d8830e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13165b27a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3545a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10813f) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb7d68236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15587a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x109e0c264)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124818)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be704de)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe61ac31823) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd9dac248)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x133836)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12c828)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbbd702de)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124e42274)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b42682d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1288a0)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x115623444)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1005f93f0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e6027c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a472869)) (.fork (leaf 0x1d21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c440871)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x110e1a268)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5602c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xc357f2fc)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c651278)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeb5cf252)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb2d5e2ba)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x138840)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x13224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x105e04406)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd259d338)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x140850)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xdcdb224a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb215c2a853)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023fc7b8df)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12d8aa)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xbfd782ee)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128649276)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de3ac738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe7dc8250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac728e3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x118e2a26c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f861) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xced96242)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x136e6627e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe2dbe37a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee35c5b897)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x79072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xc758723e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13065927a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc29833) (leaf 0x159eac292))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xeedd63aa)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6d66234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1398c2)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x620bc1682b)) (.fork (leaf 0x15623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b264)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd5da4346)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdbdb024a)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xde19c27847)) (.fork (leaf 0x15e2444788b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ce12422)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x108175) (leaf 0x14b866))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x126645274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3384f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe6dc6250)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c668cb)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11762726c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc3d86f) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121892)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134e6227c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239454869)) (.fork (leaf 0xf61bc3584b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12781e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3345688d)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x111e1c268)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x6604c)) (.fork (leaf 0x1021e43a859) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf03de)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11f80e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13d84a)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021c436869) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xed5d3254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x10760740c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd45a1246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a66d4d8)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12689c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x14224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x14c868))) (.fork (.fork (leaf 0x107145) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11e80c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a64d276)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1478de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe95cb252)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xb0d5a2b2)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11ae2e26e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd0d9a244)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x137e6827e)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe3dc037e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c5b8a7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114621440)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13e8cc)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a864))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf0dda256)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb8d6a236)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122e3e272)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1622bc1882f)) (.fork (leaf 0x19a2444688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1418d2)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ca228c3f708f5112e48c8482886b1a5c45543f387e633e2219c3f319ed10c640e881b11850fae1f588b0885f1c8439a442d8b1e24c42c841e9915607a4454869d0d2d106e45884530621102e04e815d88d205721fec6370c76230a1f9ccf303ea33d21f7c62b128218b2102cb1d040a2c7a11fc23f11590ede1db88b2847708ec45643ed8dce1aea1f4c72110710c4e18988b0848b091445643e588fe22da1f1c2d3059a05c203ec07d0a9622ca1efc8a70a0618e430143cd82aa10321e5c245120a08fa1dfc39f073606121dec3f7093e11ea1ddc7d30fae230a1dac78b07690ee63e387c111850ede0b38775076b1e3c0c443b3869222ca1d6c8ab0946023c0f94397894611ea1c2c74f0ea605f21b8c47b06bb0d141a1817082cf22cc3b881670ee90d2e45183d300f203821a4c8a307a601f4070433f867e0cf40b8432f86320c7c0c243279a2a3492132c26517010c8e1328b7e860b09945be430384ca2dea176c26516f1080e1018a9285d7080c54842e784062a3a164c20315190b1e1018a8a8423084454242c584222a0a161c21115010b061088a7e857f084453e42138426299a15ec21314c90aee1098a628573084c53042b78426297a15ac26f14090a8e1378a02851f09bc500428d84de27fa145c22d13c5097e12f89d28513097c4e8426184c22712139c261138508564da8273042a269a143c27313450a164508516850722742834159913e05620a1c89b0285025e44f809680ab227c02a427f9162114c13ec2b3061509e62ce859f1185013e02786ef0b1109d60c785450eb214fa138cb93172a0ad4458426596ea00045bb42498d361a7434f86a103121d143a488c2846f01e403a4219900a201c0be40958abe0254455421394b6065452e421194f229ec0abc5bd0b7e22ac0ab88b4841729a44788a6a83072a5454b81830ba6229a101ca8703622a22005c00b148228ba005c275042209bc503826b13f209944f4825f13b209241058213043208dc101800b1a4634844b4400b801625da101c203130908de11b898e843308644ce4213842626b2105c20b1379092612489ca842309bc135822d04be098450d8a1d141628144fa89f713da27944e989c504e2085410889a5134e26844ca8103132509c64da89b104e109d650f8a2c84e709cc4c8818d132509ce108899484e31604452426f93f606bc4fe426b845a09944f3422d84d609bc1168215042226dc4dc89b1134a269c4d089950202264a137c261138d09ae12f89d484cb099413082491391099612f89d684c326fc00189c084bf27340c789ce8493082c11689ba8417084c10589aa84270864109899a843308dc10c898c846f08dc1248d211a3e259a124c00b12e908de1018982845b082c10a89a88417084c105899884270864109898a843308641168d1f1a3a2592116c00b12e508661018980842b082c10889968417084c10589888427084c10a8d1d1a36258a10ac00b12e1084e101897e8423082c4c382110426346468b895e8427002c4b64211840625ea105c20b0422346c68c89608423002c4b7420b92fa080e44f89788017226c4b54009801224b400541ff801224ac00541f5801224a400541eb8012249c00541b3801224840054007801224240054005800a234c00341b1800a234400341af800a233c0034003800a233400340018002232c001419580022324001418f8002231c001418d8002231400141899142227445f4185913e226c45e417d913a228445d41719136227c45c416d911a002a0b5c7e3001505a638b800682cf1c5400341658b92001a0b1c5c7000d05862e28006827b1704003413b8ad2001a09cc567000d04de2b28006824f158c00341258ac2001a091c53d0005048629d8002823f14dc001411d8a6a000a08dc531000504662968006822f14ac00341158a52001a089c527000d04462928006821f148c003410d8a42001a085c51f000d042628e8006820f13dc001410589ea000a081c4f300050406278800281ff001c277800481fb001c276800481f7001c275800481f3001c274800481ef001c273800481eb000c272800081e7000c271800081e3000c270800081df000c26f800081db000c26e800081bb002426c800a81b3002426b800a81a3002426a800a819f0024269800a819b132c00440bf8966002205ec4b1001102ee2578008817312b400440b788de002205ac46b001102ce1f9800881630b2400240af858a0012056c2c3000902ae160800481530adc00240a7851e0002052c28b0001028e144800081430a1c000409b8506000204cc27f0011024e13e8008812305b4002408d82d60012045c1690009021e0b38004810b0594002408182c6001203fc13d000101ce09b800080e302cc002406f81620012036c0af000901ae056800480d302ac002406781520012032c0a70009018e052800480c3028c002405f8142001202ec0730001016e038800080b301bc000405380d60002028c0690001012e031800480930184002404580be0012021c05d000900fe02d8004806f01640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa36181828d0abe2d7a146c52116d90a2614482e704c229c4161428983062a72143c28705920b0415c8a6e850f060c54d4273851a13cc27c828904e60a1c29145b58b6a22a2312cc5318a2189462883d518a518963e488b286e322dc24e83708aa330c461984dd0aa1150e45681810a4d14fe0c785430a7d151e0c785470a7d14de45686e70a7113c645a849d0a6d12b600084f0882f215c45a885d095a105a311c18f00f20cdc03a413f832a061c0a8813e83d307740f4427784d209da1a3c8b7068e0e5a1dec3bd116d186e31f81cd148e29142cd85630256228a13ac5790cc609d2035c06b00be0e3a30cc06100de0e3a306c7b512721ef2120c8ad08e623ec120448591521a14499868288ff22dc242890508fd120e24188b688f711ec45b460b890a22da206c40d1169181e34a88aa8c071a4445546018d0222a22ffc67f115117f634988aa8bf71a3c45545f98c06229a266c1eb10c107fe0ff84cc81cb039445145ef8d7a22b22f0c6b9115915ae0d7856a8bbb1dcc459415982ae056204bc095012d0a460008290836706cc3f245d78e7a22ba2e9c195027d0fd60d983f486e70dcc45945cb8362172a2e4c18f00e9037e06f88a281d303a445140e181c2228a071c0e31145039e07388a285eb0bd44574029831a00a2179c2f3115d0b2e00282ca881f103c45a4415882e22d2209c41511690a0620988b482df06c40b741a5834a229a0d0c1a1114d06760ce88a68347068c45341f783ee22aa0fcc1f91155001e003828083f707ec455430d861a22c217ec2fd115d0bee17d88ae85ef0bdc45745c78bfe229a2e2c601114d170e2fd88a68b831cd445745bf83fe22522dec739115d0c5618a88b086170c2c4584009801222622dcc67d115116ce43588b688fb11f445b45ad848222b2121c24311590f2e1e588ac8b1f163c4524593831e14fa2c8c593114916262c488a48b1b1644452458b8b162292282c58d1149134635d88ac85771adc456428f8012134201ec419083e230201dc03d007622bc28288a684c30aec1478a51143e22945178a35144609842d4ca090aee282a147c28f145d067e0cf88a68b4f0b7417181708b3f22d425288b502aa09aa2cec7b3129e1ee22c3cac90c7a2b2a291c52313650a3e1478a388a0f141c67445858a0e339a27cc4f913bd13ce27989ee8b071cdc457457f998a331c2bf84631169160622e844f118115fe6628859198d0c865f3832117d115f658e86a3163d15a661887911865159e58e86a5163d159639582df0f69158e32381d50312158600281848abf2d6c1348b588aab2cac5968b1d163e2c444838b088aa31e7c461454b8d1a22aa17cc2f9115d14f637386b68a77000419984f08a7315d435b445b88b622c229bc2b3082d14d60aa84148a6722ac252808903e514c60a986e1115514be3c68789118514b645180e911ae03920bbc45902ee10da295c7250a021cd2294c5d70bba05f2284c8910a1109a637588ad04d222ac37a88a48a4f22b41268472847b22b4126823d0a4b079c0f2817089f715742c444118b7618aa188c51505470c44458428b8bd617b40be426f882222d2135c46109b108b60c684fa8427179c2f0817c84231d643aa817c84170e741cc88c084072f9c1968be881a71edc4a887b28017082c29282030422097c53b821305460a2c005822d04d609bc52b8a59143e149c5048a4513b6034c451452793c627dc2938a0b148e27b42bf88a48a4f28144f98a03143228a45178a3c85170a2c5098a1f144d0a8e50f82a3145228fc0058a588a4b060c550420b956a2acc2928aa304162a92292c25f14e60b1417582bd83062a7a12fc2bd0a4a0a3c51f825f054628aa292ca55051e28e4517428f84be287c5134261842a283a12fc2150516285210ac28f0a4a149c12f82610a460852293c4f913c1149627989f08a4722944d88515135d14865b3800716d1147e5d08005174514765d7872b1761145e62e83eb18bd143e2878cbd109e32ea287c8af0a1e32ec4288cbc8a1f229c65d84491979141e67284d319c513fe68281ff1a0d0ad668680091a1d0a8e1458a19056a13cc13589f485170a8c27f84f9051513fe27989f289f3276c45489dd00fa228a0c1ca95030622b42f78a9683e707cc45544f78b6219f227ac8ab0b761b8434a44f393d602544f644f1855a0b7414844ef89a6218c24244ed8d0622a2275c5b10d0513a60ab80950d1607ca273cc9f083a3282272c76f1165138e33d88a883af075c460413d8c5604f431744e1915607ec0f98089030a081c10088c089bf2c7458f86b1115113766188c3307421e9445941fd83fa22aa240c481116d136e45285750dce162226cc2b30819135e3f987f502f913562fe88a688530014416842889a721e445444cf82a607ca265c0c1018a05c225fc407080a05c225ec8b107d60c5225cc7430e960622092c8a50b1a04942c444b58ee222ca259cc9f10463282258c7a10f4e0622257c173079512b615988b08957105c479841089430aac1d5838c841f2c741078b1e8933194c32888c2805700ac45144978e3a05f2243cceb095233b223cc8010ffe05f2187c30f116111de5678ae488eb1de44594473847a22b2238cccf03d63342237c90104790e8661883a1186511b60c487010ef1025604a88a488d7302c60e445f98d206cc635443399de)) (q (ReplayFast.packedGroup 6 0x16dc3194745980e306c6148744864b0c940c246d18c6a062234dc8a90d3e1524300448591521b4434d84848c0322a42ff893b0c011dbe2ab854a842b287c10a4327849a1dbc4544273864e00ec139479197e21e365e38bda8c9f2b243278aca808703940708619008606123c5cc9f105e32823c4c0e5008603820e3cac9038e2b2a1d8cc31076230ca209c8b504de243c20947859906325226ac4d50b8d1dfe564864715951a9e5798afa896b2c743538b1e896330c42588c3285b711d409c84b483b70b8416d817083b307640ed81708efb2b2431f8aca8ef72e0c3848b848ef331441ec8c528eef2c743568b1e8eeb094412588c08e8b1a54366869718921a9419187448ee702541c5474f8d361d3a276c4ed11691dc62d7882110251dbe2d888a689d70934453825309d622a23b6c07d01c11d465238a45025604c40c244ed856212aa0b0c16109d91d3e35088c28b9330a461d407780ee17223a5cb8305362e1237dc04d0df51d2608881090b15044e2e181130b89135649d84d48e8f215c20847458d6e31ec39d8743990e1cf664b8ca68e771afc28b83f30ca20af421982ea8e73216c00447378d3e062239ac26d11811cce17082db0a491c9657d8b108b5b22b411d88f90b591c7e457883f0e3b1c1c236c5c1022a175a1dbc8b3076e0ed42a4846c826f077409b88aa8e3715642c9444d889a10da38cc5d10bd2149c453470b915a092c12e83ca826f16dc0f440c78b7204dc27640c38186031c0b8429b8e160a6c4594717915e110401c82f48e2b16bc41788128e27077437f45ef8d9204d62e686c2826704d409988c08bbf0aec4a185ee8bb3178c2ef817c8bab17642ea817c8e231404116470f901222dc201c403100622d209dc8b30a8a21dc3604127824e04ec2c746c191661c1c360470d8b5e17fa380c6c90bb61b0a37fc0c90dc914fe2a6853e83fb22ac0fd88e503f91bf614b82908df700b4063817500511be6158829083c7178436181dd0dc622aa0f0c1e303c205c237ac17302f20aea375c24d04b217ba0a7c14f0ba51ba620083ff02e106760ce88f7033d06fe0df81c303091b96131824d02e6091a255c4ab11691b6e2b6859287b30f643e888b28db31ca43d943d58db21f241ea88b28db31f3445746cd987630f41d08c25181a3052360c8b30f8a12d2329c8a301d22374071464d916a12940a9840c80f701ec072464b9902324a182cc7718aa0c12324cc351889190e6088c268c773044611463797da300a138c27117ad18b65e18bd68a432f0c5ee451d8a4214722b1cb231671157e5918b3e8a3f0b1c586451b95ee2c32287caf716250afe15f8ae48307060c56044ff95522b02176c18315750b0e5548aba851b0a342af8bee851b09c428f8bd884e309c414682c305da2e2a138c27117890a3627f828d0c962d4227fc4c90c922cea264c4690c862c92234c2c70c762c3a163c2c70c6e2be2163c2bf0c5a2b9a15fc2b7058e2b4215bc183057e2af211bc18f00260cfc11b4183856e060c5554075831e030403c81db00e910ae31f81cd0ac50fc6449851a85430fc4150409f87e2027a14fc469053d0516234814480af11a402b4287899210aa10ac215146a0a1c2878a4c856f085415b84ff146d141e326850688e311c432946bf8c9a194a35ecc9d19591aee64d8cac8d73327465546b7993632aa358cc7d19191a9663e8c8a8d2f31342794695985e3102349cc2d18811a466178c3e8d1f30b461f468d9816307a345cbe317f11a1e5f28bf88d0b2f945fd468386062f3a132cb4504c91a065a382648cff2c6c597467d96322cba33dcb1b166119e65768b028cd72bbc582400b80162b72334c00b15b508563348215142119a65068a24856b33f415a42eb99f60ad2162ccfd1a010af667d8d0084bf097c562428984be2b0a005c25f00162b1a130c2891559097e33482bd05d60b14130825f14e919a61448ab08cbb0a2455742b599fe0ad21f9ccf107e5141e67085068ca7337c283458599ba1612328ccdb0b0911c665c84708c9b32dc2384523996a148a28bccb30a4513e665884f889e7316c279432398b20c8a22fcc5708be145c631445f88be31ba2afcbd50a3f09c45e0430397220c0a173cb8f05cd0b265c682c88a3b2e24161427185da147428f8b8704e22e5a28fc51f1749147628e8bb284cb2d5c13242c196aa0b0215ccb53057114865a7828c85db192c1768521169a157c5ae45218a422daa325cb370c932c84321cb0b0c772bd431bcae30c5b2b34163cab9057f060c55342b794960a1a0c1c50f03060b1c15f8a6d14920ada0c1c1831531143e51984ff941a2882139c9a104e50c9e4cf8272856b0c9c15a84ff1a150ad615a8d12864f0c9c28784ff1a11143e15a8d1088e311c4666850f198511c62388cd68a47148c665850f1981148e2388cd489f313e4664850f197d13e62388cd289e713cc28b8c6689e7117c63943238646145c632432388be31c2182c3050a2e3182182c45f18d90c0e181830504e22e7a182c51f17590c0e28e8bba85cf0b9c181827117390c0e28f8baa85cf14745dc42c985920b9c1388b9a85cf147c5d442c98a3a2eda161c2c3059209c45cc42c98a3e2e9a161c51d1769099613282c30abe2d92161c52116e50b0619182c10abe2d8a160c52116e10ae618282b90abe2d8215cc52116dd) (ReplayFast.packedGroup 6 0x1c62389c4c70e251b6e33185450db514ae29588ae8a6b22d424f8534846f003411b448d89a61232041c2dd01051de61ff889685ab0b541fc877891371d8432f488f993e3284273888e847708ec4564549818a15222a7c65b0a82153c2c9476f8ede22aa2efc5df11590a7614d889b053913fe32e84fe91bb09a437183ca80f701ec45148cf8cb6233a3f2c7e511552206394872702f916ce44085b291b70fe41fd817091af0fdc45a48d58e0e22ba041c3f90105234e62483228317062c014c04d00512346374808290eb21d42df45b981ce23a406f44e39152138c2dc48cf8a8a156a34bc6970d49233639088ae91970ca419588c090b30adc42e8477038e2ada368cc3708bf2164623845e8acb209c650420f85a2083c2b2466f8c721b42336c66f0cda05f2438cc7f11622f4c3fd832117b630245f88c19180e30a460a8c3b184a312461b8323188e214c22f8c8710b21f72404c021003e1d4445147dd98fe320c64c86bd0d7e0fcc3ee84330ca2202428b464990e216fa195cbe706562fa2194cbe917ce0ca4458432b865622c2182c6490609231e3ad88c69193034c463c33511652316393828a917f0cd445944978e46125a301c8b708fa246c24141a3914e069446c81a28bfb17f449e8602917b1aa40be87270f6522ee0bd817f02e1138e4a384e2917302bc0c248a191562c1c2be889f96222c9a44ec68316821a2c160846b05ce1a3c5e5869717be1a945fa86b718121afc60c83f318521f7461d84331892194419187438a2e214c3a1420f8f8a22ba102c20f040a230244cc8a90d3a1802354c75d0ec205f22adc7610ab6164a2b3cb1d163e159c35488c2912f0cf414bc297059a020a16cc193001a0b640178890912b15d444a4555965a15545838b10848722c4168827e8477090c474823a912b1d7c3ec859c912722c4151890d061d10b621688a489fb1d5c27e489182e2132c014488f88462302267c8ab094a133a15fc2bf11591ab658e86ad163d0be6453824d03410bde45782f912160bda0e9c0450096037a0e7c1cf03a623021e7c3cf1181212e4298c8690471b2c42585be8827054c2094425884a208c45a488d8af615e40be48898b6a204a384c391121a0e3a14dc29b0e1222ba2a5c6e30a9501f603e88a291071194001818490f7000c1d5818490f30cbc18a486f8072067a435c1510819219e45a81470ba6022c13748638b9a17122bbc57711491e764578039088a0bd20b4c5d708da05a238dc8af0e0e20fc2eb871f02d305a40c4465f8ade1c6a0efc65f03be22aa033c0e100ce038a1cbc8b703ba0e5a198c33101920f843ce41cd95922b2c0e681d5030902160cf808503411f7e4528505126a16323bdc1570b7609ba3bcc33305621bf23a2c0b10309189637385ee87db085451742ed915e0bcc48a82fa857f15d41f641b183620622139c77b156e228c1398a1f05da11dc3dd82be8aff15fc31287df17ee30245f887448e7715fc39d45078afe141a34bc6250d2d0c163ef8625060913e62bf84f888bf189422f465d8ef6197228ec74b0a390b263a582c889931dec3bc84c9167d0b9e3a582e68d071d2c34142898ef60a22130c77b04c1060e3bc877b0305097e3bd825e84e31de43bd874b04e1147e3bd87790a3d11a63bd877908d10a363bc877b0e960a3460148618ef21dec176485f8ef21dec2648b3890bb1dec3bc82be856f1dec3bc82b6842b1dec3bc8214858f1dec3bc82c7162519e600586788cd7002c33546bf8afe1afa238c57f08e1148e2bf85228a2f15fc28b46b18fbe1ac2352c7df0d490c8e312832289e7189462784f290b31f7c63c48538fbe31ea428c1530ba52126158838a830f061c0c581708a7b14f445648438322064c0b848358aaa2bc457d46ad8d5e1ab40c4482f87d61f6445882b3071520a640183f511812096453824d0302067a410c6e70bca1b0a40fc8af063e00d417d407d80fa22a240ec6711155206e3738632902b098c1214809994e32a42598c911929201e64f846519410eee64f8ca1104e20ac1dd48058ef21dec15b858708ed200e18d831d1181200619782a90629143639184fd8f8a1ed2116c50d09fa08b23fdcbd311622fd45fb87f986422f6c5de8bc68fdf2fc45f98321177a18b23f5c3f30ca210cc3ee47e58bf6251c2a547e3898e0aea3b7c6e30cde1dba32fc65f11511f4e41184271169013e02780288cd30fac185400b8ef619a43f18ab70fc21f4c00547e38512002a3f0c1c715451f7e3878c748ef729a42da8a6a8aff15fc458477984e6228a3a5c74b0ef622ba312c8a30c4a1de445747dd9a060ad23e9c26104bd1f462b785570b25017e030805f01c91f3e0c087cd88a610da388c5730a261c423ddc58715491ec645a82b30f5b114c206454982fe162a1a9c8b30a921e9c272434f86a60d3c070402b808200ac014426b84d622d2232c82f105a062222ac46508aa20e230cc8a50ade155c2c8406b80d6186407447ab812a15741c747a582fa084c3cf47a387d61f641ca479f8ae6144c116479d87860f02065c0cb01921ed23cdc56f0ae605f23ccc36906ca03922c5c02d0051043608681170b151e5e1ea83c30f751c3608181010b11042e2c7810b0b111666454869d0e19020e1578290806300c40144077810601da2cbc5990b2e230a3cac8ad049a060411f47938c6a))) (q (q (ReplayFast.packedGroup 6 0x9bc19c8919119231fc3da88b3181a09cc1f587d50fb20f543e287c715fa30844578bbf0ace2c441908683164e1a2c5a1846b058219045ef8bf51812306461486930d2e067c2f288ab007600e43cf87a5114e19b43b78557104210d40b68664833f037c03e819f0cae19b457985130a36206c2af82b9178e2f6c438857f0f1615420cfc7f30bca20843e884d70f4a144c40d85f1114e067c0d28447088a07540e888c110520e941bb437985661fc43f38957116e127420684630bca20e21bbc3a303090a3e41f88af11d6210443788a6819b146c057c55f057102360ab862a80ab02bc45280c9018a03041178227047208d42bb808d0fe222dc24e86e908f60dc419a88b301ae1ba445780cd0702018419c88b10566065424e85e50fce255c433832f00aa118c41c8881066a22cc45280950db622a202ac061116219343d0830d012e145401b8054819b229419c88b105660cd4459849d099e033414742ed8db622a2147c8a5032a232444085570db622a2066c3eb0fb20e32050c8af030a0cbc14982fa811b15dc11a8239044e08bc06480c5114a023406682ed051e22bc45584a506ee08d411c80cd011a03242bb8227045e031445282ed051e22bc45584a511620acc37380af11da225445987fd0c9a132c29d80a1071e1ac40308095114a14ec14a80a1030a1e8c098858e86ef22dc1cb80d7117d0dd645b849d066a1a92147c8b105a210dc22088a7051e0274454428f915622c41598371072e133c0a98851051e021c0fe42ed9162033404688a501920314060822f047208d42bb87f1116e12743528339066a22cc107843701ae22bc22088a700de22a206bc72101ad0a3e4588061070221e2066c453116102be38780af019a2294062822f044e08e42bb88a900de0a3c1bc809d08f50a3e267809d06e10246048818480df1b8c32b8700809701bc02588b884df0f9c14740d78f8a13f430688c708f503562818188819b02bc4528577094a207445586e30e0222a2057c835046a087411c8227045e030406280d501ae1fc4057408d87f60fe4265408b811a022c0d240af914e01bc05988b70dd211ec241837106f60dd448b88c706ee0de426980bb121202bc45986c10e0e1f1423a82db0942061402481a1034a213c2da807311121b1c02b826e815f22bc05788a7025a01240d080cd088a2304147845d116102be0c280b1015602bc17682fb05e61cac22485e5082e20e2484c1470282174a41ac49d0fe222da40ec49d094a207445b4487890e20d445a8ceb111633b2243c487115520d667584a719d919ae2ee8aeb0cd5155658b855482c305940b046a38d46083445545dd95be077c570412391562c2458a8834823b048c08e85dc87b30f6445749079096325a339c8a90ce6242219bcaf1120d023e2b1851c80eb023c19b80749223020404881fc91cb18ec1824393872623941ca490f8fb21e1c2c4490d963a082458f490b841a24265788b1f120f2bec44f43ed87da240e5048577141515b657e8b110d9d077e0ef856d115924063e282110c1923fe3208bde91f7023c1c548f986aa0e52391c6610cc605f22e7c7230b9d21ae09985048f4322d437482b310d506c61d587a1036123de025889c91eb0ae45938b3c8e971d3c21a42b98e960ae228ec74b0a390b063a582c08d031d2c34042658e960992138c74b04e10a363a5828c91e722cc0c283bf05320dca0d8c1b1030923ae42788eb115d23c62f286e70c5d23be45a82b309e2020420641ff891607fa44ec8a30066194a19cc3390eb622ca441c3eb0f46019445c405d8e962c0433d8b1504ca1a9c44e405980b201741c54065872a01941c547d397c21fea353cb2b0aaa15f43534767884a1f4c0c246c792aa1b1a32acac90caa2b2a3b2c77711511b3e5948af10a35015e3e980568d8f1d9c3b288128887110c42788ae84072f9c5f482030649116e31986310a2a116c18545f98bf224bc2e246658d8e1b3c461409d8cca189202bc4251105015602a805701391ac645a86b108a61eb604084148823144c20846b18f5a22d231ac7290d6116ae5f384b917d10f6e2d5869d0c6a172a1e7c3db079d23b639084fc879b0f3445a46b18ae61ac21e6c461079923ae2248841114d239e3f888b68e972d2c12c8b4884bf1d2c12f88e3157d097e12f8ad691c72b2456588ff156d23865ff8bfd06721d6c45946678b621c1c2cdc9551025045e08b81888ae3166c2d08188854b0a9414843cd916a127c1e6456d8cce22a20e2c56d0ae205f20e0c1c50382230246fc013001e22d4374849f02a609ba468cad30b0e11be55284ff114e2b4c56a81c7156e0b0a11fc8ad08de08fa442c8850011145628a88a490a70ce43ab88b288231bbc20846b18ebe1f643d9467f8dc60aea201c8b5093a100c135467b8cfe19ec58e8b1f162a2c244838b068d4b131425f847a8b53229451785a90429163608c810f0b1913ce27986b0859313cc35242b985720b22144c28915ad1d2e12f8ad88d63214c358430390a63222173c2e70e960c0c5e8464585ce2f32320c2e717950c8e62583228aa30e8445984b10c8a19042a846d588c6215c45a446388c622c212cc6d504b2228a36ac8a70daa22a244bc01511a11c4607a84d68cbf1d342a2865e8b9f173c388432790ae22d445882b308c61032129c24d04a60c9c2e147198bca) (ReplayFast.packedGroup 6 0x1a06009800f0f410b66008800f05b10b9e34082e684cb099417342ef8d021a0a162c2650d0507f60fe82c4857b07f415e4147828e0bba254c14718350a260a38c18833f0a240cf425f84be067a160cb43058105b656a816c894f129c45a888b095222aa02ec00b00b921463ec8882838b071445647a5921e2292352c6a5116d1dbe44087a483c7077c0f145398a7222b21bac375115902762ba809c8e2303c438846798eb219e20a1c5b502850a1628a82848bc3291c522876f0ea1152e455855d0a95147612c824d0bc10a36146851c8d5730ec61286aa909f2f7c5fa45518d2e30ec2a848499666163a41ac6e1103b195c361481b83e6018c0fd47a7964e02ba19cc7a70ad90ae619c82b88a671f143ec87b889bf1f6429944a1963a2c7c26f84a086ef1adc1bb4819844e143a3dec7c50e421ef2315c5130c55205e3ec879b0f71158e22f8563186e14742748642900b0b3414845598ab210b2118c229046207ca3f7c03b00d51fae3f586da8fcb206440b87e488df11bc0b641d597e607520b2c8a90b5e204c0b285fe8fd717b426b453b898e14ea3eec6db0f7f15e444044778bca11da3d3c77b164d151e1598546800b089c002890b0399186e113861b15951e4639484d68cff088c15d41c58cae071433f477b8afa2c2230dcaa50c36229a3b7c0050ae11cf6456823b07960314292420d96122c9c367873d0d59082658e8b1f0d5a0834104856080a7014c07045398dc614e23a2c303192d14ee1f082cf0a7513a65df88af11622f4c19084e88e7b1dfc11343af8f8a1c843da43a7986230cc1d383af1181186e11383810c362b2239dcb4105811cde64f876719411c5e24e817106ba212237fcad302d91b6e4ab88388d8f0f8c33646c187f61b42355c8d3186e212c22f837a8d4710ac565468d868a23ea33cc5450c6d19b61ae889702e119ae5f881d48ccb00e417c46599592186c565465183a6061231fc2c3044d18f601d80390b8118de32d87d08c3330c461983ab075e0e9c0e742cb86320b2a2c2c22715f913e6113851a836330c461983b10361076627c858503b117c65e48bda83631e9c0d845dd8a36023a2dfcbf103aa3052219c43303a901a657e8b0711422c4403445a9984a1b422c7cb3d057115fe1138afd1621159e1ca80650e89157e61486950d9a1a5c2a8c8d30d6e212c64b8ca70a2e0232270c8ab0946138217ec2fd115d0a461568290817b125405e83948a8f0194197446988d2075217ec2fd11b20bea1bbc73d06ed13de27b8453116114fe64f805519410e961d281708a770d041e280c9078114ce3e287210f7d14c60be851f8ab21b6a1bac6e70a7a2524268427184e2035c1ba84fd86422ef227bc7e7116913a6316837489cb1b4c2df44e38cb2196c0be44cf915221dc27b44c9963a1a8c58f44a18d56230a243c70709c911de37086c288d722a443b85b109c5112655b844888d32f4c45888af177e0c843c84463916e127437c845b8a4a11ea224c28f08910eae1d8818518620eac6194449844e1eec1c0443397a622c45e48bdb0fdd0fee6188c33076221ec25843f98c7e191c0c443f3963a2c9a1d2c35d09590e3632881d880bb2384243805c87031774481885886f7121c3ee42739206177413943798bba240c4024377890e1cea1bac8e10c6d0ce648185dd09910bbe470868c85db238423541839206060a138c9030bba09c2163c9030bba147a15bc9030bba11a2147c90310c10a3648185dd10bd090e48185dd10b908d648182b6842b240c10a42278bba11da10ec5dd12060b1a107c5dd0cf1002e2ee800b15da2c120fec48707e50766243843283ab2384603419f8bba2baa0b6c5dd15d1051e4708c08827b1a7439b4117915e0f1438b40d78bba23844818bd30519023624384710fd5021e0ec86fe80ab1d9c0d78464800f03242bb8235043a08e4113822f018a0154458870f000e1fc439582b3114a22dc1b88603093a0654269847b0e421ca4393888106720cd445788b3011a174c0438117056604f428a833908c6118428880d70a66155c36d88a881af179437383390566051c19c82b3065e0c4c1f583810f72133c1ea866d0aae14fc2a380df007200d406b88a6828f0cbc318831307d60e043dc84cf0cda1dec29f87d108ca1da409f413d8fce103208bc14708c6118437385e511e204f4315816d022e1c1409f882d0ef5045e452866d0c3214fc08b416d915613a417641478fce103209fc9571111021e2e98909010e22a4453806f03f9035e0c280050cdd023645281531156155c36d88a880d32ca4579851a800f1c3c45882b300aa229406480c5018208bc1138239043a08d42bb813f08a61fc445b83710c060dd424e88b308f6034c06b833907d622bc3da820f04860f543e68147097a1454220843d08720c6c1778319114e037c2ed86e7011a09bc42b8327082e219c3d081570172061422d88c100d2001a046c7e70f621e8404640078c7a001a0a3c3eb097a00fc13f413f8e1e22c402a85a9145e229406280c9045e089c11c821d046a15dc09f87f106e104fe09f807306f104fe2ee8903090e23840ca8caf148a197412f8aeb0cd6310c09f85d310a22adc0ab8531028e22ac58385e5157e23445748b010cf62c543538681051e20e43f387f10fe6118c42a885b192222dc66c860317a6127427880b908f6)) (q (ReplayFast.packedGroup 6 0x255a36bc8a3000e1f9c45a439387ba0e641c946c38dae1b0a058c0b10f550b2e1df82990595255e39582d10db5114622888b692ab22dc24e844a923722dc1cb891b08951bf615686fc900320043f388b49003001c45141c3808e070c0de4319916e127c225430f91620cbc230830f10010bee18c82fa92a722c45e982030d15213e4588bd30406213a4a7c7b712a61ed2357c32f0d5d253657880ae8d5f0a6417e40a78fe222da013c0a7004e05c2356c90d0bc1158648685610d59133e45486c9099d10ae5658ac9163a2c7c26486af0855252e0c281bf00660be22a4c1e503ce0e942d3804d0a91252604789458992251217dc29905f515464598c0f074215422efc4c5115a15d42ef49478f36125c3db4869916a114c1fb84f088a3127422845fb886a21a42fd49038a02240a4a2c57d0d5a22ac001890d0309035645380d509a9250e12f83ed0cb925062e8846e927f03140178028927b1ffc29484790e521d7a06ec4c10935036606e80d90b02126a49dc1dd0de322a457886f089ab229c2e8866f09a90aae155839b071d1ef63a687bc819b22ac583857d0199219626988650c1511f645b852508f924c60ab843491fb15ec2bc84d691b3169c0bb4253915e1f142e040e791460394073803b04a52006400818491a322b445d8526917323bc37688a690c30a2460a892c88bf117c1d08c368e1b157438647538fe222da23ec8b708fa12022eac8a70baa170a2a6c5410a9a164a224c8b505661932152c2a512610de61f6844885070de41c088a681f703f407d85711149067e0cf8ac904be09845528aa311fa2b2a121c8a300760a0a057c0af11510876121821c80530044014452b92ae14aa26fc74d09bd1bee46888a48ddb0b4446c43d7917222c212bc3d704ad1a36376868c8c0f218445b444b916e112c23d45fd8bfa22aa268c4d1115901de1a281e7018201da175c8ab05d6181a256c34309590b8617086fa8a3f1d4c28f48d591aa11ba49cc01d0032073249bc023003e073249ac0a5014e1032499c03b01c100fe18a803f061506760ce88a689df129c277486983be129c434847a8a8f22c42a382b306291126224863e919b22c439588d9119905860898160854b0b7c4584295852a0a9215cc74d05710aa615488b489a313444a482ba8ebf256c41c45b3916e1d7c4ac85b2926322c41f0827e925f22d437482a985520f32496cc2b0d2a1a5c35b86bf03fa0e3428b8ca7192e212c469892b874230ea267c4cf115124a637f858708dd18fe55b88a71546161c31f47ad8f5a1032209c8b5093e104a19cc3391151249e61c845e924b1e241df4921807616f2465c39b054e1e8a218c8c3086220ac2784201840608044654189828a050a0b0c0c702c20622196c32d116d247e489830c885f22bc38388af107e10ba3a0c95b07d11cfe45b849d0dd211fa124c7410e7e0922256c405095923e645183d300cd12be456824d095d061e0b883e30053061c01446a795f6048c58b86a68d5722b412686aa869b0d3447c491d91461dd432949198566019210ec3ed0cba2afc37f8afd043a0ce4454408d8a2e023248bc09509b5245616b858e815f0adc057413b91661d6409d43c98792228a0e6c1cd0b0e229a324c7c70c91243e22087ce90bb217465247418e9e1d04124490b8aea2072481c8af109a1702196c49f07c90c96196832491f71f1424b860c91df229438788ee903b1b8c40e48ef915215d403788ab0fce167a39ac57500dd1c76176868e8a8b06fc0de44cf8a8a133a2e2c6c90b62171212ec25d0e6918e631c85c68ce31c74457466790ee213433345b3916e19c42d9430f808e0c3a20ec423083a23022a8cbc70fa62f8414486851852051c34a8550919f15e446745318fb215d42ce4385870a14c23a4c8b5093a23ba2b2c565193d04363a4810d0b8d14ae29584d6845b08b40be48ed916a12743d848eb870e0e0c185468187d6116445a868104fd126e24d826e91c314542c448519156127c0aa81f28d0322d40268047093a0acc34088ef097a0d74428489f95f6227c2c748d9888205da46ac4ff0b0e1bfa468c6e309f522fe45a849d0d0122e6023831f11250f061f083c085af2bc457d82d71151225e59382c08243048408184d691172fd40a342c791520b1c2be808e8ccb199445345c191aa1702444c7910db5221e10181af0b551f5e02880e086f731fc1448c290d261a5c1bd46f195f62282004c7d7110e1bc4004485f960e217c45548858aa610d215ac8a5145e186a0fec1fd05691dee3908838857315d426f40af815e1dec15c42db85820b9a0b4c2db02d211d2315c6e70c55220e3228bde864730e4191425784ae07fa1d2c4bf0749058e0b181888d1b1f6c44242eb926e10d216bc50f067102160428184822f22bc16b8116857b0af417543f389461a32002c00507e515c65238571148911f6491847c90f70854161487997ea0a22430c34110c120564568173102921c609e85fe90df291c0998a4490c3127423d485f91522bc42be85dc90bb31fc32548598bb20dd22afc4a90abd1e866158c3a83a32b240e88aca8d9f14840ea8bd30c5908363ec85750f71001658488ab041a001436746a38d462b22355c8bb07951a0e64f80571941172e3bc834b02e10fe656483f915950dee60a86aa86070c0c1bd45af8b5e172a288c5110c5d) (q (ReplayFast.packedGroup 6 0x1bbc621855d0fb201c40858513117a1aa433c854f0b3a303c403846910c101ce1f6865d0d4e2cac4948b15157e21c458382a9156d00ce45b88ad098a22d43748bd3195e22a42be894300162bc457f867b032a229462183ed19b22cd461083a110221cec173864517be1a143fd814700661c8444084690cf2303c1bd4033916e250c0058af115fe19ec50f83ed116a1ba4454857d10222cd439d82e70c8a22b426281e510ce11fc5e98bdf0d0a1fec0a383a1184232bc45286ef145e310c4518cd9017e22dc4a1800b15e22bfc33d8a1f07da22d437488a90afa204459a873b05ce191445684c503ca219c23f8bd317be1a143fd8147074230842448caf098212ec45286ef114617442f380330aae135a019c12707d61e8c1a688a7114622d41cc835f077e00cc0e780df034a04b403980b6824f2a945788a2f18860fb445a8cd9116e034c2c48c0f0c0a185c1bd8acb156e10cc161808f056a0adc42f875110de106446f40bf8db61b5442d8855064e193445f8157024e0e841cd83610ea2303c1bc80bf06f5049e3d587a3085a034c3db8589181e05ac289837b09ae11a432d87cb0e9502fe42f8432816f160420640b5915a017400088b115e222a445b81e5143e0fb432e88a3145e229445a80c1018a1ba405b88b703ca0fb432e88a3145e22d406080c50dd2127c18588df02a60f3411984bb0982103455b8867016a2afc49482d704e61d4420f886e816f228457d846f11aa24a45518abf030605ec55b8a47148a2024484815108c204c42f082810ece018e2db83da80bb2bc445488b7115a00040f28a1f07da19744518a2f114a22d406080c50dd22cd44558b09093e0c2c46f8153044a12ec260840d03f602d405f886f030624a457d8b1111620f3402e83390b1d017657888b7066a22dc00088ab11be22d445688a301820314374849f02a6103405a830b0982079411281fb017e12ec064857703e6025462188a50466219c0318b3512862bfc50f83ed0cba28bc437818312521a9c39d8645001619ec17382030d0e2c241e683790a36017421681330daa131465785d3192233641968c7f026e049c269836b0e9a0d9c06984df0f721cac3b5881f016d049e60782ed109e0a2409388af08d20f4c1978c15185624ac1d0838906fe1a5446982c907ea0c0c1028562826f31fc6578c43166a30841c983a1040a023c5e487d3028e10cc1bd855f181e1cdc1b5836701a61cac390881e824f1c842ce86db0fe61d8410940b78ece04fa02ec8b7115a1ba418584c5195e130425d849f19b22cd43ec8c21109e0e8419a873f028e1e8c1c98361040a303c047843306f5000645688a3019215dc50f83ed0cba28bc4528c43116a22dc06080c50dd2250c0058cd9166a0cfc26585dd115a228c2658001018a22dc19f80c90aee229445a80c10dd223a402e88a3114a1bbc26580c5116e0cfc45a80c10dd222c414b85a701060abc4578721107e0e4414d88af116a114c45b88a30182031437484c5061615dc45288e9093a255439f84f111da08ac11081370912122c1b2835906d2055c3e6849b0f4617ec05b8589085a049c099831101be12e4490405d80ba02542ae85570e2e0fac24e873f05621eac1c8835f06aa1be43fa84d70ede144c01d87df01be04c41df87ad060e22c202eccaf114a22dc19f8a2f188622d43748a1f07da228c4a1800b19b22cd445688b117a60a5c1578bbd093a0e8439f84d30912122c4548af10afa2bfc33d82c500ba0fac3ec882f0f46232c032834d18420d7c1ac83610df2303c408873b0c822f7c34282ed10e224a40f588b1116a09ac0dc84610296194418641eb83d61174227830110de2f9c1bc8bf505ae163c5e38bdb0cd60dea0f5c9350f5a07c40ac840b012d017645a88b7067e229437788b1052e2ef459a8943001622b45788aff0cf60b144548c7f074222bc3908caf143e0fb432e8c431146324466c85890216144c26b86790cb6303c2ce8761023e308402e83970b3e130455b87b7157e1f2c3e189290d4e1cec320859907da197455b8abf125222a445286ef145e049c34488070e7215443a7858f03d60b5c43783788b3318042ff8aa5101a0b0c65082b5122a154202ec599114a1bbc2c4810b115e1c845de8bd3195e0fb432e894319b22cd4583805d0c3a185436d405d886a049c40385ab00ba250449486db157e18a455b45dd91562c240ee849f065a0c2c352848b044a130465788a915e22bfc33d88b1052e0abc1e688af177a2adc1628abf12522bec3538b110e76190419c858f0d9e1f643d183610bb91b3e0058aff0cf60b141f6865d11560f3455b8abf12521a9c39d8641178e2f8434287d3028e1c843fa8caf18fe28bc4528c431922034c3db859d181e1f2c3e182890bba1aa42f385130f3e1b6c39686d510b621545f48bd317b619ac60a892d0f4a328436f84308bbb303c5e38be10d0a1f4c0a38c7f161222ac64888b518420e4c1d08551193e1e2c273837b1222178410286cf06f2177219cc3ed0cba2adc55f892911462c9c19c8777121a1784139487187da197445a8abf03062adc3a884610f59204632e86a7165624a458a8abf160e167c55b44fb91521c0c4088870872322dc24e873f06b21eaa185c8b703ba0c62038c8a50dde13ea013c06300e20e42012c4010dd2009c012830a862722c4189830d0daa) (ReplayFast.packedGroup 6 0xa0c5238a4507be04c42b0833683971cc439785c2829f229c37385750bdd050645283ed028211bc36485cd057d05061f6865d04be2ccc0a786570bca14e2034c3ed0cba097c55b8abf125206f40a08a1f059e22940348a2f056a0fb432e825f156e2afc4948b01037a09cc40480fb0d46089c1618aa50d92173440e8b0902460b6c19c8b1115e22bea0a0c14105ae0b6a034c3ed0cba097c55b8abf12522c040de88ab019a195c16d862500d22a940e542cf8aea229215ac3ed0cba097c55b8abf125206f4453863f0d9217340a082db0ada2c2448588a4845f1aa4298414f837a053a0ffc8b1059e08ba0b4c67b02d1053e132814f0e7507e612681fe83970b0c15a41c78e7609920b4c16904c9053e58081228293085432e414196022bf42aa401380262ccc16283a704be0fb432e40138026098412f800b15e22bfc33d82ef0d4e0fb446a40cd91562c1c2be80b4813b132449c86550ac1004e45880cd05e62a9418481cb154a027445b8391154a2a8c0098aa5073222a2009c01307da1972009c1750e1e071c37f826302e60b3429282cf0dae1cac1268039143e22942ba8a2f0306291c522880902620524009814f02821f9c497818482930f8c1a588b301a60fac3ec83f303f20eb40a48750872322ac1cc88a886130c241cd8b01037a0bbc3538af30e6a2292184c30904be0fb432e42f3966a0b14179800b0cf62bc457f40cd954a0fb432e825f00160e440668175160219ec17781230d4e2bcc32b8aa50d9211dc2ba88a4874f002c33d8af115fd0e6e12f865d042a28c439a88a8813b22a404e88a486132c040de812305dd06f60058b010cf503364548391019a2a9404e88a4819b0e4445b80cd11562a941cc88a8819b0e4455285db154605cc45883ed0cba097c005826311522bc43648aff0cf60bbc1cc8b09162a2cac26488a50aea2084330866311021c3c3f38841116a0f34154845502aa03340df830903790e66364865708ee15d4452439187da197412f800b166a0b1433d8af115fd0cce19986fc83970fb432e825f0016072c1f6865d04be002c169800d166a2ccc49f8ab7114a28bc55f8929160219ec17786a70aaa048c5798afd0722195c2ba86c908ed0e4655282c3143e186a0e5c2c50cf62bc457f41c98c3207240e583a6868f17e445340e5914614b41ec80e485771d5c1a3412b82560aea14cc877090d02164538299088202121c4c03b0072170a1c0c49d09b10dfe22d88b6851b023c14687650d590dee32b86c50d850de65648acb1272191c29f4365918e214c45b433f8fe622a426b8723099d07560ea8bd30c590c1e45a82af07990c0e45287d900e10bce12f83ed0cb90aee2ac88a48543055c2dd829191ae23b213ec8b511b61ec212ac8a701e203b442685010ba9093e2bb86d7057500b65e988b1002a1a2c27e8640805305c42d3802d005108be45883e104f908962f387290f3d07fe0c0823e83f30a9c45841e9854222b20bacab70b0e08ca0b4c6a70e750336264890d061d02c638387c50ee205a2055c3790a35029639185ee804f119c24d40179156022401381f88023005c00888b707fe0dc204dc24f0976111c0ff40158d0a2f4c5ef400f915228bc10a846f019a228c4528aa503d20c1c517821508de033445281e10dce228c007870f154a229c0ef8a1f056a0e041618a47148a2adc2d285a311620cfc00a800d002205d4170802d009a0a8423b81dd045e061c44886cb115e1cac17988b5056602c419a88c7075e22ca00ac33f116228bc55288a7042a11bc066870f03c2003c4518307143e0e0452388a5148a168c2d282b505862adc37381df01560054181809b0e560f8c05288af054211dc0ee86cb05e602c204dca2f154a229c10a846f019a1c3c4518a1f07020ad41618ab711620c0c05582910fce026a0f4c8ab04aa1d9448685e1044902c645a8461093a12ac135874902ae17843a880b103d10bce2f288570d1a1d7c41d874f05e6230a181ca2f042a11bc1a180aa8137026c45a849d08c21eb418184ec867f28bc10a846f03c215d44524307945e085423780cd154a0c1c55b82c3143e0ad2183c8a7145e085423780cd114a0784451870f154a077c45882a1143e0e043f384590a9213c43a48303815a1d42180caf10d4d0bce43e84f485970fb4161400f801e005c05542c990fe1a6215bc07311650a862f2853684ab22ac58481dd15e22ccc44f4005800a163a0f0c8ad166a24ec2c740ab8a4a078442440a9815202ac1ca41e183c21bc2119cabf0dfd089650f828284431cec160893b166503364548af105ae163c06681dd166507ce2ab88a4826b1b8409a41eb8ebe100a0e7c75b0682183200ec023003a0b2a0dcc1dd1029054612d8267118104de10583bf04aa04b444e413385421242093c8b30e9a11d206fc8b508c222fa05fc0f1114a1bbc3b787d90e1902de22282f2816b2c54595403f807e159a039c8b7093a0cd423f40598dbe1bdc461402591620acc24e80590049000600088b5056622c202ec8b7066a1cfa019c9090ea1000602e88b1166a02d42c788b7115a00040f288a3019215dc45a80c1018a1ba4474849d089608cc59a88b71146287c45a86e9145e2bc44a18aff115215f4039873b0c8a002c33d82e7115a131465781951922336463f8bd317be1a143fd8147016e0cd401940b7914a))))) (q (q (q (ReplayFast.packedGroup 6 0x1de41a583fe84a7229445581c504a50a1645288ab0cae1fc445b84c703d1094e33c84d683e71b340f98c28840f3084349868f18520e84606841e83e7103419c41c581de03c42f681c483c70acc24e87730fc906f62b284751185061e2cb856a811302241cf870882df1084103816e81ff22d406f85ca81f32c4415a850b0b0900860118021040503de07b80f908d103f607e80ff08d1006600c801b04050506029814080b7016c457405380a6229c42086c90b6213f20bbc7cb0379014e3f38052820f0b3c180822081e7327c6508565100e20ac2cb405381e6077c4528053115607740f44083866a0efc3844053914a15d402988af0e4220fc0f988b3116a03cc0ef88a30dc622c40c383f702ee020c0bb88a5116a061c02988af0a2a041c2f582a5045d020e0f18539049e07740f381e50052187c19e82af0106090c2a582eb0536129c2778675021214b42554177916a061c1fb88b108c203cc0ef88a3114a15d437186eb00a622bc39081f31166145424e8335054a1d2406f86170a720a9c12781e70052009c0bb85a7087e10ec3408295112604dc3db88f70e120f5402f818484871a7c442418780a622bc390883f0c2e18a441c405381e6077c452824301e607cc45988a3116222942ba88b50ef20f4c01c81df0dc61bac02986170a72093c0f28186848722ac0ee81e883e703cc0ef81f301e6077c12188a50a2a07fc45a4243915607740f488a483e722bc41f872104a607cc12181010cf2135a121c8ab03ba07a20f9c8af0e4220fc12981010f8a19c414285190a120cfc12141058d9620f432440f38a1a22943f388b50aea07cc45180f3115e14540ff88ab020a0f6a0ffc8b108c207fc2ba82b30a6e034c33c88c50aea19e4458846103fe0acc3c880d307d619a448983128a6f22c41f5891f0cd1143645386c90b62210427e450b926e1782219ca1f0596228c27c828c83e71f9c0f9440f800e1b921f8c3f70dd907ce45988b5093a112a079c0f30fce22d2082c6d70dc903ce21981f31156127c1f8840f020a1c84452850b01e62402207c1f31156127c22588b287e307cc45888ab02aa1f9c14841f387e214dc28581f304e90416082850d0e1e103a285c7210c521faa1f8c53707e2229c47788b087e320fc21983f7119a1f1438388b111de22e408485c10202090c28583f1050a15d41ef83ae8a6f22cc24e844a8a5b1194409410f8af21c02084c10f0211112e38787f1089510ce3f8870f0c0d0f0e40d854485bf229c551864f0865030e1e180c305be0f02290c81905b5146e0ea8c1487b32afc1ec450f8e9e0baa0bcc17302f21342280c1dd10021b921dbcb09076d13fe267857d112d13f6453861110c513ee3ff8722899f161426744f58cd60ce2267cb091622133c160428991060a22272c8f5013a0b6a20fcbc7083d0ede2c283b689b3161440c441f866e107a267caf109f113263ac84d6897322dc24e83f70c1505de0b984c5048e05dc0f381e50b4d12a645a849d0dd21052144c8790ff20a221dbcb1105b50dd63a683b681d322b42ba837481cb228c29680e901ca00ec2e04495892a122423f449b819a2bcc35342f3978e0bca15bc4d310ee21b415b449783ce210a248cbc90a41042608485bc881f1d6c3ab847a850322d4207892305010bee17d88ae85c323bc17088a6890f213443987cb09c90afe15f84f910121a8a23acc9f10563282237c49d123111a62d588af064222c2101c2031161116e206814688b305b40ba8aa4886721ec27c4399956e0e6220fc289081b2f4c5ed440b87c61ba422443ff829e05c21f6c19300550c6e458831b07ba0c521efc75706ca11421e2c7c9078a1832153c1df04d219fa0b6c2a70dfe05b447182ca87b722b42f2837485b72bc445488f505b615f458484f880a3014442843d98dfe1f8410a43a989f21f8415f43a3915e0f4c35741bf837e0e8c1d481c087a3240c45742ab893a0aaa1e6c5e30c550eb62e288a6874f22dc262830a87370b2c27c405b8e0e1f142eb405380b6014a10ac2150dfe05b4471887a8733052455f816d02ea2a9443d4391856a16142c38aa482d3083c0b441c785860b3c33d80cd038d0e0616182cf0cf6048c0e34137826e228a0c1c14903050a265fb828886732fdc254414797ee051a00ac64500290cde3228be08613190400a42f38c822f82160cb2905810b6e594858e833f067c57f42d7833e2c02005c19f0015097e12f8afe859f097c58042c384be002a141c2830a1d0afe141851a856b0a0c57e42a787da13fa14cc3ed0cb9085610a84fe84e7203c27d421d82e6252a06cc21d1299033e06780d8815f08740574227853222ca0e5c381116906e60dc88ac837b21cc411414f85a624fa0a0c7f1116d026e2dc88a280d30f4404d401d854e007200bc1410dae01a40a080170fe222dc0098bbf029e077437284c5116e1f9c45a815511621794390883f03d5053e0a783ed0cba097c2378b01037a033437882da829f01a40a080170fe222dc0098bbf029e077442385db11621b5c37284c50e821c3c2cf414f914a1cd44554017914a22c44538013177e1b240a7865716120fb455188d50cba097c0de8b0102460b6c33981410d661fc445b806903be198c33086b5039614ec50f83ed15462354584856d1156098c45386c9092e1edc4a787b507d60d942518017145e) (ReplayFast.packedGroup 6 0x28e578843280471f9c0114071883a204a028c2ed0d21008e0288023014e2294038865711561c4c07f407191621c3c05188a50aea00643ec8023014e1b8c2f287e3028201c2051c59f1155021e1b4832c80a3029401180510986029a028c0190186014415c88a480a303a445888ef114e008c17088a500a2045c051808701fd030e087813501d21014011840711660cec06188b0826b1fa445b410f81d222d41fb80a681d31f9c028859f116102461a3811302c5014e382882d1025014601180510986029a028c8ab114a00640a081e880470064011817700a2014c41f8721014e1f9c2f2870f0fe61fd445a86db111a22c422a86270c42215442d894f02f213443e180e90a6a0aa40aa849f04c607740e1809081d322ac32b850e80a70144011801900a622942ba88950a6222dc3ae876101d22162029c023003222ac2d986570dc222943ec85750aba14c43ae876103e613140298588812322943ec86290296206c04881fa81d3131428040518046229c36485b104aa176c1a3860f09ae198c0874023804615d44524023915e03a40528039116204d44558019014e008c459874d114a1f6407f851f041a034c126880104c6077444083d50e5603840ca87ed031607ac02888b48047029445885e50032029c45287d901fe1b9c3f388ab03ba098c0b988af116a055424f846110a2206c04a84db11c218a41e1895700460e8a052c5e5114e21041d686130c1e1b6c3f987f50e521efc05241eb916a1ba41838170826b22bc00c8657026a00e437085e50fea093c0f587910f7e233c2ad851d076507ae07485e500321b6c31488a503d31f640a541358cae03a445386c90bb621041d687f5026a184c3ee40e9814e22c445287e7116a22bc00c81e907e207ac26280e883d31f9c45a83f71162229c0f4859f115507a600c88a50fb2052c0f4805283d715d43ec85eb106e17b435487b2829722942ba86fa80331c3c00c88ef116100a619983fe80331fc400c40278006159c04183eb012a042a00cc8b70fce22d4453824703d6228c00c81dd081d00660f587e7116a228c00388b7114e006445880df004e0d141a18028804f229445586e30fce22d445b8019116221a406f81eb1146001c453824d048e233447e84b908a202e411181e7004e23642d38029087e10ec34084ad028221ac3cc88b3009a052a058c8af066a0d9405888b2848f00640f584c511cd08863d187ab0b1107fe005867b15e2067a0f9c5d90a7907ae07f88a481e7159423a827901e507a632b86e30bbd078e64f8ca10f16109c2f041c5915e04ec26b414b85660fdc24e827f0716145404a858903c61a0208cc43f04ad041608c8594803322c400c87e7020a176c36488350af215ec26b410591561c3c2cf4019916200643f3870f0b3d03fe2f280e8811b1f543e187b680ab30840f9404d87d60f84069401991621f9c3f888b7115622943718657114e15d437a88a30dd60134459808d0dae00c45528261009a22cc3f3808d15e2097c06686d700aa310c60788a3114e22ac4528c7f058615f4583867d177a0bbc0b68018811b2294455865703d101563f888b7009a22cc45180550fce22d424e88b1011a0cc4399844a811b22ac452865703d1013645388a50aea22ac371865711461bac02a86f518fe1fc445b87e7116a127445882b308c2037c6488aa504c233646578c210cf205b416780cd011a310c5e981c50dae013424e82b3066a03fc39087c5107e1c1c069863d0f460d5c1b180e081ff22bc01c8294809b30340828321002e00e40ff868b009a011c176835d00d61cdc07f8bbf02960eac347869706ee212c4698c3b185221e447f82210376091a082c105115619e42ba849d0dc6195c45787210f8a20fc38383af01a6073c2eb87550fb620bc124828b012a10d40ab81ea838b2294455865703d1052e45a814b0117022c14040ff8fe222dc45a849d11620acc2308721107e0ebc069875507d60a2c0f5870f0296159c278408d80aa1fc445b88b1115622943f388b51146014c08285750dc6195c24e82b307c20d041c58095011a14ec45787210f8a20fc38385d70b121f6c124843502ae100a046c8a5115619e40e284d680ab229c45588a50dc6195c2ba86f518fe22c43f387f1116e2a9413082c30afa2c1c33e88a30dd60a1462182531166303c02a86d7006205b45de82cf019a0bbc00c40559156229432b81e880331fc445b88b111561b8c32b85750dea1bac01888af02ee20fc3908bbd066a0e8445a849d05661184648857d160e33646578c210bca1fdc1bd86db17a613c4310861310b62154578824315f62c4444b830911fe0bb43478697003221e46148c3b11a6212c64b86bd011a329c6508683101610c403587c30c7900665f4801901ee11a412480550b5d00c601c80ff009a0b4c0184253850a229c452857511561b8c32b87e7116a1fc445b88b101be228c37586f5093a0acc33c82530dae130425d82a50fe222dc12984bb098222c436b88ab114a0a1443b81050cf2229c2ba86e30cae1f9c45a88a30dd61bd424e82b308c21c843e2883f0e0e0ebc06981cf0c7a1d543ed87d50f4601ac14581bf06f60694387813f09e2209c21842a5915e00e40ff804d06ba01ac3c888a700721b5c2ba88b50566118406983eb105e1e8c0df82f9054a0c3c38787ac854b0f8c17287d6852b)) (q (ReplayFast.packedGroup 6 0x8ec12081b50aee14dc3d940458aee019a014c7e7004622b402a88af1162000c453800d049a05cc45a80df093a0acc230835d00520114305837f04d6095c3d682cd100a01dc453844705d2123424781450286068c0d481c107ba0c5a03bc1ab0cc901563f8804700ee015419a81c510ee20fc0c680b106ba037c45840558fce229401188ad00ee22c403c80c9008e15dc0638003114e1c1c41f87c50e3e310c06080c510ee31fc59a8091154a28bc10a824d0372071c16780cd0e762ef418488b51922037c24e82b308c20dc439f826b0956095c3d681df001e055c38a8bc7110e0cdc22d8bd300aa22ac40386ef0269015602a8caf11b20e9421f836b015a0a74099848c80f320fc023870710ee008c00188a7115a09340dc88ab02e62294257852711ba077c3e2871f0c7a1f9c45a849d056609ac2558157034e04d40d28465027d01de45880470f8a22940e780770fce22940118003115a14ec0238577018e030400688b501be127415986c708c2132c3d682f105260504026846e80ef008c456800d0006229c01c8047049a05cc257823d100a0a6c1788877107e19940ce81ad034e16d42cd81ca808f1f9c0234071920e32bc12140478fe2011a014c8ad02e600a4074800d018208f2023c7f7004622d44598003114e1274458826b000206dc257404588ce0112001c7e70fe2000a013c10f11e9000e45a800302aa100c4584003804e229401188ad00060d141a188b101be0ffc45787210f8a073a001c0231156009c4528679000622d424e88ad0e1e11ec263870f116a127442087f50fe62204294879b08aa034c45883eb0fb20acc3a484f100ca159c0238537061a0c9402d40278e1e009a025c4bb09161202022c26d04dd009e3f888b3004622b445880df0fea012c4528023115a000c4598335116a127423d87f31162167c455846109e21d2415980df097613041f282b70b62009c1598461108222cc19a829700520f4c265818f00ee188c03c8529065e23cc023830d07ba0df41b980e7053604b40384027915e011401385cf09c5009e0118b3501222bc412f80cd0e762f4c5de88ff114a22b426384c50fe61fd43cd88af011a121c607818b05ce00b417688ab116a0acc6218caf18fe127464887b3013622cc19a83a1181e047c3b086011132308434f86a1110e1a3c43c86970b92234c48386bb02f207f40a78517194e15944038281004d026e45788a50b9e135a025c721110222bc0c78028808b11841f587d90f460d342b3835f008e0c3402580450135031e3a685328007174401188ad03ba22ac0f2890503be22d424e88a5018e000c33c88770d361c3c3f987f10fea135c116818d08ca0d74276837e80071c3c3f88002818f1fc40638877004622b40ee88ab114a19e442085b103ca24140ef88b5093a1c3c3f987f509ae08b40c6835d06fe13b40298813027a0a6c2ff84630ed222041e882cd1161031e3f8870f000502460a48a2e8007174445988b5004622b448281e503ce22c401488af090e1c8424e826b02ae11843a484f1056622943f987f50f360adc19a860b108216c40ee88ab03be000c405882d104e20ac0b0824f01da0244354811f0bfe04f423680270f860a02048c8a5004622b40ee88ab0aae22cc45a882b104e22bc45882b3066a12742a780c708ca0d64084846d0a061e8c3e185bd05020412001c023115a0774455857d15e22c1c0e18b35116607940f388b100522ef416288b5120a22bc243872108c21d2427882b317a622943f987f50f360adc19a849d0c16076c62188410b6231fc60781df19223284409829b0e06087407685570122031c354811f0bfe226413986a10d3e11a42f08a1f0006140c3458299077e0bb412f87a3019a28bc085858d0e760294379858303c21f0c02a874f0932074c657421d804622b445981e503ce22c401488af043a2292127c82b104e202c45784870fea1fcc455852b045a1f0c23282810269074e41984cc818f229401188ad03ba22ac2ab88b511620acc23088b3066a077c24e814b049e0fac3ec8567069a011c0e9830c8123096412684eb018e0242127c8a5004622b40ee88ab11660cd40ef8001054905b6127816c854b155c4598797029624941b9416184b209340b041db9166008c456890503ce079445881db06610a566578516845b2204116428b910214a41164289898e1f643de4285994e148a141c0d30ade135a140c6dd0de6230a13fc5730db1091e291824684f31e6c2ce426398fe1e1212bc8b50926182c05c84aa848f058c12342558e6e04bc447422d8f3608b210cc635043108762e784d6840f1f1c369887480ab220c5e3820717b61a5c33586b700aa0872129c33b1191093e3f082328493053c0fe4247829e0af207bcc2501ee16fa052c2150fc20292121c179194e090c15e421d82f2234c10e82bc8487145c0a7421d8e86053a0fdcc8303f5083e3258ca4841b212c35c41fb909632620f9cc2b187907ae614869283d330a461e400b801619f20e1c20f0cf9062e161867a8307002c33d417999b21afa0b1ccd908e1053e66c838c829701f42c9402987c600a20a0c21d114d04d612188aa81a30cd424a40bf81da03bc05f40cf81a2033a08cc4b7023103fe07f88ac822f0b8c1f6410f814e0a0a074c2cd06650036006814e81870a2445840a782da0ad2052c1830dfd) (ReplayFast.packedGroup 6 0x31fc3f38c9103b2097c0018257166a22dc19a87e703b2324463f849d115622bc41f82b3177a2adc2be8b0700160b1451781ad0732126c39d8309114a1bbc39083a11842310c262829110d20fdc15084b908a21ac40aa80d115e2077c0f281e700fe0bcc09a815902b60a1c01088b704ae2cd419a87e70522000c24e82b307ee1ac4262845103ca05640ae827b03ce01fc25c848b15e203440ec88ab0afa2c1c517815508a621a46488c7f0fea2ef455b800b058a06b41cc849b0e760c2445288af0e420e846108c430b0e173c4808c0f007e1c7420f83e70d2e03bc46989070d760974058824d0f2a1f3c13b819b0132194a010c8a7154a09343e7887b087610a41fc84f9011e1244010814701de1a5c46989070d7606a406b425f8fee1fcc23f879b011a2bc439288f5036e229c552824d10f606a40dfc3a118421c7420f869701de234c0dc89070da21aec612817901ba07f4047814f037e13e20dbc7210fe61fdc45586ef0b9e121c2e884d709c61b6c2ab885510b60c9c3a789308353303c3e287070c7a06da06bcab7145e21ec27c808f1922229462180dd184a1b440968785060a058c31d81fd029e06a465181e3143e035a12ec751083221ba12bc7e7116903b607687bb0afd093e55b887b015603ec15f40f981f21df42bf402980062adc014424985660e4a0dbc36706de03820aac399166a0552058c57d07321c9447a8bbd156e2a8c50f82c701ae037405881b6848f140c31c42438f8a0dd20aac8f503c2150c10a4029966a1cec5788028804313d40108154848319e4208847883df16b446881ef046d08d661083a10b5108561cc8ab7114e2a8c2c3887b0afd05065178aa310f60b7c0a0409d945e21ec50f88a50866193c04e8141011d03e6517821501f222920a0ca2f114a13e42858140830705b40c1422d85ae060a0b6c16d05ad06b60d682d681fb0e84610878d018603f210ec4d905b506e646984f3037107ee27a81fa84332c1c392420d8ef211f20fdc6b701de07aa07ec0ef0b7e03f20edc20d03f6076a038cc8f00e1083e2e482078d6e07ae469890703b705e40d2814f03f907460a3818b0f1a0ca4195820511e903f64698c2509e61b440dc40dd8922146a06cc0190f1901c663f84b300e1008601080fd1291029622e80dc803308d405283b701b22cd400c8ab6839b1b9c39187008343051432181a0803b07440e6803d003906866488c0f18fe068206ec26701b9076636b800083ab22c4227831d062906d62df81d5015a06d20d5c78d034506861d086d10f0a3084061863b01de0c14191820f120e1aec0d581a0834713d42df81d5015a070a0b9c3a102e506860d181a103f9075e65181a883ab0e8402841b58d2e06d2038c6b700e106d635b81b483a70d843d141bb95e222a416d80af166a01bc552418999220e840c48c7f09e606ea0e1c69711a606ea0e0c8d3016206e20dfc379034906e63a286bb02f207f40a782630355007e0ce8697003730940dc81f30036007c46987370377241c10681a7034a09220dccc2503e6234c48386bb02f207f40a781a503561e2c3608784836f239409641b582f2234c15e8907034a053a0b6c29902da011a0d6c39902920f620b1cca902c506ae6548294835332a429141a7994e058a0d2cca70529068e65781d882f332bc0bc41a1995e141a0cec2ed03d5062e445868e828f051c347418991161a420b9c1470d21029e053855482c316142aa415583aa0ce20a2c66b182d050e49988a2814309a40dd80a0827309c445840278272009a059c0b3116d042e262810a808b0114454404b809622da0a0c3a9015504fe422820681a3034445b4139814a0e42099c4c701a5002642d8008825f0fdc24e833505aa0dfa096cc91190a3254654885d048d047e45a87ad0a8d042e1fb810482132b2456581d103ad02960528046820b0b44487407f85c601fc2d340ef98420e842e4407f80fe09f2076c0a71621037e215808e804f14842c3842b154a009a063caf10d4d02ce37483188163190c22f40ad87421e82050c5150c65026e0d7866e80f32adc03c40918bca20ec42a877a80f3229c5518587073501de44b82c1096a1a8c27c40558dde0fba023c29908b1011634f81390c0100c616b81228053067c066400380061fc445b4023825e0fd2006c79b09bd000e38787e7008e000c4588729114a167c455867909ad000e3f387f1116a127401188ad0052131c25d804700062294458859f01be11840e584f10e920acc4558679001a011c43b8023115a00a426384bb0982000c453824d02e6229414487c50e0e20fc0e7860d0c7a132423f875501de15cc4a3804d0f4601941b08353037e015c09f81a4801b22bc006835d08fe02e40228951006203042bb83e30f6601343ec85468063000c453803901be008c456824d02e612bc01881a7091a06940c4848e808b22b4006835d0566118424e84c70c1a1d3402280c10aee0f8c0268546808b229c01c88ad0976130412681730e1612bc0d381a1088a09741e783dd01c602cc1ca40298046000c45388ad049a06e44558047114a00a433c872909ad00a60118003114e22b412681b91156011c0b988a500aa22bc01c867900521d5c3fe83c5116a1274458853b001a037c159846104d608643d6807706ba118424e88af03ce14941f1854707ae013402280a080ef))) (q (q (ReplayFast.packedGroup 6 0xfba014c8b7098a1f1401481dd007e00a4333807f116a027c09d84d6807f229c0fc80c1018a12fc15d80ca80531c1c43b88b7001600a445588a50cf2173c26b4029914e00e422088250b6a22c408588b5107e166a006c77508e5002e3f8800b115e003445987c5116e00a439080a7012e07143f3813b10ee1c1c3f5883f0fee016c1b2874d114e15ec45a86d51162093402680070e9213c424e82b308de0e5419287150ace0d4c186871b006e089c03e80e4805322bc390800d1166002c45b88b1098a00a41b2874d038a1f9c0c6857b116a0a44434870f009a114c24e82b3010200fc16e837e80530034053400b801a22cc00588b70eae029a00cc70f082d002e3f8800d116622bc383887718fe002c05584a303ba308459a87c5177a310c0018ab70032002c0ee800d116613143f388b507be029a00cc7e70e42029c04b81c5107e10bc38f88b519221c3c1b28121154a179c50f82bb026620e4023816d03060b2c26084bb07d622c45e986d5064e105c162846f05661d2405e871512a62294517838b0f46159c12e804303e20d4c49c80190e76201c067400b801a22cc00588b70eae029a005c00d001622cc3ab80a6801722bc0148721177a2cd40018ab7115615f4583800b058a02ac610800d11661f1462188b101620d943aa8759042631fc04b81c50fce21dc38387f7107e10bc38f86db154a22d464881030daa2f4c023816d05961274159804d0e92105424d8065072a159c38a873b12a60d4c49c88070afe23d4067cc0d083e033c0ce81c2819f303420f878d181a22cc2e481e901ee12c2058c00d014d00a600688b300521d5c05340298fce02ac45a849d07ee32445de8b3500062adc455857d160e002c16280b1098a00a41848c21001a22cc60680cf154a035c1b283df10ca077c007841f033a0d9457888af0e4222ac2be8b07184222cc3e28c0d177a310c63f81c50e0e20fc217871f0d2e0634081837f0596034c15883eb072a01941a986830d461adc27c808f01ba30940f988d3120e069c0fe814f050a328c3c286d1186612c43b1816481af003405340cf801a025a058c8a7001a025a055c00d11661d34053c8af11661f141d781c5020610ba04bc8af0e4222cc3e283d1038900363f8800c8043091c453400d801a22bc01087f30fea223445285310dce1f6411785130f0e1622048c7d904f1009e0238ab7051e03b2006c7e71162000c45a8b35116e00845de88af18862adc04b81dd013e127c22587210e1e1fcc3fa84c10976287c023816d03060b1404888a50fb21e6c006894f0b3a094c60787cb0ec21aa4196876f0426173c244872d0db62a945788be917a60b2c353868b0e7623fc42d86d5116a22dc24f8c9118fe105c3a4878704ba28bc216802701e606aa048c8af0fea1fcc01088a70122229204bc021115e22ac3fa87f3114a15743ec86ef0f36167435485130b1102463ec879b0b9e1aa42ce407f8b9e2292010c7e70041010e0b080a7126e010a010c8b10fe20082021c77d0bc1008601088b5114a0acc04b8043115e12945de8003116e077419a80a518fe012c41f87f70fe61fd4068807315e2033c04881d300fd02466078b09116a28bc1cc8725114a1c843fa87f30f3602343fb84a5116e0cd40448ab703fe06b409182ef056632441d08c2118862f4c0588b350bca02440bb86db0daa216c20b87ad094209744a98203112e1c7407e87a7143e02aa058cb09116a28bc1cc8725094a22dc19a8089156e07fc0d6812305de32441d08c2118861cec184871d01ae22d445287210fea1fcc3cd808d0fee129445b833501120acc6488c43090e17442e786db12021b5442a885b181e1eb425082030161035e552887b000a03f40df82011639033e452879b114e173c5e981cd166a035a04bc021116a1fc404f404391621fc40018ab7004222d45178399045a06b445280cf0afa22bc25283a118422ef445b81dd066a02940258249011220fc3fa87f70fe603443cd8af10d4e0bbc02185e50e6a287c1f48bd3114e2a9416586d5064e105c08484d90e9207c412e88970376080c4a9882f11fe062c04b4043916e22d4252833503ba012c12487f701a204645788073107e02940ec8b35008609345e980d680870cd40ee88b50566129412285e907d21b54193874903e21c24155835506be010a07dc0fb0d45046645a825b03da16040e540d7956e22d451781ad07321a9c39d88ff045a0bbc18484a5116e0cd404488a50e4232441d08c211886229c55185870ba2173c43d821d09b20fa448081d10daa303c3a4820301f9033e01088b50fe2027e45b83f7074d008601088b0812f32445de8c4301fa303c03fc8af0e421f1421789010206034a010c7e7004222bc03f8095812222d415986d71156195c37085e50e421fd40bb87f10db61fcc3fb88b700e61b5442d888d093a1d240e5847702ae09644528335115602343a78435012a1eac041835506be1e2203fc753116a22ac00184c5093a22bc01085e50e42229439a890b114e096408c844b114a15d445a83f708a61d2426288690522127419a82b30dae07940f3822300fe056406787cf007e057c21d83eb013e04dc3db838f07aa017c04b40b191ea03f2010c7f11156000c59a82570fea22bc41f8bbd156e15f4583800b058a28bc0d6839909361cec18488a50e42310c45b8335093a) (ReplayFast.packedGroup 6 0x18400188b31942327c416856508ea1e2c3a687d904fe1fcc14188b3027e17443a688770fea202c26b8831102e197c3e0811d00b21e3c1da866f0a21018655282cb15e213e202bcb3500c22a8c130801300062adc453858704660e0416b81230e76005400688a50016310c63f805680c331fc59a8003001a004c517814907320e0455b81ad02461cec00a88a5181a002c6218057154a22c45e9832101861f9c648801f0b7e287c2f88af10049015e60687e700ae32444588bd3177e0c84061878d00fd015e2e7805680b7054435540259612093c4558ab701be0a3200ccb0911562adc4538aa3042a21ec27240139166004c4528679017e135a009c003001a1fd400c8aa50afa22cc59a88b7156e229433c87910fce28bc1cc887b002623d4388879b09ae084c458818d0db601340328081160d004e0018ab7116e003400c88a7114a01843f38a2f035a0e6445a849d192212ec26088b30cf21e4461087f5154a09840058039049a303459a8c43004a000c00c800d114a1f9c0058c4301e2015c6068bbf166a2adc51781ad154a0e6443d8a1f00861cec20f8013002a32445df8c0d11622f4c190878d0b7e31fc00f40258f361dbc26b821311622f4c099818d0db60c84159804d0daa020458381c7019a01ac345873b0182009406184a90e9231fc00f80630b7e17c450f88b3116e016c5df87c5058e073c49c856680d722cc33c87f517a622c43b78a2f181a2adc0d680cd0e76030c1308399038e1a2c58388b30cf222d415988b7093a324461087f510ee310c50f808506ca1ea403587a318fe007c03185bf00b617c45df82c70e0e0d4c3514085992230344598c4311f62efc3c685bf18fe007a040c6d5116a0acc24e83f30dd20c9c22481f10e2d01fe2df801e80c3000c4528019154a15f459a8ab7145e0e6443d806111ea287c55288a7166a2bc410e8659021d01f610e80fb021d019650f80f880c730344598a47148a078c088813103620042030c003156e00645528a2f10f606b41cc800b11620c845e9800d1166229433c87910fea303459a8c4300c222cc45286790bce135a030c0291112324436a8063116222d415988b7093a1f143fb8901039e06342b9837f009a0182031cbbf0f1a16fc0098c7f0d16007c20f873b143e010a030c2cd023d016e6108c0d1886107c0ce801f0d2e03741638ac906f2072410740578276135a008cc430d16030c0ce85c90021015612188b280a717240f540199166229433c8019017e135a00cc00d00061f9c64888b51166229433c88410b621fd443b8ab7145e06b41cc86ef001622c4190813f0ba2161c6068b35116e310c610849d18fe1fcc3cd828b0ede135c2e7810117a62efc50f879300aa004c258868b0e3a1a5c35b817903fa053c0d2890711a6172443c88ff0e76058443d828f154615c42fa8053003218ba02ac8a5100e154c09285910fb603ca024cc4300a21e84008403f9886005438e86970d6e05e40fe814f034a241c46985c917a6030a014c8570481007e6108c0d003e22ca008c697040d0036387800b001a004401f88b08023003445b84c5002222ac0ee891a802300343f388b1116a002c0018833116e1314150812f05b2145402a88a4801b22dc262800b11620b44014800b1162012445b84c5002222ac0ee87e7116a127c1de8483116a114c0ee82d1098a21a42248343068a0e0c1c380a5063602e4265884303aa0032014c8a70882060427b8436802322dc02487e7192231fc6218c0d116615a40058029177e004c458832117a61a2c59a80030b0e131445a8105154609840ba8ab7059605b40b0873b11fe21e4028869715e208743c685bf0f42234c48386bb08a6210443b85b10ba20b44150886905661d24029801115e2210445988770b6204fc004857d0b0e15a460688b71886077c0ee84850d362c1c26a84f9011e13a432186d10f0a058c15e814f03ae11d42b281bd0776201c1dc852f022a015a008c01108a20d141c188eb10860c5411d832f0136028202bc1110365012601488b7098a002c45882d100920f4c19a80e901a21f9c45a8001052221a41598955025e12740408497005e045c3e682fb010606142b3843900c20f741f3891c8093002c45882d1116e131402d88b3001622c416888b7098a01240c0819303220d741cb88ab0fce22d443482b3093a0dc423184b903be08ac10b829b09a621042d8869b1026014c26a87ef00ad016e4538441030213dc21b4049801622c416888b7098a1f9c45a886908a61f34159843d0872016c001800b116e131445887e7116a041443485b105a21f3422188b310ee014c63f82910102055c15985d1184200a45df8013188601242be8aa304c205d44598877192230345df88b7098a2cd40ef81dd020e078434d8b0715e20c2420f819d00f21a5c04780dd184a07cc46989070d7613a431d8927025a0c141d883fb00ae018a024c23b04d220cc168863107de19bc28a81af0091016e45581dd0c0608ec05c831b02a10126197841a80531c8400580291162229c45b810b0fce22d201fc2d1114e11040c0803905f222dc034824d07a6131421b844d01d2034422b873d0126200c10588c105fe0f74414812900920212014c029116600fc45b81dd098a1c3c48d403f801600a445887e7116e22cc45a88ab098a000c09782a105b2229428a86ef1066)) (q (ReplayFast.packedGroup 6 0x343f98003001622dc009800911561f9c45a8001114a1fd43cd870f1162003c00d8c7f177e07743bc804509820c8459a8a2f02920e641c08ab7035a048c39d802d17a61f640348039049a32441e98c430266094c607832d004e12244378803016d00f601c83d305f6207c17e82f5030a200c0cc8197029a05ba013cab7035a0e64091873b11fe2c2450f8653051e009c12a8005035500861a8808680371c843f987f501221e6c3b0894f0e621dba00ac0ad0041003e45b800911560774584800b0026003459a8c4300062adc61083350742128c02587e7116a324463f88b1064202941248a2f02920e640d6812307021cec00788a7154600642c3887b002a2f4c441818b0d2e006c00987e7116a31fc6218b35001222ac4588a2f0292000c1cc8381156e06b4091873b001e006400a8c210742002c19088a7001a2f4c441818b0d2e21042e88587154622dc05282b3114a077419a84a300962c2439085cf090e1fcc1f4870f143e2bc43fa879b0daa215442d80d1082e1eb403c828d1202023412e85f1181e128409c81a080372efc3c680fd09ea303c077801b11a605140c484e909ce08140478af109f1003e59a800900062adc00987e7116a22ac4588a2f035a0e64091873b02920e0445b8335049202940058779094602241908c7f0002324400688a503ba012c03a83a118422c2462186ab003a096c447803d001222ac00987e7000201d445b800b116a22c43bc86ab04b622ec01c833504920294251808903ba012c006803f0e1e003a01fc8410ba2096c45b81dd066a128c025895707d21c3c06881511006111417b403d954a21ec1db801517a6220c0c586970d6e05e40fe814f034a241c46980ef09ea028c2f8402191a60622007c6d5116a0acc20b87ad0c9a00f40c283e302e201044484009802600243f380008013002c00987f50012229c4528039049a0d2400780bf0d5218dc26b400f80062cd42be8009114e2a9450f8047156e0b2c00588b7001a004c4528a2f049a0f4c01c806715e20084329834b01c2060c0b680430e7609940348c21066a0e844588321001e13045e9803f0ef21aac63f809904aa1f9c6488011181e0dbc024818d0e7d012633c84d6807f1f9c45a402180fa23d2007c00b11620c8400983a1184200244538af1049a0f4c01c806706962cd40018ab7143e060c0b68aa5008e229416588b7001a28bc021873b04ca1bbc2be8c4317a600b401f8b3500062adc50f818302da00245528047114a0b2c00588b7001a004c4538a2f00861cec132824d07a600e41a58067116200b45e9832107423084578857d188617a42f38719047e07940078b0707c6220c63f824f0316023c34b85f109ea03bc46980210b9600ac39b81db046a16fc607867909ad00fe01f8779008a22ec029823d18fe07740f2888305a600ac583818b11221cdc12786970a2a023c3a385f1192207ea01fc7e71169008603888b48013008400480130fce000445a88410b6217443fa800b07a622dc19a849d114a1bbc2ae87d9007e241445887790566012405f86a909ae063c07a865b0ade18dc40b8303085a1ecc0a5816b0a2a1cac073812b026223cc026821b01b622442008866809b0f4c1a4814300720e242e386d30cee182416483fc80931f6433c874d04fe135a01fc8b70fce22d424e801308962cd445b801300062adc00687e7116a2bc40cf8a2f0732031c39d81690016229445883210dde1de45e9868b0042287c2d888410002015c60782b30fb2157463f8c910ba215f462181df03ba07940f381e10a4a2c1c1f180c3005e00fc0868141011e17c40da8c9f100e14fc34f831f008200ac151821708120d2415b8600808b093401c834b11a100fe005802f017e09341a4889b09ad00860018013001a161c0058b35156e0124551826102ea0b5c11688a511620c84517887b02c21cec13283a10fce22d4458804d181e3084016871d17a631fc64888410b6217442c38c4315e2087401f80fd193e32843c584750aca2efc41687f7090e1fcc2e7802107d2035409e82b709c6135c42d85530a8201140c3404d856622dc24e83350fea1fcc33c879b0f220134387839506c201ca02bc2b3116e1bbc24e83350fea1fcc33c879b02fa0634289820d06c20882024c8b7001a000c3f388b5002600042be800b07a62cd46218ab7049a00e445288b10ef228bc1cc81ad045a012402c87e7116a127442085d10fea1c843fb87f30b9e0fa4193879b09ae02340c78057036d01665df80590e762bc43534059981e2f4c45b88b50ef20c8403483a1066a30846488b3504ca00b438e88ff01fa21e447a80ef11a6062464f8ca109ce108c5788725160e01d4124805a80af07b43554053966a078447a81ef043101263fa87f30eda11ac33c85f70edd004e59a8003002601240238053156e229c551858705960eda029c003002601240238b09166a2adc0298003002601244528a1f008e2cd42c383b7156e28bc1478a45148e16844558b090262082447a8af10e49014e55282cb000a2bc439240519842310c5238a4503c604c42d086b70362014a024c8b300ae15a40098b09181a003459a800b1886000c55b88a50fb21ef414c804702da2efc09183810e76005420f805111622f4c190878d0b7e1e8463f87e7192201240dc8c9f19420de4368882d084a190c4a284e9011e) (q (ReplayFast.packedGroup 6 0x22d2002c49d0cda0e54054829d0fe20a7c39f848f01761232001c70f0fe2181a000c7f1001600244538039049a003c0068001114a00141e988b7000e22c43bc82b3002201d445d87e70006006c00a86d50032004c17d801e80071f9c00588b7000a003400088b10ef20024453801100ea22ec1598007093a0cd401c824d114a1b9c2ba83d30112000c36a801900260cbc25e8311122e14140418709026200ac075835f00b9000e00580010006003c002800d116222dc00488a700d21274008833501120294124801d145e0e6455b81ad154a21ec0b08c210fce32443bc8075117607745e9801706421a2c00383a1007209342f288a50aea0f4c62186db12ae1c84394872705f62efc39180e115e2136427f88ff031600841cc8ab7035a21ec0b08af109b213fc01c8349143e255c36d8321116e222402485570fa2303c3d780fd009e02bc37480330b950086010824d07a600e407088b105f602940ee82b3093a0cd403483eb0f4607541ce835b026e054440f814d09c1008601083d3114e00e42f2895705f6001c2c580410a2a061448b814d0462112a010c0b30dd2172c114802102a6207c3ce84e0803f22c407188f9065e061401b8892802b179436d87290e4e1c8c1a4889b0e52135a009c14d01150046002800d0002001c0058009114e00e412688a50dce15d445586570fea0d2400887d90aba156c45e85130b110046002800b07a62294000800d001e000c45888ab0012229c1268007007203841a5801106de01240c6805c8023303c5838af1143e011c39288f9154a2adc165816d0d4e01dc3f38c910afa2f4c00b83210d160e846218c21012a1c745df8a2f01fa093c3d340098002229439a88ab001a001400788b7000615d431286610cc62204387830b0472087c00486c90bca002c42086db09ae16c445883890daa0634159864d0b95003e0068001114a15d40058005116e027c455806f114e042c458400d8fce22d2004c8570aea18940088663044a144c004893c800b1fd44598001114a2f4c005801711620c8434587e71922003c45b8003156e00544538aa50216001439087290e4e22045df83850cf22c2450f8047059600c463f8a2f01f2004a002c00b1166000445288b1001e22dc00a88a702162a940068bd3002e0c8434585750fce00140018ab701a60fac3ec8c7f145e0e640d6887b116e22c436a82b307e600645178aa5143e010c50f8a2f11620acc4538aa50daa0c845e98c91116e127c459801f0cf202040c684d6803f2c2407c8013177e1fdc3e281cf023d0066169840a802b000c006885b0daa000445988a511621b5c37385750fce001445b800f093e1794005813f0c4a198c440870f01a60fac3ec87d5014a0acc1938749089214dc1f981570a2a0f8c319811f097a0c6c0ea83fd06ba073c19781f5005e0f543ba8066801b1fd40064013981a22cc6218c21002a24e43bf8379085606c444b871d11fe1a5c43c820e801b000c5178399116600044528bd30016005c45883210d161b5c2ba87e71922003c2f288b7156e004c4538aa5049a00e4085887b18fe21dc36d87210e521c9c4408bbf04220e143918275023619e42a68031143e003400acc21181a22cc62184cf11fe21e40ce801f0d2e16fc02880d88027000445288b10aea1f9c00185e5116e189433188810db6135c1488157079900462ba84fb0c49003e3f388b4801b0fe4351816707aa019a004c5f311e1001600088ab0cae1b8400288a70e0215ec2bc84d6800b000445586570afa2c1c60688b30016005c0018ab7000a179450f804702da02d44528a2f0aea19e439a882106f622c45e98aa50d960c8416580f9112e1e44444802901a6215442d8c910fb21f544618c21037a137463f80110f4e2bc41274005916e002c458810b0fce22d2000c7e7001e002458488ab0026003459a800b1886000c55b8005114e2a8c2c385d10b622104130823311622f4c16b812307020c84345873b114a006c5df88ff00020964128824b02262bc451780190f1a13d400a8145013a13a200ac321116a0f4c45b80ad11a602940c484e70a7e223c105831f07ba008a000cb350012000c55b80051546229c2c3800d0016003c45288410b62004c3f38001145e0064130823305ae048c39d88b106420e045e9868b116e22d43bc88ab093e077458483d3002a019c02f807b005e08dc036817102a607da00acbd300362efc3c688ff116e22d445887790642310c00a803b006a00bc1128737192222d445b8c43066a01d439f81710dd231fc26981950826068c3548767181e204c3f9876b102d0056458832109ea05cc64888b507a603841a58af1086613a40a280ad11a613cc0e08c0f069e0db41b781890e7e1cdc169881e800b000c55b800b116e0034009800911561f9c45a8001145e077400788b1007a009c552887b049a0f2c12d88a500362cd40d6839902461cec5e98bbf11fe1de402284c1064205241c0802d00d200e45848c43143e23e432980f915e2095400280250f1a13a427a8145002900f601c824d02f605fc2e540278016004c3f38001007209341e98067001222ac00987e70002093445b83cb04b6009c00488ab00261f9c000824d116e002c45a81dd00720f4c387802101c1009e0058013001222ac3f388b5116e01a445881dd001e00043bc80450982229400d803d0e56) (ReplayFast.packedGroup 2 0x45488a3000203fc45240018002000c26387f1116d000e00088e7068222c429d88af0e420f84064800303be07740f281e70e660cc41e081c511660f1c1e4818d10ee1c1c38f8525055a00144558055024e1a743c087830bf9001600287e71169000e00087e70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082808004000000080001000000000000010008000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082808004000000080001000000000000010008000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082808004000000080001000000000000010008000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 87, 100, 156, 175, 206, 219, 227, 229, 235, 250] 0x400082808004000000080001000000000000010008000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)

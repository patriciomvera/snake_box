import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be33c4f88f)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdb5af24a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba36c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1288a0)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb215c2a853)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123896)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc157b2f4)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf21dc39857) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17a2ec4e89b)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdd5b3364)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19426845)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122894)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc35863)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x124898)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb8569236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x15629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xeedd63aa)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1942a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdc5b1360)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe6dc6250)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12781e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x20238440861)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x6a054)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xed5d3254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da394568a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b724c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xca58d240)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be35c678c7)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd95ab248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba56d236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d80a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3544e895)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10f195) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe65c5250)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f88e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee1cc2b853)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12a8a4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e88c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1be36c4f89b)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12689c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbe15c27847)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd159b244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x129822)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa25449815) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120890)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da394668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd85a9248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12b8a6)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc05792f0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcf597242)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c7250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc758730c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f42e83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe25bd24e)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7506a)) (.fork (leaf 0x14227448821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xee5d5254)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdfdb824c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde1ac2784b)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xea5cd252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220430841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x133836))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12581a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbc5712e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf1ddc256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f80e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe05b9370)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc2a853)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22644b889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x87)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12a824)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11e80c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12681c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1942a845)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120810)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x610a212422843084)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12b826)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1be35c4f897)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc638a)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12789e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x101147) (leaf 0xd219c32863)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeddd4254)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x105603262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd259d338)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe9dcc252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd9dac248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbbd702de)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d88a)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3545a895)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1b23542c855)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xecdd2254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f636c5d89b)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdedb624c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0x131832))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee19c2b847)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd8daa248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c4e89b)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122814)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c738c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de39c578a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdfdb836e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe618c29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1a233c2884f)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123816)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c668cb)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12589a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbcd722e2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf25dd256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3c58d500d9fca2c5a805c9df0a8540264f08268a00f27741285005849e1dc44f5500391322b0c44e5001902e3ffe46288969ffb19e454186769ff710d47fcc6110ced3fde2ee85df13f53fd63b5892d0f353fce7d58533101a149a7f8c0f313cd3fbe678878919e53fb666c8faf19b53c4e37686ef0de21bcc7d387fd0ffe27ea737c9e701de39bc07a4fcb80e601aa7e2c2af1cee0ada7e3cb4f16a23f5629f808113d13f465ea8fad17ad3f365f9861d17e93f265f18a3717c93f5e6008fb518053fa65e08bbf172628bc5ca4fe39752036c5d54feb9fd62eec5d48bab1fba3fac7f08fd317763f8c5b48b7917163fac7e98fdf17763f8c5de8ba117462e4c5ca8b8716ee3fa45b34fdd96fa28b45bf4fe397562ea45af8a2516c13fae7f58fe31fa62dec7f08b6d1fba2d747ec8b4d1fae3f247e68fd11faa3f1c7e28e491c8e2b727e2cfc515d53f1e7e38af89fab3f545814fd19fa22c427e6cfcd16413f267e48b309faf3f5c59f4fe39fa63f847ef8fd91fb62e3c5c88b7d16fe2de45b48b6b16be2d845ac8b4716723f8c7e78fcb16322c6c58a8b091e262c1a7f1cb2916462c940718fe29fd73f4c7f08fdf174a2e9c5c98b951fce2e2c5bc8b6b1fd32d5c5a78a1d16a13f9e5ca8b9316fa28ac5bf4fe59fca2c147d48b069fcb3f2c5844fe38b72279a7e9cb6f1f662dc27f0cfdf1fba2d6a7efcfdf1fc23f4c7e78fcb16562cb45928b1916362c545848f11160d3f867ed8b3a9fbf3f645a44fdd9fba3f6c7eb8b3c9fbb3f645a54fdb96663ec459a4fd996823eac5a14fd79f923f4c5974fc99f9a3f2458f4fcd9fa23f345874fd19faa3f445804fd59faa3f5c7238e4515b53f5e7e28ae89fab3f1c57b4fd39f923f3c58e4fc99f9a3f245864fcd9fa23f3457f4fd19fa23f4c7228e4315b13f4e7e28ae69fa33f1c57a4fcf9f923f2c5854fc99f9a3f2457e4fcd9f9a3f3c7218e4115ad3f3e7e28ae49f9b3f1c5794fcb9f922bec7e58fcd1c7e38f45694fcd9f8a2b827e5cfc715dd3f267e48fcb1c8238fc56a4fcb9f8a2b8a7e4caf11f8f27845764fc593ba2b7a7e1c00914f2002a7e0c00914ee002a7dfc00914ea002a7dec00914e6002a7ddc00914d2002a7dcc009149a002a7dbc0051416001a7dac0051412001a7d9c005140e001a7d8c005140a001a7d7c0011406000a7d6c0011402000a7d5c00113fe000a7d4c00113fa000a7d3c9e313be27da7d2c9e113ba27d27d1c9df13c627ca7d0c9dd13c227c27cfc00b13b600227cec00b13b200227cdc00b13ae00227ccc00b13aa00227cbc9cf00153e564e6800a9f27272c0054f91936e002a7c7c9b500153e364d9800a9f1726c40054f8991b2002a7c3c8d700153e163cc80069f071e5c0034f818f2a001a7bfc793000d3df63c880069ef71e3c0034f798f1a001a7bbc78b000d3dd63ad80029ee71d640014f718eae000a7b7c75500053db63a9800a9ed71d440054f698e9e002a7b3c62d000d3d9631580069ec718a40034f618c4e001a7afc625000d3d7631180069eb718840034f598c3e001a7abc5f900053d562fb80029ea717d40014f518be6000a7a7c5f100053d362f780029e9715bc0034f498ada001a7a3c56b000d3d162b480069e87159c0034f418aca001a79fc563000d3cf62b080069e77157c0034f398aba001a79bc52500053cd629180029e6714840014f318a3e000a797c51d00053cb628d80029e5714640034f298a2e001a793c515000d3c9628980069e4714440034f218a1e001a78fc50d000d3c7628580069e3714240034f1989be000a78bc4dd00053c5626d80029e2713640014f1189ae000a787c00709aa0012786c00709a60012785c00709a20012784c007099e0012783c007099a0012782c00709960012781c00309920002780c003098e000277fc003098a000277ec0030986000277dc0030982000277cc003097e000277bc009097a002a77ac0090976002a779c0090972002a778c009096e002a777c009096a002a776c4b100113bae25680089dd312940044ee7887a0022772c43b00113b8e21c80089dc310dc0044edf8702002276ec37f00113b6e1be80089db30dec0044ed784fa001276ac27b00093b4e13c80049da309dc0024ecf84ea0012766c27300093b2e13880049d9309bc0024ec784da0012762c23700013b0e11a80009d8308cc0004ebf8462000275ec22f00013aee11580089d73058c0024eb782c2001275ac15f00093ace0ae80049d63056c0024eaf82b20012756c15700093aae0aa80049d53054c0024ea782a20012752c12700013a8e09280009d43048c0004e9f8242000274ec11f00013a6e08e80009d3302a40024e97814e001274ac0a500093a4e05180049d2302840024e8f813e0012746c09d00093a2e04d80049d1302640024e87812e0012742c06900013a0e03380009d0301940004e7f80c6000273ec05f000939ee02e80049cf3016c0024e7780b2001273ac057000939ce02a80049ce3014c0024e6f80a20012736c04f000939ae01580009cd300a40004e67804e0002732c0250001398e0028023000d39860028021000d397e002801f000d3976002801d000d396e002801b000d39660028019000d395e00080170005395600080150005394e00080130005394600080110005393e000800f00053936000800d0005) (ReplayFast.packedGroup 6 0x7d40f191d980f601dc4f488af13c9475e8468fa30f4e225a8eac9eb070a420a8e9c61b0e7a1b9a8e8cc910422324a8e7c9ef215a42344b551cd96be44045b051cb977e2f042f685e71f4d47266978d3f1a8234d469b8d2914be3492847c61b0e7a423a8e3c4e70b5943ae42990eaa38b27bc4b98975103a42b28e1cfa71f663e928e0c25f051a08e28dfc7a9215546f63b6883ca3771bc4377906ea3731fd44fd51b78faa1f7c27d91b51f4e1fbc4fd51b58fda1fcc7d351b393d63e0c7be8900a36319cc7ac91af9e563e9a8d6c9eb12062adc48251ab906627a27acc66f1eb219ca8d4c2eb05c23e928d3c74b0c2a19ba8d2cd771af2443c43d89e8a34706c40bc51a193de25ac5638972a33f12048ced19513d5466e23489eea333279c2c591978e86170a765c3351d960cea8cac985090a27ba8c9c9e70b8e45d48c8c5d31f4d3e5e0f881f303ee3e9416e8f9713f1463e0da81b71f41463615b8fc513d60ef41da8ed51d663e928c5cec91f4946264f6841502d60fea8c3c5b313c9461650f81e4a30705a409c819b030146060f9813903cd45fe8288fa5007203527cbc40705be0ada7b6c9eb081a0e341da4f899f123db47cb89faa2fb0e8c1d08fa0a2f7102420989f8a2f327a43b788ab101626048b8517793d220e455b883aa2eb279c2e38f3b0b8545ce81e82b0a2e320d44f4516f88fa0e2c237516d91fe27aa8b5c1f51f4945a603e80caa2cf25243375165874a0e2c1cb89eb22c2252449151638bd217ac4fd5161925e24ac494892d1f4e178c2f289faa2bf374c4988dd4a2bb417419b915b90ee21f47d35159913e2a5c450515790ee21cc43e8fa70d1a27ea8aac1e1143207928a9c40f13d9426e09d909aa2a30a441ff514f93da100452e83faa29b27ac1e8813b0775436e17790daa297230446589faa18b127c8625045a08a0fea8a4c9c3103e163c44b51478a6216b2846c81f2119451631a86b30e29450e35486a722831e8c7d1513f903a1e8c44c50b18e5e42c2864ce091c1643244c489e8a27b1cfc3558718a16318c42b98743216144ee38089faa27316642e75137988e317289acc9103f2324a899c8cd1145448630c9120a2632a042e6512f81ee279a896c6310e3944ae4f683970852446a894c83d13d1425e1c59096a1331e1c4a49098a24f27b41cb842b223544963a585530d6242d2891c6150dbd44864d09071223f247c55d8922a23b18042fd4ffb88663fea88dc3f913d944666fb8fbd1bf1445e3088fa6a1e722d487951158f0a246a889c38b08d944463cf889ea21f35dc1a58d78a21b03e44f3510b9f4e1da441e510985de119a883c2ef08d144164f38a2101e5440e4b78ab112e9440604a855b13cd43fe6a88d62a1fb36947dd8da6a1db385487650fb872e118a87cca6308d543de1c58464a1eb1dec7d350f38aea1e7c44f90f1959642aa877c57f13861c62860d0c11c3d43b68608e1ca1d7205c44e50cfa19e27a2874c92b125227ea873c99d132627ea872c46d148e118a871c5c914fe172a870c6ef0dd1437e48e8ad1124143762b88526a1b711f423350d98906435e0dc8468a1ab1a7c2fd50d3890611a2859c9ab216543462bf89c31139433e18f8a530641433633f868313f5432e6e983d31ba94326704848b1c15431e3ef8a830fb943160dc846ea18721ac4fd50c19c323efc70d50bf8c36246a85ec74b216942be85789e6a17722d485550b98d6a1acc7d150b7a0e225aa85ac9a12167186c36f50b18e2e2ac438e50af8b862a3c2e250ad8d621abc7d150958f3e4252855c5752153233444d50a79e8e3d7c7d350a58cde2a8c33850a38fca1f9c4fd50a18f02246a84fcf491f4d42763bf87d4a1370ee452983baa12f27bc0dc9096a1331f5c55f87d4a0bf417c4f4509788fe11aa84ac817118a2282849c6430c9e3ff2848c7430e2d423e35589a10dbd423640e8fa2a1171aac4f7508988ce27ba843c28505023e82842cfa720de1de43ee508393d60ed41de8eb3079e3e9282cc28920b14206215842d0cdd41fe4c3896ca0fb185c337507b86920d147d25079a0f227e40d6819d0ce141e60d081b30ce141de7e189bd128a26744e950758fb22aec3ee507393de25cc565896ea0e323ac4768fa2a0df1fa43f18fa6a0db267c4f7506b870e11ba834c5b113c9419e1cb9065893a118a831c8bf118e27ea82ec85d20b9418645688a513f5417e7bf883920bb21847d3505b8b6a2792821d041208641661438fa0a0af185c47685faa0ab19e454f8672a09b0e2c1d289eb13224132829c5410a7a2794069905181f603f47d2504f893e118a826c76d125a2402825c803100e3e8a824c463208f0be417b8fa0a08b0e4447489ea9eff27a441a8f7f1071410e4f2904106c23e8411f82aea08327941b08073019540fe17a82f31f413ffe4008ffea07b0b4c16c8fa4a07738ec7254fed9fda338a81ccfed19c140de7f68cdea06b3fb466e4fd79fae3032819cfd7181540c67eb8c08a05f3f5c603502d9fae30127e6cfcd17fd40ae7e68bfca0533f345fd50279f9a2fe2812cfcd17ed3f467e88be0a0473f445ef50219fa22f7280fcfd117b540767e88bd8a0373fac5e850199fa62de280bcfd316ed40567e98b74a0273f4c5b950119fbe2d5a7eccfd9168d403e7ec8b449fb73f6c59c4fcf9fb62cda7f2cb291fca)) (q (ReplayFast.packedGroup 6 0x34028f4d1e51a193fb67f691e9241e332a8f4d1e919ad40e681c9031241e3322818d1e919a940de81b9031241e331a818d1e919a540d681a9031241e3312818d1e919a140be817903120422fac814502fa3ba305a8e6d1cd205e409c80f8be8a39b477460a5013a02647347e3900f1f9e40348f552ef8722238c4f552ed9bde252c6f852eb91ce180c352926aa373364c6c891b91b220d8c6c951b9916227a28dac8d506ee279a8dbc6ed0de21bcc37791b70ef63e9c27d87d9236a46e28c5cfaf056e3f148c58238a2af21ec8ab504993de126c82452e993de127c82452e79f5a05c40a48128a41335dc6bc91a524114b967d787a70f021d72971cfab0a5a149a970cfab0a6a149a96fcfab00e201aa96ec743240147067d791c0a5b73eac056808d00d545864e19200a2cf01242839166a30b07cc09c91852301444e4f7847d2225436e86d89eea34700ec8d1511d9f5a447284dc9eb07a2426a8b1c9291256458c8b052d99f5e09041c48238a5af3eec43888daa28f27942bb9146a1bb3eac86e52d585164002827c9ef05f6413a7facfb71fe9415e7d69056a0cf419c4f752d38d1606a45e08bbf0bb61764909811113c947de8fb89eca5a30cec52b833ca59f163c3508ff2a59b3a4c7438338a5970cfc5118338a59327942d78a8520b54b1e44c8a9511414b160be8a3302fd4416882912ea5873ecc05552c188d627ba95fc46313dd4af623689eea5770c6c4f452b99f5e1d7295bcfbd12a54ad648089ea9f7f3efc4dc52b39f6e1e6a7e0cfc1095d4ac606789e4a55f16b44f252ad8b5e2792955c83b13d14aa641b89e8a0ef232c83b52a79f5e08e2952c83913d14a8e1da89eaa5433eb4094529f863227a294ec31d13d14a6e18f89e8a5330c8c4f452979f760e0a94ac32113d14a4e7da862ea5233eac035528f81922792946c0d313c94a2e06589e4a51303344f2528781a22792942cfa900594a0e7db827ea5030ef44f5527f876627aa93ec3b913d549ee1db89eaa4f30eec4f552779f7a10fa93acfb100c149ce20089eca4e30fec4f6526f87fe27b2936c3fd13d949ae7d685fa9f733ee41165269880627b2933c90313d5499648289eaa4c7241c4f552619f82274292fc96f13dd49764b989ee9f873f0c4e9525b92d627ba92cc8fd13d5495e4ba89eea4ab25c44f7525392da27ba928c0f113cd493e07789e6a49b11944f7524b8b92279a924cfab0a4d49162e689e6a48f170c4f351ef8b96279a7eec5c713cd489e7e184b2a04340849138bc917962f045df8fe91fba489c5e48fe9177e2f045e585d917562ebc5cc91ef16fa16045bf4fdd93ca040c4f38ba9175e2e648f78fd996fa16345bf5227a44e3f645d58ba91fba3f645d49247244e49148f78b9b1702404c8e68fc7201e3f3c8f5900d1626284458a52479fb22ea491389e5172a2e6492291ee9fbb2e4c5cc8fdd23dd49165be80b116fd490e38a8aa70e3145163979144a48322bc2bf9002a47f0a341478fa0a47b27bc4d086ab234148ee4f287290a7a41a291cc897158222728ffc9ed08020ffc4e391fea46f31043428c42a46b0e3c7d0523381ea279a918cfa90f42140c270522f8cfa3fe2916c87110f227ea915ce7b1f4947ae8f58b269fb33f645d950c9a192383a914d0c91c19489e7ec8bb49f8f3f1c5a951cda39a2d8a912c03b1cfa0ac27cbc1f503e63e941238f97056d488e09e8eb903c9488669a82db1a6d487e64886f5192548766bb88631af1486e64886fb192548662e080f0a42f22d489f88990f4a3e8a766c2af1d9a0ac290ac7ab1131484e34981b11f4e48467db8fa4a41f330c3a38cc0a41b32746488a4b1925482e69a87eb1a6d482643989faa40f27940658a29019148163a18712a4073ebc17691c0a403162c38951ff8f56225a8fec2b7141e0aca8fdc42b23ed47e61b3908d200547de2008a5b07f147d64f5824b09120ed28f9c85f10b627ea832d06513dd47c629e85411fcb27940698a0f019d406e4f5824b08fa0ed27f1c43302d210127f3c5590b85439687289ee9fa7186c3374fe1828245527efc141042e05ea7f5c6010c0a085c018817aa02f27ac1c5840b076940667d484e09fa320344048fa29f9b279c7f88a2301f13f5e1a3834313f13f2644d8ac5112d47b68f68fc91fae3f348118bf11fa2406480b8feb1fbe3f847e98bd1177e2f4c5be8fe71fc62dfc5be8bc1177e2d3c5a880b30b2a27927f1cb5716d63f8c5bf8b7d17822efc5af8b6101ae16dc4f34fe396f22d9c5bb8b8d17423f8c5db5017a02e2e1c80d8fe91739406680d8fe920322e845dc8feb17a53f268ee8c1aa3db30b461591ed1f9230728f6d02317da40ac8198fdba3ba3062811d0231fb63f645dc91ed20322e8a7edcbcf1fb22ecc5d48bab179a2f045188bbe9fb347b45cf8b9d1fce47be80a8b82a3db405480b8b88a02b40548f691ef1fb23f6c8f58fe4a3df3f1c5aa51eda39a2d928f5cb230a0e2c928f4cccd1f72333a8f3ccfd1f6e33fa8f2cd090f56342a8f1d1e313ce36741bb8d9aa3c7366c46a8d9ca3c3379c20f8de8a193432470591951c1143264f590c91c16467c70450c9a19227ba808ce2b1f8238b28efce331f8638d280cd017171a40648e68fe116d1405e80b91df1f8e40428efd1cd16cd3f1e5a78fc713ca01fc5a851dd981e30440b789eca3b7) (q (ReplayFast.packedGroup 6 0x279a9f3c6ef27cd50ce5e08bbf2863044408b8fa4a85f49ac7d1542d8de627eaa15cd5f285335bc6bf542780da4a42a12cce527e6339aa11cfab1f4150862149268a83f41bc7d3941d8ef21f7aa0dd3191b6a5054a0ccdbf282f372c6eb5415a3c640a48609229206643b481054138de23e9aa08cc7119094e0e9c189eca81f14ec41f540d93ce23444f385590a0a491a7b0d16d1ec2498aa05c4e520313d6e30786ef0dcd3d9e7b38f5b0dcd50269228a8b1fb9442e4f4905f20ba14ec885540793da10348a7540593ce17442a7924aa807120c926540193d21dbc4c89170a7ff155492453fd8c3615644d586dea7bf1cbc9ef519d891a46729fdc9e90a764e7a9fccf291e4a4ab29cdc9eb271e4e6a9dad3b506694fde393912ca7eb252c93653f3a00a09344f453f1915222dc87453ef929610cc3ea53ed874e0ebc95e53eb882a00f415753e99f464eec80c53e78c261b9a9f2c26710ae0cd29f1c19b23854f8639393df8c621c7a9eec94b24d9465623e9194a7b705f451a8182a7b327a4124834525314f5e9af817ca7ab252c21487d4a7a74bbc9dc53d193de127c8725349a0de1bf49a453cf823604644fc53cd8c7a1c4a9e5c9ef093e43629e4c98113de467c0dc919aa78f1c4c5528718a78b15342e885cea78725247e953c1882a04fc9e0816d02f54f0620a813f04824edc0bd53bf89d240629dec21b0e314eee31d86391f454ee631e9270a76f05ac7d053b5a202024c92353b38ec21dcc95c53b18faa1f647bb91b0a75f18dc31a8fa2a75b04c40a592a0a75704c49d4c16525414e9e1588a5105694e967da907aa74727a42998991273d4e8631a911ca73f27a43b7933ea1c3184c870539d9f4e41bc3bd87dea73727ac93192650ed618247d35399914e22cc874539791be23847d153958eca4ae29c9c54d0de24e463748aa10dc94e1646f9384a71f24b44978fa6a71b1d94972538b9faa27929c4c19f270f00ec9625195a32a494a9c2c76725c94e0e9388a3f24d148d61c69234a2d3279410b9168a4ff27ac09f841b049647d4535927ea70308fc953537f84c64a9a9bec9ef09061ab48cd537b93de120c0de919aa6f327a424180752575436686c89eea6ef27bc24f92bf26eb07040df8fa0a6e727bc23f81bb24994dc64f2821700e24a2a9b7c03526b54db639d87210e314dae0cd819f20f54da61118718a6cf0e7c1ce8fa0a6cb106c09f936382f228ec0bd536183064d7e0cd819f1f494d7603e92baa6b7092c20d82aea6b311f42375195a32a122c4f55357843644f29aac21726a704c40bd504591ba411420589eaa6a300cc0b99284a69f160c924534d80fa27a29a5c8e511ce3e8a9a4d0a30dee41ba9a3c77f25714d16458836313d14d0e45888ab115e279420a803d05613dbe7b78f7512354d066bf8d81221e35ac6aa8d5aa67f27a44559170a67b18c4393871aa67718ec2c88712a673083c0ee533793ca4a3450d9288a66b102c141926ea66735646b653319ab235a2997cd391a954cb668b8d26a3d3345c6955035a06a47a2995cc95194d4ca664a8caaa64f409c640532598da3202991cc6d190d407680e8c5ca3bb477461c5321984230e298fd1dd1865407e6108c32a01f3f1c8078c969f8f409c7e38c82a04f409c80f8c6ea04f40748138c5ea03b409480e8c48a04b47748128c349f973eac729903f1f95477681691dd184543267278e4d1f52012c843802ca3870bac3f887f705c2470a909c68b0352484a808c63b0e86161c38950d58c7223847d686170c064352890ceff1df644828f0c9c9110140562558252a047408c80a51cda0462ebc8e691e1178d40b6811902d20222ec288cd11921913f3e88c8fcea3c7478c7e7531d9b9e377298dcdd11bb54c666e78ddaa62f36dc6e253159b6e370a989cd8d1fdd4c466ba8d84a61f35cc6c2530d9aea360a985cd731b054c266a88d64a60f354c6b153059a62350a981cd331a854c066998d44a5ff47946904fed99623fb297eccb31fd94bee6478ca0a5f3323465052f7991e328a97acc6518f14bce6338c7aa3db47b462a52f1a3da314a80acbaf2059408e81190151709408e5c08b9aa077388c81d50219c4240ea815ce231c4d40ce7108e26a3d747ac61e4fdba3d630ea8f6d1eb23da30fa817d02f184947ae8f58fdb206640ac810902317dd47ae8178c28a01b40bc613503b9c4a40ea860ce172181432670390c89f9f381486452299c0648a288ccde52231478e6f19118a05337848144fef9b323fba8f3cd9723cd43f66ca90fd23c6367a87ed0fd1b51479667791e4a06333b4818520f99d6483a8f4cce923d13fb665f8feca07332f481c5037997640da81accb92069403e63f8fc798d6407e62d9027988a40766189025a3ba307a816cbc5239947768f091dd205a40945f38bc3203947768ee8c12a3c32eb4808cb81172d404e58a9012a3bf2c4c809503ba076477c8088e30a3bf477c71c503ba07647848088e2ea3c3477c71b5119a23237d48f08deca23344646fe5029a05237cc8f08deaa05344646fd4fef9fde478c6d14fefa1fa36b28f3d1e723c636828f3d0fd1b5547968f291e71fde33ea8f3d1e71a0d47968f28d12a06340c48148fef19f140a68f38d04a0634794688520fa41e40c47f78cf6a063479c681520fa3ca343a8f4d1e9241e3fbc67a520fa3ce) (ReplayFast.packedGroup 6 0x52aaab3c6a3130623744d089769f8b1a8c7e29242aacb15fc2c9944b2519555601b89e4aaa31054aa84fc59f5a557c4c187290e5a4a8446e89a113ca25dc8469011267641ec7eb89e70e8e3aac75480ff1f7155464e3844708ae1174aa889c71f8a55548f6816b2aad55567d6955500fa4c7c4f2555180fa2794aa8907aaac71cf499d5561a6763e8aaafc12b20f5557646e955b933e25daaabc21b2aad512e2bf858b28962792aacc73d2679555e0988e74aaab1ad44b4807d13ca15fc90b4fc5938e111c22b845d1f8a55541fb8301060e271c223845708ba555c01d82ad1cfa556439a91ed02f95566355931eaaaf554483d555580fa2792aa9c7270e5a05f27e2c301060e0adc7e28ed31f4a554403e89e4aaa315fc355954f82d604ac9508eab24861ca439a81e4aa9b1644846554baa8239bc7658fa4aa9302c42c689e6aa8f349469d8d3d2416345499655458b0a4ffaaa1c9a124b555064f380fb011248caa9fd28b1d1e4a22a9ecc41188606a4a9dc1b11f4954e61b9953781260cd28c8c5d1232154d60bd8eaf02f947be4f38fdd151247baa99c79f116a226aa98c1df1d62078aa97c245056d54b62828fdcaa5703fc08089f8aa530bb41319380aa4f3b5c7d253e18e864f8287bc9ef08fa43da9bdc9eb081647d285bc9ef134242daa92c9ef2a4a0e8c9bd917caa4b27bc24192c1257a06ec81f537ba07e4deaa91d023205a52bc5d4529f855a296c15a552193d2548494f54f193d201f4a7884892a43298495d551f93d20bbc807c4832575506e466858b112d532e9a291b5114142462c59090a3733ed47d3501d8e362a5c38e549993d25264954531f8afe270c92154698ae61c72809d013185e2794a348b95263e44dca62901ca5db4bb48dc94cb1a82353c69d941aa82b4bb4a0a5313a3724c4a87ed1b921f94036809900ca06b509481a520fa84a483a8efd01323be403c6555031a84a40c297fd42525fd3f6e8098fdaa05f404c81751dda3be404c8ee51eba02647aa993d01323be4c9a7e3d01323be3f1aa8ed1df20264c7aa8dd1df2026403c6535519a026477c80e5025a026477c812502da026477c8165023a026477c8115027a026477c8138c86a5eb4bc497a52f3a5e24bca8f1d2ed23c5446697691189f9f4bb47e75029a5da40a298bd4cb262d4c56a659314a3cf46e48f34fefa372363c7f75517a99636caa8ad4cb1b69544e2bb857b1f4554464f280fd006e4a32a87c14d254154362c2881f112d542e13183349ceb05ec73a8180a9ff27a47d194ff0ec645c2a84c9e71e1213e48c955079f4e4e3c3bd89209fe3279c1b992331fe2023c0258fa0aa0b1a9c354873d0c363dbc7d193bb1e2e3f4aa81d287141a4ac2a20c781288154069548ab3254953fe40888131f4553f64d09477930251daa7dd4f31d9e3e929b2c03d042e4d92a7ccd35238634daa4dc8af293553de28289490fa953d6648820f192553ce1a7835513f153c64f4807d09124a7aa77c9ef0d56268c92d50d793de127c86b54ed9342186c37354eb978217645df54e98d5644f439f8aa50e25539e9388a6d24d953969a2889ea9c70b5416b89f89fab401418a8fd522e1538603e807f22e1537e4558898a9bb27949448a19250d536e4f6841502d249baa6cc07703ea079aa6ac13f29a9535e4f2803d06c245a2a36c48928d9535601e841b0309534e860922921da5322a68c6e115521b7aa67c73f0d523fa2a66c79d0f423e8a8f6c72f00fa2792978d01325e247b4a318c2ea3db3f6c8f654cb93da36bc9778db0a0272f8c0a08be4a3bf477c0209012a99338a481d54c78b0a154c92454c5a46e3072a61c031081a530609f817aa97f25944af891aa97b27a429d94bb90fa46aaa5cd345258d4f6686793d91f4952de8808559067152d68da88c9067d52ce2c484ff203152c612e8345259552be5e08103177d520ea418922a95b012446689e6a9571d948b654a98b0a16247d154a7809652960189284a947492c78e9246a94327942e98f25230d527e2ea85d713f552764f49005293714f48b85499950a44a27becf811efa4aa2a4bc9e71f4e13ec8c9549593ce17442a6924aa92710ac20254918aa64372a47c787124d454e49f915313d5523613092a6a9170d8c45e89e8a91300d494254878f023e8aa42c085284d520e7bd891aa90311c4237547f881a49c2a3eceb71f4951ee33e860f1ff9506e6a68d611ade506aa3cc40d13d551de46e925ea8eb156437554738cfa3e9aa38cdd71bb2432c6e38dc8a8df1d7c95c546d80fa51428e6cc910dfe324a7f4c5530dbd408e8118fe9239951ae03c935ea8d3477c01f9012a8cf34646945465a56239cc94550cf93d201e41a490cea8c731040d18c42a8c335dc1ac8d78a8bf13f47d34f658c22248c7b286769e3f3f4c30d8f1ea8bb31043498c42a8b731a463854598c1e19dc7b186e8a8af1e2419f54558c1e1b9c7b18676a8a73cf47d35451827e077aa27c47f08dd51368978ecb20a1512e07e89e6a8933ce4374544799221c0c649515b9aee456c6bc4f399e7e3ce49524f439e963d0c952544582263e92a21c13f24f13d168948f4522e151063b192b8a87f021c961543d8fb22ae43ed543b98821a2c6215439a0a24a2278fcf1f0ced506e98893412626362c98a91e7283550de8808334a85b1bb4a1654358a0a)))) (q (q (ReplayFast.packedGroup 6 0x4432745ce871d16078ab23c9e500ee3f92b22c7a70f5258ea87ecd7b2a2f545c6c490fcac871cbcb195641ac761c4ab1fce931d32078a747ce8f1d2a078ab1ec9e520d229ec8c354738d0251cab1dc6a90d4e3e8ab1cce611cbe39648b5943eac6f398472f8bc1177e50cc08289e529d6279ab1ac21b2c671c5c5578714ac6334d41748d36ac5f4e5c3b092b8ac5b34dc1728d34ac5334d452f8d36ac5718c439e871aac47110c22c96232c563a440ef82172c5158ae8aa96298afe2792b12c80f2c49589e7e4962585de27a2b11c9c72c46203cb0f5623ac464764801562388b2110c4e382ef03be085c4f2924113d158764f684152c39588638b8aaf0e29587e17789e8a2831e948a0561d8c7a49bab0dc9ef249a29949605619919a14143ec541d918a5072b0bc7370e4a1c62b0ac9e7119a491ab09c18314260602b08c71315221c6ab07c1030bce2792b06c6e5153a1b8ab05c5790a5e1a6caf55503aa062792b04c2ef13d2203c9204ed39da63e92b03c1df1d220792b02cc7d243e580e6428c98ac03024c52581eeaa4727945ca9522a8335454a0c55ff806e57f60cf8184abf722845498896a937261ca4d55f9a93627a2afbc9eb1306498aa1fd051287d45ae0f9916aabeb279401e8217251d57ce241846eabe318444a48671154e19d2af7c67d0c1e19daaf6c81510323e8aaf5c8190aae4922af4cc911926486c38289faabcf0bcc11f82812919579601982aeabc7270c7d190b90b1e1c4a906cc9f241a31f464255e185de127c8b750e3a1c6279aa6fc80b29bd577e1cc937eabbb140c31995db89ce4062aecd1cd288e3e9aaebc6332461575640595d3915e2262ae8c1310309475e8eb8896ab9f0acc52782b0aab741c4aad4f9788163e5aae6ce771cf64a3aae5c1ab035e27e2ae4c08f2521571e05680af1f41561e1ec8fa51266561aae2c35d13f148967669224ab8739f47d25225a44a3e92ae0d345113956fe6bf8dd71b16372c8f395bdaa2a36faaddc0932b4d56e6393872d2b6f05acac252618e5624ec93055b5a202569a9a6c8ab269a5682ad9d13f11321e9485c55b1848a3e92ad7ca4f25353dd629c8fa6aad710cc99a5551938e111c22e95512ad604c44f2896712ca25647d688dd13d615fc80b93f3049627a4a4d88af1faa22648b881df1eea14c410d8fa31e321c52ad6c5910b1e3e8aad5c9e904925672ad2c07d27164cfa802d24f14524942ad0d34511564a6aac7c5912b1d55ae098956b2aa2259c4e39562aad705acaa889c720e2259c2c7873d2ad61c6410d9584aaa355447d68447089e116cad0954d0b1616442c789e71f464014acc554f934625daad4c789259556663d392b90efe1e0c96550058b223eb42c78fa30afe27949f9959d0ece27ac09b9004ab435684acc9551138e111c22d95a92b4227947d69599211a271c223845708ba55ac355954f248256944f455a993ca3eb4846900324824d1494c55a78676295419c55a582d610541228fa52aae490aad1c133026a4ad2acfc7a7283556764f4929914364a72ad0c9c71f5a566484695692aa2111c22b845d08b62574ad0959d130e26044f5813722aa567c4e3873d278d567e0b5840d042e4a8493c8e751d56567aad0c44708b6115caa8959d130227ac09b840d2545567e7688fa4a8af1e14a2b559d93d20d8403e929aab374d148015599938e1aacab14ec99d924b2aac7cefd1df2563aacad34511313f167e289eaab07249454f891eab2f024c19d5551aaa227a440589c72b2e271cac1956b2b29565e92089e4ab2b05ac01e841526a93ce64f48f3925c5564e394853d255d5646ac289e4a71701fc9c55585882a56127cbd3a700723e5aac7c727275e1c52aafc6a3130e25da7e2d2b51532498aab4c6ab134225daab3cfb106a63e92ab5c73d2ad5561601e817aa2e70a0c8b95583aaa227a44058fad088e16442c78fa320e2560a802d005202d560e9c292e513d6401409b9016ab1700e4a6e4e9ba68a45c2750d1010126423aab8c3732ae1561e7d88fa6aae354e419a9101211d55467d689c7088e115c22e9551082a55c41f895872a9a4a1c83d8ea11d36562aac3d57107e21054aa889c7094e12a4223845708ba561cab884152aa20fc44e384a70952111c22e958307e2129c2549585138e18c439786ab0e29561601d95732589560e4f280392b05561eac395852a9e41eaac3c9e51f5a41ec75095872ace55a47e2955f007a3b8c0bf558d93d6092c8c6558baabe4a82756c78525713a6e74d907b2ace3ab493c5589930625daab4c7272ad1561e4f5812f203556163518ea120f5555680088c523af1ea48eb5583aae656043519553248555c620a9551138e129c254844708ae1174ab883f72b0542664629098a50f15fc2c9944b250d3a8609692a11d560782ac1cfad2b061a8c75086a30e524c7a750cea12ae61a8caaa859328964a1a750d55f20f64a84756955924f23a84aa69566ab07560409889e503be086c355931eab0304c4abfc21703bd55f62bf88b5113155ee1b093eaaaf304dc95155778f464e52943c9e500720d8494355758d461c9c9215573835606bc7eb55558e7a1c6439495552aa53a863518ea10e5a490aab8c16b24dd3a867508e9b1cea0604754907aaadf087c0ef556d8e8e55ae35593c6aad325a484686370e2952ae4f58fa32696) (q (ReplayFast.packedGroup 6 0x298419b4e959d2a3e92ba3c9e529ba4a349a294e0ae8b00ecab992c4ae8741eca58833b01123e92ba0c2c9058a0aca81bc8af206d526ea4d89e8ae7f04cc95156b38a0e012c3ed5039a5763a4c94c50378a7a20fa8f5d1eb206d3fb68f592fb19163fb464e92ff195a4c1481c90ff2d264c2c69696531a7e4c646a796b3282940d68f59034ae7b47ac81c52fda3d64bf2b9dd1eb1fd950e64f2953528715ce64f4898722e14a564f48fa520f6091494a51b9a3723e92b9bc40b13d95cd6176973384ae4a9ab98c36113d15cbe94c929b048a51aab96c8cd27613f0623c8fc0ae57411c844572993ca00dc99b52eb8c2a4baab93c2f1101e27a2b92d1b5296a3a3476957238c724b72b90c9ed072e49ba8a1c7a52285553e40b954eae3f1034937541991923f22746c33f1d1a0cd2879c8cd21e5497e4f78987100a497a983cd191a5e47249808d4f260e357c9858d6f2ca635fc98c91e72832505283fc9ef101641fab8ec9ef1386205c92d571b919a162c455889aa99306f417c808f25bd4c466ad8d712622594c98c91e32182532487692292052375c6e595bd23ce35fc9a09719a43a359aa2dcc9d241a487ca2d57178912077a977d2ef13d95c5627f96d0acb713f4b2d5713935e127448e5703882e102c8d65259a4b22b34b815459a8b22a34a2a56658f525992b88c73d2c763e8c30a86e8ae1f14143a18f58ae1b34d43fb8d36ae1744d464c570993da10549dc540da81a1d2c4f3570788f63f0292cc82b10524962b82c7a90a061f52b81c82b105245b2b80c91b159a2472b7fc8ab0f3e4562b7ec6970e7a556454b93f6adf713f43fb87d6adf31d2c30d86eaab0f374c6ea89352b0d44ae4c0955ca84327b4a108a3d225556cead986b32b595bde391873113f55bd627e86810ce55bce9a288ab27d55bc64e18efb1df21644aaa4f759eea27a2b77cfb71f4d4f864e186a327c1591e7479646addb02f405f82aeadd727ac80b840b1d664a02b74c555248d417e4e190b92ab93dd67ba905eadcf1aacb62563980ee58e2a4cc9e910ba5262b72c0fb00ee4a3ab71c9c32ad15b864629110adbf07dc0f889f8adbb1cf4b6dc21b0e355b664f280fb2c8d57161b495c4adaf186493552d78bca4b5a8f5ccb7043632d298bd31723d65b5461b51eba3d6313ab6acc411886290c61756d39a92351c178880f13d1561e6e995871ba95b462bd93bead9f27ac305876f2d9b4964566916cad97176c2f08fa6aa1f06d41cd950ead9301f410b81df2d8f29140ee56c58e7a18f438956c391564d14ad08ecf25755b0612c92a6ad7f1e94a05540393de40fca015421872e5082b5ec71b11221c72b5dc16d294d5ae64f28361007a481a7e5d5c71f9549964f592b5156a499284bd09713dd5ade2c185871f455ad60d0819d13f14b0e29892489d173e948b5807b2c7f3a3cb1f8e8b25855ace6af8dd72d6335bc6e58d7f23ce56f2b57cc1d2642312c62694632d5b30bc80f52a593d222c495255d39fa2574ab55c2ef2c4a574c4f456a9934e3f0ab53c9ad0936246ab52c13903520602b4ec5052d394cc6a8b8d7b1afa48746b39330a187219486156a380824062b50c07d03bd5a7e178880b13d152663b69498ad3b1d2c7e9569b902e232444b56999922082c649569793d24a5450f9298a3cb121c7e052f793de11fcb0d52fba5f64bdc6488c931912292c63e4f419156202c45152ada55a3d04957520f938e1c5a7ecc9e717523f6481153e38c16050430493e302fd545641093f3105e55ec3d58898a76b127c9da5313a62654527f7cfef2a294c567f79314a06f40dc9074fdb9fb6313a98bd1eb18a15456a8a9316a84b54546e05031a06250948f28d22ad2b40c468f5693a0623472b48d10f13d2456c348868d241159867839660a91b3954a46562f8eee58baad9cab12b6550fe730943eaa8b20042999544aabf202caaf5671917659c2ab5d56b13d94d764f4848926b951a63a19468aa133c1ca8454d5842e5352a53c0af294d51063ce9440a8ef51dc4f754fda9fa27bab47cec11d7a0bfc19f53e589464f92b46c6a10a664d3a9d6c16527594e3646f938ca66b4cd44f6535185124d427e5ce4d1f95593e024964eabcf0e74af35529850e0e64a94568b90325512b44c7f123521fdc8dc55d789d6575aac3c3db2b0d5a1e1c682ed04864702a80d50113d15a1634d852b0a924922b41c6a10a8e14ac9a7538590124e128cfc9c7233e255c8cd500ba716402a803d3f3200d4c868069320ad030bb41a056578d36595a92bc99f24ad59fe4e1957cacfb261c92a567b93464952770cee113f159e63519252acef4a9c7d0567593de45f492650ada15a53f2aafc9c32abd59c629e9670ace745f495356718ede264441f566f8afe4f7e39e86ab27bd59b64f690592cd7102c93851e79b16479ab34c5050cdd5986b3089eaaccf10747e0548da6ce5232b32c5032761598e40289eeacc34e3c30492b4acbf180c935565da9063e9a86ec53121b9596e3408674acb30e4c1ca8fa0acaf14ccaf55655807a2792aa4d5490b022792919c9e7246628548975653a6264c52b28cd151a31593e0578167294958c6b16963113f159368129519226e518c617564b882a538cae7562388b2110cb118a331d1e58944e39003268a4764afa88af05de27a2b24c8af113944364f39233142e) (ReplayFast.packedGroup 6 0x3752c44c4fd0ce5597e30c965eb10f02249195885809202bc9a85883ad6e3e8cc40c501203151160869444b0ff184c49a891cb017602c7d0587d9f5e56b2c3dc093200961e610e83692e0d5afe27a96beaaf327ac23f9578b0ef3e8cc3ac5552d1961ce3a1920515561c5abf3d7e713d561c623a92c0a8931bc4a24532fa65a4cbac37c76d121161b680289e6b0d7414488258698e8a3f0ac33c137254151be3bb946eb0cb3dfc7d35857b076615ac31c61524d549f693e89eab0c31dec3f887d6b0bf5dc4bac58538d52614ac2ecfb3271d60f6550983cb0b727ac7d3938f1eba46b2c26cc2f30996166466889eb0af60f4a4b4f239e4641a2c2ad8390ce1614e2ab92c2b0a30a9c962584f84361c72c26d51d3081612e82e853922ed61262819018a68f1d9c9a354018a7a5002c23d4611f4a61166bb83531af1610e0dd982aa25720148955453a8aa474ca4194530dbd610689b94c52ef960fe4698fc2b07b3c24786982ea92f5254a4b55679aee35e4a30956722b560ee7838f0b305d52462989490af8b0514be24f758ece1e0495c56a3ad464b12af8c68b2be15266a4c8f74a97714e4a5d581b89f23e9a7bdcf7b303560e634586931f4d543e098950eb06f086c3978f56b06b3c347859191248a2a04a4a583399225ed46495831a322542427c8a8b248960be9c78925223e1dec3098fa6b05b324464c582b82624a82793cf1d1e4e19cac14c613223d5efe09f97beafd74b2402097b72fd641a27a1cf7f1e863e9ac13d1c3056552062499480afe700bcbf958259aee0d446bc582390aa42cac10c1410301607e2a990e0b03b3de4490581b8fb62a043ef58198f124a9ac0bc9331f4d60563f88fa6b0272004462889eb02300d494282c30565603e37886ef285a1fbc7d3580d8a065a8ac05d047238143b605c93eaa45348a48764ee1855e0acc76d8ee0b0131e1c3eb564d88e211dc4fc53078efe431abdfd19d13024a8abc3c21b0e295ecebd99786ada75b4cbdf9306a6235efc988577daf665df4b264fedada65efc7f652edada65efc9765013aefa5ecc8095415af7e5052997d6d3265d477ebbe97b323bd4c26b699308a1ff5b4c87f51ddaefa4772993d77d2f664c9a7e3d77d2f663f1aa8ed77d2a39546ebbe97b32a355466bbe97b32a314096bbe9024a0475df48115137af6644da813d7b32efa409a97ad7b325e94bc6bd992f118ca31ea860d7bf218143b6bdf90ecb00f5b4c6a65805af66318ac01d7b318c16006b698d4eafff084c0ce8180a9175ff4a4582b6affb22ec27992aea80322eca0057fb827e11fc1df57ed8a7a1ca491d8f23255d48ee394923b2fda4b22898d13124955fe628087d4afef27bc238849125795fd63c38924afe7010c942579593de4af4524924ca917522cbca57f18c2224bcbb257ef8d5a490aa09c6ef28255fb602097eba9160ababf4c13325415f9e09f847f2545534ebdf8fcf29a539ce73b8e73252d5f9689a8c7c9eaf04e4b098f2f9d6a07927a8c9e913d61dbc7a88fa31fa23cbc9cf4f519ea23d5c8b657e3aee24fdabf0c9ef21ca06ec82357dfa7e647f2beecc9b18d24c92736ce6d05a15f6e1a68fa4afb3260403e89e8afaf081c4fc5329a65247aabeac8cd2dfd5f4e01e97d2acf327bc4c19678afa704ccbe8c41b02f55c5e09b9716af9f46741d6876f24c55f364f388cd2a595f2e76b8eb91f493a5e74b8e7b1da55f262a997a0ae5b45d4b9657c78ede5daabe2c12b25415f0e20d82acacfb27bc405967caf8358a469257bf9c2226b470952f3af66318c97957bd99164832bddc7470e315ee69dd87430e3d465623e89ef233a46545689254af6f41a453e905aaf6b083c1058fa4af67315c3568c58af6327b420a9382af5f4bbc9dc57ad8d5a4bdabd5c03b056149f69408a3924f95ea673c8fa4aa2f35eca8b57a780760b64ae757a5807645cabd1d5bd1b955e863d387a91f455e7e4f7838b2f3d5e2e7868f09271e24cc4f5840b2f155e7e4f7849f21b557961b095e4af270d84bc9579d93d6092c80b53b782da4eda995d32b20695e6e01795ceaf2f27ac1259796af3310bc7eb579788fa4a02bcac041255d5e4e01c82b8abbb15f43d495dcaf2325243bd87a90a061f6a7e2c9eb125a3f12bc7c77b0fb55e3619e8a27067d5e2e23e824b07164a02bc4d07b05de0c92bc3d77d2a7a58dcb26578588fe0792a6cc13f29b15e0e1c5847f2885536610b94d8a9e30d84a785781827605fabbfd77d13ce2eaca579024aa473e8caf692b8a5cf04dc973502daefa40b4a91577d96fa55245bf570b98e63214b855107893e441abbdc8ab1fa24b1abbcd6931a595dde23e838b21ee292495e544393d61034a215775893e0bbc241908914e24362bb9c09106695dc634f86a11f455dbe1c592f6aedb40f410294e2a35727a48d58ac5255140b6816902329d62eaabb5c9e9115644a2bb4c41524d95d9e9c5807d25515d964908abd12455d8e0a0813f22d94ff63a593fca9e327a412594f0aec3461c834963d0082086c0bd574b81125d2a8dcc35310ee46e2bafc0371ce205e29dfc503277d5d764f280fd2e5154de2509536aeb739ecb9453bf8afa4efabacc72924855d5e3519242aeab34d48d48d36aea747ac64c8ca8aea334d4ba7d6891a6d5d36aa4934520055d2e1ac92d0aa2f545c6de5749866a))) (q (ReplayFast.packedGroup 6 0x5612cbfd3852b594206a528507210165f66b88d7eacef593cb3b597b988206b4621551b98d23f1c99597e52a3565e6455976b32ef2a1c9555975810e61b2cb9d5ad2cad65c678b963ab2df0894cb6c1a51f716396b6f82e331c95db6bb6820329c5614e2bb9852afaf324464991d12fad65ae60e932b2a36511cc79d8f318814c266209839188540c6088928eae5f27a41b0972eb06b60d44f34fcb9ca639547e555d39df2574ab17cefd1e0258ba97ed2fd20615ceeb9d9030a5ff4bf497f502bae764bfa860d0c1205540ce8609032b00360049845969b0023582c02d8011abd3f6e7ed9804a62f4c5cc02573d995e5cf2c01cc4d300562560dc9894afd75fac4f2505f902e417ab92c8c92e496526ca489eeb13362644f75109a21227ba7bac8df1ee94d1e4019346affb5ff44f25777aeee27babbad77513dd4efe3d293beaf9f454cbe75107a20e27ba92cd25913d55c5631d9714a7c3162c9f056619e165982a1fce5f287d637640698dcacbf2384b2f5401a80227a2bdbd7b713c95eeeaa497baaf075e0c4f552d791724b5aa64c0ad29915cd611e9734a7431a9c470861927415f2e74c97caae175c2cbee596787aa0f5c8285965a2ea41bacb1c6a90aae1cf4859596189f23f72cafc1bd00e2077aa05c4f52815657603892dab23b2f045df991d2865656e038956eb2b311fc926595793ca458c9c785392f6d65567d0995384aa4a9aca8c21b0e29653e4cb8858a523020c948503582ce05947d0551baa3640d2ca6c7330e4a43a2c9bc9ab0e7a64dac28c2a530a161a64d29868b2971cf434b8712a9172794162948b2e8147ae64c9328b1cb63948b5593da0ba4e3cc9e8fa6a25742e4895583193ce3c24c1851dfa3be47aaac9d59313c9652623e903f2f293a2e8c284831d15651e23e961ab28b54ac99b545188fe5142ca1d30b1ade594c6bf91e73283371c4f58db922be505ac9fd137264564f63be993b8eda4acac9cc9ab0ab21d2cc9bc61b29a150aec00942b23cd5d76bae907ab26b0604506817eb26732447f656afad5e600ac03cd3d300d64c62b9873f320564be39e9610b25b1b74967592ba43e3262c7ed8fd067d625e1329896b25341bcb0c50afa5960cfca5b91b5215d59c6a008a672ce1649e5e08107177d641e89b9907188564961b998d6b247648c4f555d39dfe574ac91d281146a49eac90c8a511822282c8fd5cb1f495a362a9968cb13b0424c4e58ad9a5e62b2c83cc1d320d64767db96caa7b74f6c0c1814122d9401680289e6b0f761ec4f34f838ef63e0c49254eb9726279460e89e7175253acbbe50058126089c802591b806a0acac8ccf0f1e123c34a835815b14a5b4a900c73f24015ecea128dcaacbf1a64b2f58f797263074c7b91371f6e5ecab86cd351a6e5c34c0a59178f0253dac8ac4fb23dd3c5678a92ae9e473c8c957554789224222b14d8072c52551abedd78d1d1a5f6ac89d7dd226a3262c88c45d088e077ac87d5490e2564360188fa0b21735dc6bc835106ae27e2be8c03d2fa13f667ec902d294e2e4a7bdc197185d3e0e7c18f7ab2133ed47d25907a26e5df49698c40b20b32b4b9e5387b1b24e1cc2359038d2e1ca438c5901ac761cfcb085785827e5e12c7fc73d2c765842a85c49b1f42411ca8558fd9d1a3b4e73e8ed2b1f7312cc0158f9a8ba5762c7bcb9313ca307489b977d2876472aa97c2d32a5d5236843948cb1af0be4c6b58f581120d6419b510989064422c79d21318855dce17c9772aff7106cbfd58dd8a666372a46d047291a3e82c78cd3b300d63be2a492e2b1db22acad69002b1d724ac49489e70e8614147ee917531d33fdc9c75595ab2a0abac73c2c5059247f2c6acc9931a9639616e96deb1c7407c89b58e1837606f47d058dfa36a4562ae9c5792ba5637634d94c6b1b71a6c7f958d99aee35e4c23835706a2572ac6bc08f0669635669498d3995247ac68c58d18d525242c67c613125e18243779292ada734b498090ff1a2a359c68c96d31a5235dc6bc92ed10fa34d4ba7cd2d260243fc68a8d671a325b4c69494612e9e4bb2c66d699239a5052c65c1c503a6466aa0acd6729f2559c69f930b3002594c6af93191ade5052c64c1e11466078ac63d13718e540263c49008b18b3b2c8b558c38e8659a2c60d137264962464949891271d62febee8c99226e53d4a9e51b99aee35e4a3091b8b06b1534c1a5895893e6252c5ecd1b1a5146e643e91b8b1771e243eb58b99a76601c6ad58b7a1ce25da7b2cf1f1ec962d69c78920b16760cc7db95d8b1633104621953d1f6660e2979cc1d205e4c5cc02902d2d5e600c63b97bd195a5cf4b498d2d25e64becb9d92ff260a43fc6b38fed25da5184c228d292a7a34648139752b15f359c644945b195a5cf4b498c8519324c0c6968ca91a7e47acc008d19261262b669492ecafbb31ccbee5415ab7e5052c55c03502f562a68f58c7319525f7663e9605190a5f72c53c98112ed629665491eab14744dc6398c84a52301bc94858a184be0cd2c4fc03b05b20acac4ec10b13f1626e12f92a6b133124423a919ab12f3a3481e570784325c1ac4ad659289d59764f5847f027e106cb2c92a29ecb3d94b2e589393d6106cbf35417a63256f4a0b9414b123279429c91771e9248b47b59068b11f1e2419a588d93de596497b547b8e7a51eac45cdd31262) (q (ReplayFast.packedGroup 6 0x27b48c4841524e205b482397b12772252c7d08fab28a6270c44c5453a1ca4f444d6873d1fa6186c78f8503272e58eca29583bb30a27b48c4841524e205b482395df330a27b420a927113ca46240b68fa1037a541692089c32091427e8bb8609213d581630d9482afeb267cbfa4f6f9ede5814977950513225b8a810d3692a6940ce8199020b2e7186ccc44f53b10a411ab02d98513da3dbcb028f53319630ba7a9c9ed082a54147b783ed1ea6279401e8a6d32fe1eacb7989912af61ea43d3977121aa5e8479c8c1d172a40b499085331efe4c24c7d901f209a4b3ccc28d151bbe3804b028d8731ce65cc6928d5522be0e2c6dc8dc725de252c90f968d0dba279c5d58ca5307652bcb8692f2b2e729b44a599729ea758144f68f6f07da54144c887ab0a7a1ca47a993eb2af6031cafc95850ece05043d497710d9e4354bd086d5259d3d4ea8287ab13da1054457857f2fda1ca429e8f6f14da4bbc4c8894b0d2e60f4a0986cf0c12180c7d396852f4160f6c1e9918b2e765cccc48f532cbd5816a8286971c0227b47b7915f13221eac6ef9985183a435439e861b2c0a27b47b7861b0e7a541434b83ed13221eac20a894b0a7a1ca42bf88af339200f49f5957b21da57e47bf94490ece031c38e817d2776063cc1c8fab0ce2672c8be560593ca2e54abd96f3205a51249909973194a5814bbf968d2f41581663e8c1d205e4c5c978921f25f2345481587ab2af635546c3841523fa00f41c58db914da371c1f6980318ee322464e99052d264134b0298a5336a3494ba7504d98e644dc7ef904d2611672e28394a4b39322bc2bf95050e5214f44f68f6f14da186c86a869725de26443d5841512965fb4bd099192d0a504c7d386090d9d671e30c97a0aee7127c20a9741059e0b34bb94f6faa0a3dbc4c8998eb38b1a8c394931eb387184448e59c18d2e66ee39e871c9edf3dbccc289ed0f561054938816d231206e49744f6fb30a27b43d597b10e7a541434b8415277249c40b69189129666c482390e521aa186c7e989ad1ede53443738f171f461afc798871cb3671df4b8059738f4e65ccbd05505aa0a4bbccd999bab37f3ed4a8359bd9386105492089e5007a3f7cb7990030b1e56b49dd9056aee75dccc5fc03522f966ce4c096e2b37727b4a8299853376632c4f6950507da1054cdd938928c66614cd998bf336a34941c58db925de3074817931718d231d46ef894b031e186c9628035007a45f45c9902d264263ec6388ca51b0e4a0ac65c49f03720fb41d18415032e063c0ca92c5006a45f4823809121ae07bc0e898cb2c2566de696930121fe5b4ca0a91cd26514a0e68a8c7d1912516cc829693183a40bc98b92f125f64bfc6428415258a00d4700915f1b8e63346aa84832a4a01d44d696a7223e1e243dd89311a6e62bcb4c983320f65e24c289282b19b34b498090ff2da66294c668c98b37766144f699b32a0a62fccda8d25071636e49778ddf129666ec0dc97751aaa44d460e902f185e30dc700915f1b8e186ccdb9919203e600c6528d871fd966eecc289ed33665414c5f99b507da0e2c9778c691bbe252c6c38d15183a40bc98b8c7518fa32246178c37336e407cc01945b18e23214c89973d2d264bc497d92ff1a4a34b49808d671c0236e48af8dc7337634b430d873d1c02457c6e384151a2a3294c528d19239234a4c0092ed1a6e1ef43dd867112425a9c497952529f200d40d492c4b3773554b698ca53149665e696930121fe5b4c9949325226e3104621943b035250527f6cd15183a40bc98b8c6918ea31c4645920d320a5a4c97892fb25fe359c7f68d351a6e5b4c1709996b373279cbe49614b36f408c8168bab172a5a74c6886392f4166d620a894b08661f24ba0803522fa3eac39e8fd30c725e82a11c49f2ee562fecd9894b0c3666227f6cc1d205e4c5c6348c7518e2322c90699052d2634b497892fb25fe4c1487f92ed1fda34a4a3098451a3254f4c5f50d385de434aa15cc7d1b72600c638945b190a4bfcc8993052e7a43fcb49930b1a5a594c69f942b32815416a8288dd13025b8aa82d98513da1eacbd8841524e205b48c493b93366252c82390e527a226b4a82873d1fa6186c78f8f172e02514c3c49397254e508acd9c9ed0f56661420a8a6d24e205b48c493b90f521e9c82399b12bbe270c85c8fa125ba279ca64924113c9553e4e189812a9d66c624d97e1209148c645d951322e214c47d184e9246166be7938fa6b35b1ba45468f5ab3575814c5256cb97825b2c5df59a98d0e1a244fd59a793ca22ec2749592b34b0f1c1e192beb34729bc926596ba6564734a7a996b17822efc8e581071f6e60cacd0d023205a2eac5ca999f8e5251a2cced023203d666e2a785ceb33334fcc025997b16262fec5291373305644ec8998bf193244dc7db98f8b32b120c03e81e2b32711d4a955871891e61c2c8fc35906a2647acc8d1010696569a998c34b06754cce9999330b2ff4354cbf52eb8b1e56b49dd92eab31f2374b71598593da0fa41ef99852fcd66361658334b3172314b7f4ec9811e44ba74bc9e702fa54d4b5a818b031a12447e690511d2e3b22cc4c9ab0f0e5c02cc3c7892e0149d60239274b30b27b41ef83f107de271c920938513ca5bcc01e90031fbe16442c795ad2c764e5c30c863924d5660e6348c712646644acc0c21703b6) (ReplayFast.packedGroup 6 0x6076c0e8fa6addb63dc992996aab2f127cacb5987935a661ac2cc57530b15c9615e9724b1fb0af416098fc9edf14c49cf50eda33a2604b0d583ba656346a979c9ed25e60fccc1d90ed007a3dbc20a998526aa5bb2c73d6f120bd5bb61f983eb20b25bb44e1941b2992279ab76c03d082a665a776d3bb1dda3e8a74bc21b33814d1e46296f122924d2c9a38fa29eeb070483352f393da60ec01e8f6f082a4fac8fe96f306ba0da48ac91b5118a23344f392f307420e8c1f695c71eea10c4c42917d208e023c74b96ed24653dd67b789ed25e629b47ba915f071636e46e383ed183a60ecb799159119a2eac811932113ce52bc462841531ce3494abd8d5521da26446c3803d1bbe3454cc2902f262e4bc4617997f21aa407caca9803138631dc70092fb282a3ea47d19771259e14cc79c8f7f209a4c24645920d226e4bfcbee8ca5320a5a4cb6998a50daa64ac60e9027172a3f7c39486ceafbb345460e902f262e4bc463b92fb25fe5f74b9e9693194a6052a0ac9e7299245f2979c9ed30763dbcb799159119a66149794eed8a061cf47e94ec993ce02b47644edfaa6a3e9284fc7671d5943b6c1d998513da1054c3c803d1ede43b484f83eb05120fcc9aa92c520b23b8c03881bd208e53244f3858b119a506ca7289c32bea0ab495f98991d763b7c77689f8a13f30748768b95205a4c84817931725e231a463a92fb3076085c01e8f6f13da377c20a8d15330a55ecb798d551b0e456484f983b13da1054c73509f9a4a231446689e717565dfca5794c92efa600ccc18c731916483497f973d2d2634b498090ff213e371c8af8f7525e60e841d1838b07da45f4ae38db9258a54d47d49885294a141caf894151c0242e4cde52f393ce532484f8415129649c48c4816d208e3e8495387892cbe2604cc7509f882a29b4938918902da411caef8fa0adb355242c596d913cd43b6c1d803d1ede27b420a88af21da0fcc8ac9355119a427c82c50ed915e15fc60e902f262e4bc46348c7525f660ec10b803d1ede27b46ef84151a2a252ccc293eb2af647f4aca90ed29ca35546c389c31c02522c8af92f307160fb496295351cfa5acc20a91fd007a0fb410b9535074643b4c08903d22fa06f48239484ad673494c0988cd1ace279c5d598472992408c8be9321310a4a146178507203e57c4c0194f9238631c4b598c8b0ef6632ca1552f3b30a27b47b7857f307600f420a95951386522c4a59271231205b497990473032597a84fd4c913cd522e20a8a6d24e246240b699b0a4771a5ca0986ceb11b17f4935583b93ca27b420a894b0afe22bcc1d92ef14da0facc46853d0e5248ecbf6948b13221a5cc1e9613282606e43679775213d522e4f6983b07d627942bf988d0e5214f420a948b1a4a22bcac98041055e5fb491d899114da457c1c58db91b8e0fb49778c1d172640b49908f6f1bbe34544a59985205e4c5c9788c7d0d2e487cc1e961325f2504c70086cf194a0504304902b02f646447d391cb0432075410981cb17563d24812977d22ee600c63982fd18ee361cc09919b315e3bb42489630b11b27b4c1d988d33925dcc6928a6d22be4bbc5c9902d1bbe252ccc2983d2c26632e6c38ca503725dd46aa8e01226a0e2c6dc8a6d1b8e307499098cb185e407cc018fecb39327b420a983b25de29b4b0999c9006a5d0469283eb055e0acc76d83ed258a3dbc7ba8fa92c7631f4c46838b1b722794457857f1bbe252ccc28d8722b2233446588c113ce2eac0c791b51c023074817931718d231d464492f125f6457c6e38b93205a4c844f28d15185e1cf430d901f300663dca2d932533064bfcb9e9693336e3554181835f2d7a3bb424896a70f9641e2b5ec2ef2b520cec4909101329a4b0cb5e5933b1de60e2b5ed3bb0e39584e4c096e2b39338044f68f6f13ca22bcc1d92ef14da3dd4c46917d0afe67246928fab183a40bc98b8c6918ea31f464492f125f6457c1c58db91b8e0fb45c9902d2642377c20a8d15129666146c391591132232c46089bb2c26518cc7d8ca518e2516c8159905190a063c9dd873d0c365a4cc6692c51aaa6034a92963b135a5af4ca6911eac274eec39e861b1fa63c7c7fe87cb12425a9ca929890b3933eac4a5843327761cf47e987d322b162364f288af0afe3dbcc094edd8f0a4eeac1dc9e5115e15fc7b789ed1bbe1054cc2983b07e622644e18edd2b260104a248041082a665c82c4edd93ca15fc4578899138638041419159119a2eac4628d671a4a361c1f98289183a2e4c81693211a2a40bc98b92f118d231d497d8edd33620f2cc214edd9b8e457c7ba8edd1ca606ecc21988d2c3636e4241847508f63554ce48131183a40bc98b8c75082a4bc4a31814308625ffc0c398fb270e58c4b098c71194a0744c9959c9985e407cc0198f718e2660c645920d2e7a4bfcb4996d3194a629276ec9e7050634946c382870512345482c90471f56023c0de9377249a4bdc63e847b1b724394776915f1b8e38048da894b2cbe4eec3c487bf28a60cf469b9463084a065c0cc98fb24a232946388edd20566722c1dd83b330a27b420a927102da46244f2894b208e4bcc95387890afe411cb2f89c32dcd51260dd9448b32f06f4b0d81db332d5126098961b332f07540bd59b7b36e5a64ccb59c9afae62bab2fd0e5135a186cb8052f39ede3dd42bf88af330a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e82a15d44729ea63cac07c7ed301d632e39e89e70b1614148d399b92e593a5e39e821b1d2e2a5c38d5485a90a53f4c69880f0936439453689eca90b202ca7e58d3a9fa202c4f7570b9a525c2cc6958119ee21f52c8dc28532355ace43b91aaa22b18ec9dd9071222966f62ab8858b22731a463e98032822644a7b3d05d0d2247ca7e1c8c713521d347e1525f93de1a7492f54c1842e5302a7ec9ed304227bc35594fd13d610344e197bea907248ca418f671f4d5efe4f786ab29fa27ac4d0923d24aa4bbcbdf5435a86a5852c0acd2931715b4e4f38bab2dd96366c2398d9006e05e281dd5d91f6260cac83c9e71752641a860d0c120755f76044912ea09b127c823846e9eff41c4b714f398e5215fcce05821a5e627ac1c5840d2fcd62b60e081bf2cd94726811902d17562e54cb5c8af30b15f3e35686a3257d48c63498670aa0b41bca82596593ce1d0c3cf89e70b162334b0c850532c966b639e86973359458e2a99246affb1e1c46894f6a6fb487c99459578a0a45d2b74c7430c724eecb5b96e8ada3140cb685353a76e49c2927c789108a0cfaa45c1a51f4960c67839830b23f0d4cc8f52f3a5e627b4a45924f26a60faccab4f4b919a1cfc9c98f4ab2af5bfc46689e72992593c8be51338b1644ca7a5d06f273a13ec83a5353b30a27b4979924f2916085c0b496ff119a279ca6497b107c24d4ac21c9391252498a927d2f313da522ccc288ab13ca1e7cc2c96ff236a27942bf938d02d2063c0ca8197033248347d586a925864404927984307ba3d2c8be584382d2610ccab4f4b9cca4b12cabd0592f61483639e861b0afe4eec9df93971f4658ec935984f028210540c0572d93ce1d0c466972ca30f0c2c2375791a0de5e447d352abad2a34b2a0ac03725893ee61128fb8a45b0d74b6f52db83824b6aa82c4fd0fb53f061108fc0b35b183c37799acb123411cae4580ba2fa602aacad0a3218d503e430940ea83f41bca0f84fd2879522e4f6948b0c36565410b92f312961cf4c4892ef07420e8c1f583ed07ba4e34b7f9919119a279cae394c922fa3ea401892852c763f7c0be8507285e19c42c79932b1234bccb7f88cd2b2a27b44a5948b13ce5324cc298f5042e1054c4883f326a53fae39e863b09fe3f4aa17d3bb285d61c69dd8fa3028249aaa53d4a72b4b53247d058918e7a49c49dc816d02d66242b54c9c1119e5aa2cc9c47b3325669e54686e8a91727b4979998511565654b7f88cd13ce532410b948b13da4bcccc295952dfe23344f399a7084e108453695a50b1e1644aa4849b0e7a29b44c090ed0d5a5f840b680310c364e349cb93bb1f46459c93594a507c23f7aad2d8f5119a279caa4876f2b4a163c2c8849b0c364e349cb93bb2c763e8c20a987124d65f840b68feab0e3085cb0d987108f654ac01e928ca917400c4e1948ab30f00c4903567182d660aaa45c4152915669e4f6998525e65654b7f88cd13ce532410b924113861054a45d48b07e64d4aabbd3972aee3e8ac0ed2ef07165984c0e5453a776514ac7ac981331d5656aca98f525e622ac8ac89e50afe669cb3894012afa270c8da894b2dc20bbccc392f313ca500417789ed330a29b424d90e4b30f435430d938d1f464b3c880833d330e0ceac7ac9e525e65654abe89c31376270445591590afe27b43b7894b330a63d4a8281b92eea4e3491692ef07d60fb41ee941525561cf430d9187241948b69c681b92eea4f44876922d05f24e7c29893bb277e3e8c7d69058ac5f58bc7d3522da45a1054938522d82da05ac97457eb8c363c7c33b99a91f4d461e4f28f49230e5fac27987250e1a4b1491686950ced5416c7a89e525e65654abe89bb1382270c45591590afe27b44a599850e7a186ca8292ef07d60fb41ee88c1271a50549068f0532ae3d247a58f3f2fd61c243745957a2ee0bbccab911f124226b43e5937d278663bc9dd595793ca6534cab520d93ca505430d873d241a1c349dd91472f6e5ff42779163258a541c49087cb2be1483630d920ca82b186c39e85390a624eec906d3c31e3e1f2cc5a56ed98fa31a46178c1d172640b480f96ed13c9541697988ab13ca5654a828c1d205e4c5c6178c37172640b480f980318ee31a46388c8b241a4bc497d8c7d190a644cb9e92fd13da252c97988ab13ca15fcaca91592afa63d4a0a8d670e7a457c6e389c31c02361c6ef9985241661645d598f7264a48c469293052f9e06f40dd8ca5314a65acb4a8d1b23926004c568db9081a59b482c816d27726242be7cc1d205e4c5c6178c37205a407cc018c7718d231c4645920d25e24becb9e92fd24164c148af8dc713863804b0d92f7090636e46aa90ff194a62b2a82d85913cd624682393c30f96597a918c73d14ba1f4cb8493c2a82b2794cb1873d1356186cb80877d0f0a21449dd90b30dc23c7c33b963b0e123d8c27492ad1f4d63d697988ab13ca15fc4f696e12b2a55f44e18a6d330a126c87282ef30b2279c4dd89c122b246d43b7894b0e7a63d4536849b282a5f82c7ad0ed2c364e7c8948f450a620f249c6861b31ea4eec91886771e3e3eb447086a73122484ca82926b309e5f3c0b69820aa1f05aca875353a0b20a849a958ad983a40bc98b8c2f186e40b480f980318ee31a46388c8b241a5cf4c52996b2d2a346cc5654158512522aacac79f25e5431624182ef2189) (ReplayFast.packedGroup 6 0x6034b1f557f827e55facfcc80f10166722cfbc13722a967d64559141258d55aecf1838b02d255aa948d2911f4167ce400998aadaf41c4b6b5291b1c2571c94859f191da49aac69c72f31a561460579284a67301dc99c4fc593d61db47e259e393d6678ccef9850b3df06e463e58f5901663d2cf6d0ff261567ae298963cb3d3200492059e78d5a1c5283cd16b20f1678e21999e314e2536acf2c40705ae47f2cf1c4332ed161e62539878aedb0b4c16c976ca8076384a0159e1ad763e828d6c9eb0c0e24bc8d659df8506271c2199768b2b71cbccad89e4aedb672cbb659dd90022324b16522789320de491359dba8e619ea84fc8df213d55be10d956eb3b36384cac56cf93225b3acebd8e130cd41fe4f786a3138641fab67c9eb127a5b3aceac9ef0d46674e4c38f72a5cf3f748ba98e8ac7f45acb1f8fa4a31f3e848c792e6acf727bc355967ab3a3043c08a8fa4aadf5b1cab759cf9d660772ce6c1fb29c55d3e46697a11f91595e2c79656ae3f05a4b8f5877af423ffacbbc8c90b1648e2885d10b20ba65da825d04b30ed5c6e0b9971ab36b1c9cab759cb841a08247d25079828e07ba9d6c1bb275965d64f382bb32ea40f2b5ec7370e354a5e0809296b36f377c814501593165daa803d007202a09aa76dc55920ba1df44d58858ae835e849d78fa309ce620a7f6c6ad0e3958fe03b963eaee7125c4fc59c98372127c8445827adee1962c74c929125663a2bb4c1692ed14bb60dd81bd247d528638c8f332c2962be39397710e2958b64559141113d3f8e20a8fe2b0f31044c3c5997a64248dcc7d5449837211fc973972b893e5caac38c8ab2282637a941c9eb027a455475c9278acef05c40dd814b30cd553e355934b2a9d60360f9980ca5bf2794ae38fa125be39fca9890511fc948364f3837330f55c6e0b88fa0b01b04f48aa55e9871649a2a20c8eb28813dce92a8ad124a559c639498d38afe1c52bdfd7bf31a622544069671138e3dccb2293bb0e7a1c4a7ddd7d71f7657a2c28c9ef11ba48f2bdacc992e795bbe37f96ef2f6963360ed81cf2111634eb3889c72f7e634c4f68a3f07be202440698cd30a227942bf818f27766034c7f5851ace2634c1f783df147e4fac8fe818f30a16336b3898cd13da5efcb8d89e531a6203440483df14e24834bf3554788ea551ab8dd8d32ce263344e389ed2f7e2b14b8d89e707de0f7c538880f2992085c8c189e72c9e28fcaef803d02624b147d096770316063412b905126be3f34044954924a246d444d4eeba776652abf6c92515422482c66d7bf101627ba8b6d3bb2da15efeb38998513da27bc1ef89c32f7d59c6b3889ec9e9b3d348b6580db01a4b12b85cf070c1248ea9dfd6071f4960566b58d1b302959c620a9670a6e7279c39f9496a8ef5ad49625671b1a628fcb3893891a2a51dcc10880b1c022b1440688091002361c215937313d6457c6dc84331a4a371c4a5946318fa3074817931725e2377c9df89e5172615fc816932131f631dc64492fb28b64bfcb8592ef319a4dcc4f5894b31a610ac63e9477304236e48af8d872ce24efcb8592ef307a0fac4f2857f158a202c4078431147e2644394853d2b265fb491d804102820abcbff817b1dd63b840e59898b19b31a46388c85194a6414b49818f0c364eecc6692c51aaa010401a8825090645f495781bd250601d410d980d03be58ecc38570b9a2a3074817931725e2518c5c9902d264263ec63b92fb1912516c97f89e50afe377c51f93891002202c7008ac5101e10cc692842b1b8e10c44a590e524e212443d5970b2b260104a24999720b15c2e6348c71190a5c2c69a962d052a0a4c96297072d695c2eb8588cd194a6414c579693306663347db8d552bb2209427d94a10fb15c2e60e902f262e4bc4a31902d264263ec63b92fb1912516c97f93051ace2eac6529905315e5a4c8e698331a5a3edc69f91cb30025df4b8592eca77f634c51f803d031e4b12b38d8d328ee6084406880926e627acb388a3f007a063c962567193ca483651f818f24194dcea3b838b08fe608440798d3147e202c9269373037a59b27a5c79f0d2e3d2aa3bc9ed13de202c4f789a10d5651dc4f5840d13865efaac8c9ef138659f2bbfc9e5172a5dfa80ecb95177e5df2b52cd3f30013cde995921f2a354c9ea8d93271e6d429e9058d14aec3408c8168bab21562e5279bd21f26553c565628f151fa165c67b99970a9fb407cc8958d3929a634ca7e86a71e6e20247764f5d8ede1ee2a29c38b280d634e4f698d30c36253439e94fd101a20249dd86771e3e3f4c40589ef158a203c776850328a610549dd894d0c364bbc1f6838b2dae27ac0a08f5d307a541caef89e50afe14e4bb090a72d49514ec499453272e271c1f8901d2dae584410d81412b21514e4f7945331255a9679d9710abbf085cac2590f871659b2a42c61b1e3e520e36f94830dcd42d64d0861b216a53b478f94839e7a520ac69d4fd31a65214c8789ed0d4e420435689c7101e1cf44a8842914da0fc41ef83ef10022024b2298cb2b5a3f447e496351f52140c24d95df236a19bc3398f590c3a5a94b388fa12992635c4f28789277e6034c1387dab21f643c21489eca10318ec7e8590fb1a652144e3873d12a253f4404880d2776643cc6589ed138e203c1f883ef2c224cecaef89e51fa253247d686152102)) (q (ReplayFast.packedGroup 6 0x3db49f986a33462116c4e3898312ee439cc2190cf07625544c86817ab0e327ac867955129863e82810d55133c14f664f483491d0e4a6ac5bd10121795cbed1f840d13d62374b975399889e116c7b689e7138e29c49a3858b27c21a8c96e92430e864f349b4972320224234c7e88cf26da27a49f993452e4a4e649a289e7138e29c4227845b268e162c9f086a325ba490c3a193cd26d25c8c808908d31fa230c395936d1eda4fccc9198b7268a108c1ef845b13ce271c9a3858b27c21a8c3a193cd13d268c422384a70952433caa893d9204204ec01899351f4206940399870a0431a8c2c5874327c240829ecd34527c2162c3518743279a4f6401b94c0b16f27ac4c19843316d4e66d1f840d13d623744f593992bed61c67eb95a0b247116c4f389c7268e162c9f086a30e864f348089a3120e223747d589eb219e5544a618fa0ae4b105401e961d2f4e0ac4a9a9724b1fb225c91c889d0f564d1420a803d2c3a0ac4aa9953531f95cbe87495f6a6d74dacb9759e1a47e6782a5acecf1d8e52d29a3d9c513c94e36219828329b5526e4f4880b293568fe31e926ea84f020ca13544193d61034b9fd73f13d552fe4c1934b12ed3a56044808f1d293db64e38f6d0f5652fc4f499c513ca1a8c22d8447089e00f4a208fad2aa268fc9c693450e7a4d1a9c6c9e91016271ccbf9002a88367144f287ab13d2202ca0d89e729924162a26d44d13cd5f764f380fb2fb94d1e9a389e51016506c4f380fb26763a4c7e49369236a3a1c9474e9393ca03ec40595490b1e56b4a81934b0ece3a4cacc5a3f93d604cc80b54bf9eda1eacce289e508b6111c22e89c706c252fc03c8349064952feaa8905900e64aec405941b1f96279a7b6d9c513ca3db4a5f957a9edb29c4c4989c713d2202cce289e52de665fc80154bf938e1e7ca5f941b13ce67144f29a3108b6111c227845d14e23db47818f01347e51040b6879f2836279c4f280af2fe656749c69922b47f68fc7e599451f425674aa89871343d3db64e3879f297e506c4f399c513ca1a8cd18845b088e113c22e8fcb276e3db4ace96f33316537cc7698df2a923eb431c833b1f4200c4a528e9701ba4cdad1fc45b088e67cc1b092bb207268faca2c45d1f960d2474a592393d6648c20692a31d6641ea7b6da3108ba67144f28fcb276e1a8c25384a9138e0d241a395512b8e3e8401897f320f63db42c792433476086c20499449edb279435193bb1ed952fece289e50d4668c422d844708ba129c25489c71016207440f89e92b3a54349dd8349068e279caa88fcb2b8e4edc7d080312fe641ec7b6c73d267a1c6c10d93372a6a1024a954fcb811e3f2ad1fc0731d2b55447d05a31850e271c538844708b668c474a9a3f0d463ebc953878904c63db440f8949297e185c39e9560aa1b2334a8691aa9edb3db481c918d1eda4aec03e89e8a31b27942bf9003116a10548c68983331d3db69a290030b223db2762c9832ab93db63518faf2b5a163c4768f6cb47f68c411f89e8a2a750fc0fe820113f1557640b955cabef57dc8a9926ea0ef1d0483b4e95b46227a411f8447346227a474a807d13ca01ec7d7845b08ba29c44e39a3f1d8a69049a288b5082a0abc8c580410afe68f435a86b321725e8428193e8b48327942bf8faf2006207c4b4992eb47f116c5388287254d68f6921821b0e5e5b147ab4e95b46227a422d844714e2271c74a823f13d13a5695d93451cae395482c8361254e27943c4857f200625944af95291d2946ae9dd92dcaa2315fcaa489e5042e54c4a888fa49d2b252430d891ab46368c412098f513d557364f282172a626324afa95cd1d293fce39c874523e568e635192433476554c9129a3927763fcc299910123560d644258338b4771a8c9219575043654d2d1cc73d0e2568de10981e4b46b10aca6d4f6da1aa68cc0a08f6cb467185ca175a31888e63d4d165a2f842e45acb1f813922a968b64f5813f1ed968ae12297889e831e7c7a05a29aa6a086c92159dfb3be27bacfcc80b33f227bad13c9c713865e52789c21b0e525ae2a9cc49f2a71678ecf187f91e2547061d091c0b44b27941b0953e9d0f3a4c743833aab5f27a4ad7929cb44727a474c95af1d2168866388c8b28b5687e72f8e59011241ec19d5973929265cad0ec9e50a7a22bc8344e919d323a4494e5a1b84960c92b0ac9e70e9615d42829614b25700f40be5027a05a403461b98fb18e6409cc959982a2db3074bbe916d172968661319536b25f4eecc975a179bae534e81494d2a4a727bc4e1880b24a568563509248b42727b40b48425342310249364f3b9e764e429becfc726f9621e4f380fb310d683e038957eb41b279c5d594af2a39463e91a918eb4171be49a452e39e764b8aa69cfcf29a648a44e39032b413152c92453a393d220349d153958f024e52aa1c9ef0d56550ad03c21b027e05ead02c9ef133e5c72d01d69f068a5672d00d07b2b3967fe19d91b50fa9530e10b94c2af0341ec9b59780b21f643c4f659fd92aa256488f532993ca01f410b96b8afcb400c45091df8f4e56b2a8dcb9513ca279c5d594af2a353cbe09c8f2f0309660e816900d186e63ec80f9137330631a47e391df2fca4ca2b8fc6ad278d55ae141956aad9f5b3c4f559e3a85a1fec78959df893a4222ab5d56b33be678c977923cb3c7678c219971eb3f7) (q (ReplayFast.packedGroup 6 0x680a9ccd4c933c13a564b4881f103a271c8d55415a82a3e92b50c2172d4168ee20a9a3b0afe2794aa48e95268a4e644f4909b34621174d1d857f13ca162c4f396e9273227a47e593b727b2116c22794b11d2a221c7b693f30d46111c25384a914e2271c07f90512b323f5c39e81a7267a64d409d98fca13701f4a815399b4763a544458885110e4d142c589e70afe27942c795490b224f649cc8f6d27e61a8cd18845b088e117453889c7130e426c01e95c9347615fc4f28e95115600f44458885110e4d142c589e70b1e55242c893d927323db49f986a308b6111c2278a71138e5ce40b682891d9a4d0cc2892eb01f64d1c82880e101ba52fcacc93e510fa414a975c9e5007a5372b9cce95268a68ec2c589e70afe27942c893d92dd268c422d8447089e1174538973925d64b3403693b71f4204c47d692a11d265d2a975da3b3462162c4f3857f13ca5544a648fa0ab934aa49c5853b2b92540cb9c93b701f64d1c14494bf26866144b4480e101ba4f948635053ad12431aba5c3c124f15ce62c589e70afe2794aa49a3108b61174ae495031f4203ecaa84e95b476162c4f3858f2a924f64b748f6d27e668c422d845d1d2a202c4c3909b2e7244a49c595c92e9668c422d9a3b2a9211742c589e71d2a202c7b693f321365ce49c595c9276e261c89493d9088e29c482992eb32fe4532975c3591d9e3e9414497f2a0a768ec2bf89e500625ba422d95490b16279c74a880b1eda4fcc84d973927b2111c2278a7125963b1cacc821720a55d2e7d08fad2aa25e84c6f974aab33162c4f3858f0b2245349a5959925d5426e4059a3b0b16279c2bf89e50b1e55242c893d92dd23db49f986a33462116c227845d14e2271c7e594b1062a0c3c184950301f64144aa8909b1f424d2c018873d2b324a2c9dd96da9d2b68ec2c589e70afe27942c793d92dd268c422d845d13d23f2c74a9a3108ba68ec2bf89e50b16279cb7489e91f964edc9ec845b089e52c4aa486a3138e00c439e933d042e68a274ace951f4265147d692d12a9a5e84c6f5a2993ca54d4d145a3b8d46271cd1d9345138e5c948eb89e7338a1a8c4e392430436279401e92072aea0764ac25a3ba006207440f93bb0e7a1c4a8ebc8cd0d46271cce292432e461d0c80889e504364234bf291d7279a506c91c93450f5600f4d1d9553244a526c810807920625f32a4dc6a320225c8c846968d13d14f66b7493991eda4fcc3519a3108b6113c25384a9138e4f644f4949b1016261c4f292b920064d144558415007a25249219a390d46271c95c92431eda4fcc9ec949b13ca27a4405803d082a68c422e8a7102d2554c0c7818923fe279c91998b72b8e5fa44f55a39b4721a8c921821b27e6526c4f2803d082a27a44c3880b240e4e2c95497250d46490c9f9949b13ca00f44f4880b3476554cc8f92cb1d8e4024be99006b473279c3a188cd0a0a506cacf93cd0f5668ecaa982b1347257c48e198baae4b18f4ca551ff919a47fa919c45d34623db49ec89e91016271c95c9003082a4fcca4d89e5007a05a4c4298b713d63a549a286a314e253247d095512fd204cca9f80fb2b7244f49b492330e8e46d47e6819123fd62dec7a89e8a5734f644f48987101616442c78f7ea7b33db412598fd938e29c47b6939931fa279c9f989eb21aa4084a5cc5910b1e4b92810d9c513ca00f47b68245082a68c422e8fcb276e1a8c4e392433476086c78980792e5163f6ce289e512924fcc351858b27c25c8c3a192dd202223342829243279a4da48fc908d25ca48e444b96830f561054125803d2b0a587415889eb2aa60504c30898311ba063cc1c92b512ee24343385a29a0a24cda972d0711f46423497254399d8e4b2a74dc80b248147c603c9502add3231440b86a3138e5ba440b89c7338a279401e84150d465bc47b693f334623b144f58247049627a44c3955b1f56163c9db97d2add3279c96e959f0a0a5ba29a3c9eb229a091c8285399a7323db435189c7268e27a41258ec513d55ca68289a312aa23e94ae39728afa71a8c921821b2aea261cce297d33476571c82891f11d3650e29a3d399102e4d1c3519a31138e261c4cf8ec512ee27ac47688eb2b5a490caba821b3452279cc7e8fab276e5f4ccf058fd8d46205c4c3899f12ee23ac47695ad2776652ad14d54523554e664e38a710952129c227845b1eda4d1c9cc9a2931fa261c40593f32ae23a84ad390210b22163c7bf5021930e202c3518283248655d4ca5803d082a086c31e961d2aa654d481058fd90161a8c4f3858b27c21d0c96e90110506490c9e6936931fa46d44c3880b27e6105401e961d2aa654d4a5c8987101644049678f7ea973569c19a9021857a4d0c894991f86ae647ad14d39908b6113c7b683092b4e4404967830f10164d1c3519a31138e3a8484789e70122162c9f09723276e67d420a803d2b4e022cd149172a7334d1cd18845b089e11744f4939906e63f2cd0f9020a73327a49a38f6d27e61a8c22d8447089e29c44e389e70b164f84b91874325ba404492193cd26d24234c7e91b527321eaca5c93d92aa248fc7d593bb20e24ae43c49749284662da9cccf6d13d2293c4f389c70d465c8c808908d27324b1c227845b1eda29c49a3858b27c24b749218743279a4da4c7e88c3119e1cac9b689e927e668c4b9291411f565cbc1ef992330e2) (ReplayFast.packedGroup 6 0x1c4a747c07b228b0d2494d52d984c64b62a77d5490afe535a923d2470206173ab3dc9ef1386205cb3d8acf29dd494e4c09252ab9b27b40b883a323ed552e4f6840b07164e0ab39d6731f41553e03992da9d37270c74d4f818e7e2514b544f799ef23e043eb5057938e49a2946c7ab30b13b4e03d98c8b47b4674241925c9e5f395c7289047093e0cd29efd1b511353f56c7d92372d5d64a63cf9928ae8b219c43689fa9d5b1d947565a238d62531ab23c7890f0e0ce296fc9ef0d3a268483959f18c6a67c2aeac8dd13d539be4a49700ad8308ecb60508393d63e9412390829d03193433d4e95a04e629273fd1b5118a0ceacadd4f52a7955460a0928393d6090480b509d918a4272d18d3811f413d5ebd0941aab131a8cac45a3ba68a400ab75c9eb04965baabcdd0592f363e82a32d46520f564464f283610066481a8a4ca71229227ac20697e73222092c4f45911b22268ec8a489eb088e11744e38f57322268ec8a4978314e227ac20697e71da24fccd18844708ba4e2c18a9283101622bc8b8895d263d4a0e4f2928300ee3e9403893b714e245244f5840d2fce0c549c5880b32224fccd188e592aa2656c538914913d61034bf383152716202cc8893f3138e0a2473f802f027e103410b94c1030a39f473886311d2939fe4f2857f115e45c44ae9242b2b73e8403889e5115e45c44ae931e9eaf55fc4f2857f0d56490ac88da3b22925e0c53889eb081a5f9c76893f3027e68c4223845d138e086cc889607244655447d28f5713d2656cd189a3b229227ac206813f04366444bc18a712fce3b4422e84472c0e488c7d28f5713d2202c9c593f3138e4edc1fb83f100e239fc74089e50afe22bc8b8889d12ba46d49e691791cdd656e73a872f32b619144f28fa1006e061473e8e7105123a5640598512686279ca70895d25b939be3a38e6e9eaf086c8f68075276e39d28a4da3b08b6111c22e84a70952271c20a91490afe3d5c74a87ab2baa27a496f98c92b5e591cd1183450e5e60dcba28fa4ac8f45244e3857f0d56490a96fc07500f6554482c4e959d2a45242bf89c70d56490a74ac45d088e68ec74a92df1eae452420a845b094e12a4538872f306e591c20a880b25e649bab23c9e92b5e5d1483d4e95a292271c74a8e9b13d13a5696f91491d2a1054d1889c700ea01ecaa88fa1006a0abc9a29646a5bf3d5c8a48e95347668c4223845d138e4b7c7ea89e900ea293c03d95511f42105401a807b0afe1aac9ef873d258a4ef47979224a5bf3d5c8a4857f082a68ec22d844708ba271cc6492df05463a6cad79a230d5668f42bf8ed327be4b1296fd2df0d5600ec22e8447347663248a4857f08b6271c74d89e934460914d1e8fa4ac8f1aac2bf9003103a207cc974fd5901626044578fd4b1cb07ccc7252df9d2a1054ae798f513d13d5e8a4857f138e5b9ac72c1f531ca0b7c1738fa4a2934524d1889e51eae68ec223845d2aa201dcac04f579eae2794a6490589eaf3d5ca6493b69eaf27948a49a312b8e3d5c4f2803d082a1174d1d8447042e3cbc8a48a711f526144937914934763a5499489e91016271c4f2803d082a4b7c10b845d088e591c7d28ecd268a400c2c7898108b6113c94694e127e61d9ccc290b9277656b43009056a51b202c801858f0b16279410b928d01be038406e954f2a953d5ea648fa0a5bf68ec4f28217229268c422d844708ba396472e955125be571c0b682892fe5452674a84153476111c22e89e722920fbc7ab8e5d007657347ab8e591d2a00ec72d89e722920fbc1f8858b082a271c8a29345244a53a496251458076162c20a98f513d2573c73e91bf20064b148a2908cab9b2794c7a89e92b9e0d8403e95cc9eaf271c25484a708ba111cd1d8e95082a279c8a483f107de3d5c74789e70b1642ac80187a7103e25a48d54e8f8b16279401e8e8f1d9a0d844f4880b20053a3e4f2803d042e3cbc7d28e8f00ee6324afa94e9339608141ae92c51dc627e27abc9e722920fbc1f88e95082a68ec223845d268a3d5c76682b12b62279c8a484151eae0fc42c59a3b08b6111c22e89c71d3647649ab8f2eab632794ae6821700ee3cbc7d24f5793ce45241f8858b08b6111c4e3803d13ca3a6c8ec94e90b1668ec223845d138e4d5c7ab5149938e452420a8a71138e1eac3559178a2931aac466941b229220748d557a5882a396472d97a4a3b34d144f4907b2b5e4a648ec95b0a2f368fc96e4e958f3e68ec223845d138e3a54abe89e5042e45e4d1d89c71d2a55f44f2845b088e113c22e807d269a162c4f395a13476271cabe89e500fa085caa4858b13ce117422395312eb95686ad098df2a2201f4ad09094aa234b2cd0f951131ea3b1cace534d88ba111cd1d89c71d2a55f44f2821700fa54c4cca845b11324d34b618e992e52506c4f3517993d245e44c088ab29be1dbc9c5976b258e45647a285910b1e6324c88957f1f0e279c9a5900b02824ad42a28f851f224784aa7887f1d320d4ca884e95938e207440f89691d2a46ac4f34e959d2a4fccd01881f138e25a440e992eb407202c4f49a3b08b6111c22e89e5042e01f4cca9a032a623a44b944e95902e202c4f4895b12ca68ecd18845b088e113c22e8e9513ce5d8c4e38969103e2074c97576393ca085c03e96a129925604a989763276e3e84ae38417127a00c4d14975d2872)))) (q (q (ReplayFast.packedGroup 6 0x3f9aba4d74913d16a2e6208c430d1e1a544fd54919df23f44a4859db8c62676ad44c61112821a2433d548b868a55cca455a878e6e1c7ad42d17d21896a0e4f482ef090656bad40c23f27d569fe45789e920b24e02d3ed3f32f7d69ee45688a5219969e61b089e9268a202c44e5a77a71e249ac68c80d31a169d64f6843305065da2b24c80b2c915256a4a9961a71e5fb2973d2e713cd57ce24d95f2a1f743ec4f758e993ce4e3cc749960b4e7097c9c0525d935a127c92e59b993ce1cfccdc5a71a1f24afc4f4880f2dfd69be4069490a92f24b44979496a93713eca4d569b93865a6ad36c03b033e05f2758ceb11d6a0602bdbc7292f6d69ae8c284152f4a54bc7d252c793ce156439f92c69e433c843ef5a699f4e504c2a886eaa58f492c4648f47258d699e0f69994b4cb045c94754758e7e51d2d31c9ef093a43e2d30c4872ccd697e9749a5d82924eaac46c60d311951667d1914128b1696e07480d917562efcbbe5a5993d201f42419526a4cf27bc3599a04a4c7498c54d9266b4af226c5648898b0631d0cc185409a812279ad2acea903095f4609f97d0b4a727a483d95aeae5b1414b9657b78a6e5edab8bc94b24e5651eca389eea3db1c9c8f69716a0d711f48355a51822201e49475a4f86c200f49ad5257a0e2495a854c79f215157f601d95fcb49b581ca3e566bacd627b2d25c94b345169261419708b35f5c3ccd75a47a202024cd22c9e70e86162ca1a5a43af4223143ea54cd9f465334b6857a7882a0a0cbd3514593d201e48a2518b88423f5a7eed1751fba3ca47d3536ba6d605f2d20c49709225dcc8bd8fc0a31b1eaca0d5561ae124b72cc5c41503364b12d0bcdcb2636685aafbcba9310a2e4ac86d3452fc944e6464968b0aaa44e2867c0352e7248940be58ab882a48d409f98aab0e3271c2c593c6a3cb0d948f259239ee2567a8f8ce6123e15cbeaa48896b1771e9c84e5007826e395cc70847f2c0d53c6a7889e8afa70bbc83d8340a01359647d0904731370904c4d506b893641aab20c73d2c81647e7e898eca1f7126c87d57e99f46050409f942f11c227aac5bd8e107424392919c16d051252228ffc6e71e7a1b7a7c8c6e91f221b82af4c9ed081657a2b3cc9ef11ba59e2d1cc4f90d024152ce1c9353385680e3ff869134054266283804b21315ea675b97a8a57315444308858a23727b491f911aa74f26ac3c3891ca45706e48aa524b93ce1564464873f0b16492aa9fd53f24564e9acb3d9672a5540c630a873d2826669a810c1692bbd53464d6861b29a15166af68eaca16742cc2a889ab0c36516478f8fa7271e1df449354b189360bbca584f4da0de431a7aacf551e99524e20a90592925526e3f49074b283377c8299940a8cb519494d51d78f561e7cb92c415007a3b32aaac9c30b223bec77c9554a4af267c92b8aad24b5668e4f799a323354b4630e814f0dbd651682c954aadb726b424d8619223d4536bdf9272ae9726b424d97009d271da43dc52cd8e7a44b2829c9ed08560e5c939507d8a0a252483e4f41919a3d028f8c9e520a247c47d253e59386506cb91908ca6df0a249b754bfa11a27baa36c21728d95dce2489772a68f04ec0cd9934a5d706fc0e0923ea92705a4a495959b2b227ba952d2a527e60abab9cc0352a6957267868f0b295e5b2c4f35027a5de0e2c4f5898110165b8acc1cfa309fe4fa2b38d5c72ce227928b7d14922dd425677d90949fb73f6c6209317205e30745208c42b03b0e5cc0e516d9df245b29bed37d330568ce77d9a32b2eb0afccba5449a89227ba885d10b13d15466a8c9026adaf3becb6b58378e5260da74ad5191d296766cec89eeaa0b3c1ca82572bae5627bab85cf0f2e15584e4059612b36366c44f74e8f9d1e27a2d05cf9f341563f64e194deb46b68d44f659f18d6667c29cac8df2729681e3979a069d5b237c75659e585066792ce4d9c913dd551eaa389eeacef0e7cb3b56d18c765b42840c63921015da6bb489ec9fc70a0c7f15599882a27b27e0c3651f815aa63a496a89eeb3dd44f750d3a1a627bab6cc57f2db1610ec2189eab0d3251cc3457c7af8e27a287cc9ef21f24afa881d10313dd553e17a954ea84f02b4a135a23903e688a9c6d38d13d9669ecd386e6a3830bdc8e056ef8e065bbacaec1b732b95aee14796bab0a7201cc295875900e61d2ccbd9972d5d3db603d95aea4af495c4f753d99cba3964a9e56e99cc6397ca9e509b807a4d52b4bc9e9048a0d14b4b58c5b18a07bacbcd97913d1623ec4794f6a8fb49e4a3e8180a8734e3c7d3877d2b0547d64f5813f23e968262949a08a3eb106c8fa5a2993da446c51e9268aec717f4932539b93d623744c1939ab407250495b5527aa4e27a28f0d3f329c13e4635689ad12c24afa7c2d71b224d402e4a091f29f0f262c4c689faa55f18fc32092aea58f528c7d3576b8c2e19d27b9cf7313dd5cde3d5973727055ca63d597b0b15f4ebcc574e9984765ccab61c415007a0d848b982832a6a55ec11f93b6b45b27ac24489eb048668b284ac617346623cc49151e588264792a88c075036e077ac6fc78727dd465e4f384ff0b0e465aad0c6a313064972a3ece7528f94d764f4824b26b9549e11f92baad930504b64559d875604ec1d4959d2072549a9a6c61530c6192c33b55cf882a573a9abc58b119a3f22ad8c7171556) (q (ReplayFast.packedGroup 6 0x637420a9a9d13d14326864909d27fe46aa864c8cd0a0a58643ea8f77316252c47e489e8b05b0a1c14498e0a69327b4146828f31c144ee4f684291cd5682e3f387e5341644ec9a44e659c9e395cc7059a1ab3227b42158e6b13da0a244f6828731c14a762bf99029db315fcbac5489a91256644f698e112960a1c73552bb99225f5c0e392bb1db24a727a3cc1d205e5abc7a399a09cd727b420a926eaa6715fc46295329cd327b420a926eb1c719a432d8c2f1886638aa44c94b2b3227b4a44828913d9522620a926ea80327a47e89400ab335664a448e691752408cb5798a913da05b4a758031082a6a92b65cfd125e568067318e5d340227a2931c9eb0ed624b49315599a91239a45d490232d5e62a4a7580312b32162c3a18c1d264231a40dc8c71194a27b463e98a502da3214d559913193239747db91cd1d4a5b2c27c9025172a23348c94e69ab325224228845f0d5a39a473580af1cca03a40728ca517266294816982d291239a473289ed082a39acd52582db55606e49fe8ecab5575abc63481b918e231f4d558c85038660b2734c45f08a25224acc8e6913da05b401a9233219203b407588cd21321e7cc474e69a912394472680351cd243249db89ec9cd35224acc8e69006a6aa4228845f183a252428288cd13da48cc20a80ed01d601241598c2f30c25ab420a928517255ab681696af203e62a489b96e9287662c48e198091d9539a6a448e69246627b27a5d81f1e9540760d1867aab3327b460e8bab20465abcc549599291205b480e8c2f203e44dc9ec945d1d4a073caef501dab32279cc429488ab3352244f682891756408cb578c1d3152522422a98f7203e30bc0b3959924da063c01a92c4a91363841d089ec9e8f19a432d8c2f18864742752cc69037231c46528c7d190a6294c598c98b5533b0cc7089ed35521eac7618ea51e8e408c8168bab17522e4cae3841525093d1e4f6816d35521eac228845f08aa5abcc548ca5314a3d1c01881b9291200c44f6816d0f5602bc5d4901d082a3074990926d354a05f4b569912a9135294283948902da00c420a9aa4a913522410b9aab13ce3b1c76794b5296d4a160b684550e96529407580ed00620e2c4f5839708a2117c97786ad0372085c9fe8ecb250952dea5b9198b55731f460e93212d5e31a4c898c71203e321461793611931407660e80b7016a40727a3c9ed29d63d1c60e932113da05b43d584551cca105493681b9354a644cb5692c49e8f06e40b69489006a1054d52548982da1eac60e93213226407c617804929116a960e581cf02f56aa6d54839713d96aa67619aa91752408cb5798e13152307499089e7354a114422f8ca5314a3d1c22f845113ce2ea481196af29d606e40b380310d5a4ff4d559909082a27b2c84cc7d27ae31a49628c7126be3214a7a8c989e8f30bc80f9137320e31046218b951e8e279c2b987431cc26aac90994b528093d1ec58953d08a2117c97786ad13da0e2c4f5892d1e8e1ab40dc93fc9e8f3a343c481b932265fb432d999ea6c33244a7a81c526c16aa6d5498a9354a3d1c5d58ec331c2114422f92ef13da0e2c4f58289129265ccc1e9aab32114a16bf9861b250a05f4a9a850700923e949ee8fb3307a6152d55cec71d9e0cfac84d023183a62c489b901f185e593c4f28b932efa58dcc93990923953d1e76198e108aa3a947a39aab1d86162c726873d25de30744a48505119a27b41c599e1276e27ac4f28fd9307a4f149849137203e69d46174f479d866384726873d0c36114422f92ef0d5a5ff44a485051e8e3b0cc70828913d93d1e2c588cd13da5864a7b838b276e1e24ad489eb276a0cd47468ecf220203942e793912fe63ca47a399bf1f496aae14789eca7af073c0e59362b5535abc8118bab119a27b4b57902d172a408c5d585731d863a945c995c70e966a94228845f25de3074817838b13d66aa4018816d2d7653dcbfe89490a0a60f43c495a91d1a4f1498483351d9e63ec0758c37294a30bc10b83e327ad6aa676198e0a3a330dcc7d5aa59d866a948118bab1752638407480ed246627b2d52cec3236a4fcc35696af315206f4c708ca51f52629439e9aa5042e00c48e89aa51d8663840dc81bd13da4edca7e51d193ce27b49db861b23a253dc4a485050f02458c77f863920fa5fa433d9a5b8346060a8b1c9e72d6e458c7d151d18d5a279c0dc89ed071627ac10b873d236a11549778c1d06e20dac976858b23a2073c9c9817b34b6105c93151d193da31f460e93212d5e31a4c898c71203e32146178c990866324464991d124da081c8bd5a5b9752279c497892d271e5b2ca849a5aa9fb085c60e9321310a561461781cf29f96a9e1f1817ab4b72e54bbe5aa5983a3b0cc708b9329d66a94d2d923313d96a96a758c1d009203b46178bab203e63dad51cfd12dfd6a866529904ad5b063cb565263a4c627aac54c1b9194a62a2cf5c9e5115e15e4cf55a9fa04640b45d5857517296a764f2803d06c268949125a9b850e4a9a89cd2ef072e560a796c2892bc949764c188dd24b954fe9448ecd2a7d42be96590af13cd4ffe40c93ff27163cb4464821b227227949238fe4b533267c4028976ad9b5b344f55a978e8644b2d4ac9e9100244a2d49cb932ef96a4607280e92a15548e3ba87612a45604e4579812b51f322464e5a8db24e62ca7f3c9e70e96) (ReplayFast.packedGroup 6 0x29c49c65065a6ea41928e6c421084e27e27b6d07b1eda3e92c26d84d264956669e58c7cb22726b48cd54eb8e4a1ccc4fd50499cae39444f7839d209162a67979374a0272eac4f389e5295e404a981c78712925c12ac4c8dd2b114de64f482f526f14eb61cf93aca58311fc1c392c0a6034c0498197c11a5954b6a9689e6a69f30749a789e71752408cb579321315253ac3a199132b3227b2c89cc69037231c46528c7d190a6294c898c99203e4734b4c8c2f323a5df45ca857313da05a49b08e5d1d4a6044a845a9fa85a6a7c4fd5599a69e2ea481196af3152566460e9137269e5664c7b86ad13ce1d0c4e390112e464b743348667271a66e289bcc2f203e641c5ca91370c7a279c3a18573320544de4f387290ae66702c08c8cd13cd66e64f3858b119a66e4a0d981122c563deacc982d2f614d3e9a78bab20465abc60e98a931ee518c89b977f13da05a49a498f7269e2eac81196af31523074a3191372efe1cf44f681690afe5664c81534998d206e46388ca518fa3214c528c99192247340e29349183a3974c93936135254d267528f0923965df48108b92b20727b4c169902b3df3274cf78c88b1ef4d3c5d590232d5e62a46178c1d203e63dca57901313da15fc89b945d27b23a949a487292b3266844f5982d1cc966ce4d599b334d1687e83d8373343d6a7e4cc91d2b3434d3c5d590232d5e62a4cd08949185e1cf460e901f31ee52bc80989ed226e51749ec8ea5269265ecb748c431882566435690d5353e65cc4a481b30c3641ec1779a1f06ea0db45119a412c8e39bc4d098a125796a7ed4f89e9115e4e144c88eed1df22034a4e96cab53f60b4d1458a188e611e44fc5a1f8c36565cd0f9101067642f419e5a1fa72253443789a1f242542f63c4974a9ccb27b420693b933814d3e9a78b95205a5abc3a18e6513ca52bcacc86ad03723294c5289ed217a27b435699a1269e2e5481696af315206e49fe8ca5314a31f40de87431cca2794a579599183a0dcc91f99e10b163ebc17b825f3142271c2269a9f219246ac7518e8d0aa654f49c891370d7e407c6348c2f18e24d84b0158a1a7fa27b4cf0825f05ee48fc1b9861b183a4c84d259a290866108c2178c2f203e44dcc898c4118865174cbd9393242662847468fd30b7a534285ec58b217a5abc2c581b90e861ab44e39a9f2192638c2a993910d7e64c285ed0bd0aa6638c4e191c91fda5a740b49931299e06e4a7e9046a17b1ab40dc861b0e8642f436f89ad2fc205b4a7e54cf8d7e4394a48c9ad23a5472628289490c725d349dd58e3ae4614144a4974d235564c665298a5037231f46348c71190a326464881c52bbd4d8610b9833006e4d82d00c9e9047a68029a7c1bd03761d2cacc8c1d0d5a4d3c4e39611194a64c431c98a503721414c71934f23921ab43a589c72c2218e44f6949113d264c40dc861b299e269c2a986e91f1a4ff463e857321921ccc25384a918d23294c52863d08b21114226859f0ba6527c5c98fbd205a5abc6388ea5190a397464c9aab25765f5c017836d06866384b478e72a393154c2b9874b119a173ac71d3bb1d062e4c81696af264262a4c8998e3203e30bc9c6974d919a1e04bd087d4a69f56640dc934f2e9a1d2c2b987291fd94d3e65298a512921d2c9a786ad22c231a463e861b23921d2c9a786ad22c2446c4d690e505de58944f488af1ec65a728e4cc930dce1ba464c89ad0b7a32148728fd318e20bbcb1297292d5e47244f44f63ae52616288dc9ed0e96186c36f91ff0b7a16fc7e9867b02d2446cb948f632c3253dc3bd91aea69f1ab460e863d0c724d3c5c9902d2642644c80f8c2f223644949dd8781119a5f22892c61b224a533c4d690e505de52444f4534f93da1ab430d934f27325aec7d793bb224a533c4d697e0a69f15cc3a5861b0a0a2334be487812776154c89294cf0b9e26b42cd90e505f64d3ac50c089247e5aeccf090473142097c4d6833d290653cc20997aeb1433e8482398a0ad3b2524b4e574d8ae61d2cacc863d13da4164c81511b93da10cc88d4f2f86e6024c12f8f2eaf9353dc3d597089d47095cb998ecf25956686cd08c1d1d462e4c81696af31525f247518b93205a1ab4cd089e50c7a3294c528c1d2642667c0dc9913203e30bc0b489ecaf932eacc7b901f185e05a44f64ea3b3423a8ca5789ed02da05a431e9a9f2f922eac39e95990d5a4584cd857c9985e307481196af203e62a489b901327b2517479c8ea4b08340b480f5a9f82d21cf431e8c2f183a1ab44e396c52c226a7c2c58b952d5e407c5d598413151469e28291a7119a5f24282874b278a4ec2cd0d9a1037a06ec82c89ecb3436684acc86ad20462eac8168b9513da2e4c74189c7082a49c2d48c55911a2173a741c8cd0a0a1cfc2b987192e4616ac2cf889b2f935f242e7513b93da105482954898e5214f44c8970ab343566460e96af31526684617901f226e4f64a2e8ea529122eacc7b94af202644ecc1689eca2771cf42bf9902a6931cf44e3929ca1931ab44e38718b20727b420a9271138e640aa44d6af31523074cd08c2f203e44dca2e93d91d4a3994a44959921924d2489d50c993da60b44f690c9138e105493850c98b161cf4356933b253a5c8c4f290c91d0602bcae39a911f5e57b482599772e9a6a044f450c98e32086cb9185052dd23104864879f2f42))) (q (ReplayFast.packedGroup 6 0x162c17c80930d562684aa4840b231e27948a481b9093e11bc17c82f7064e58e44f5840b13ca06e4c0696e30c363f8472e824723aa4a041ec99fc9fc3186c39e91b513ca270c35590511f4a00e4a6e934529965f943d38fad346618e47d08fe122ce07a47e6518fa9b2463c283987b225e07a4a258fe121064284a17518f8cde429431e909b321d6906d20918eafa7398cbe958a1890611fc4f4876713d54a8e76892a2a20b279c7d2905100864412d20d88513cd513e0dc944eab873adcae14e65a292271ccea504f9016413acd0d3bb333d51a631e9468b5271eac44f5349a70649a49dc894b1e3d3d062c589c31e81640e096814307464a82bb2cf091e0a1cf430d99da9dbf091420a8edeb25764ac4f757458e362a5c38e50f593ca00f4154928aa73727ac4c188dd27363e9c55a9660b50f1a5c3909a869e433c843ea541f8f3e507a9c9c6970e7e4e4ab14d62931e13cf68a495e0a72b1e7c40e9394ac4b5894a76d69f13dd677e4f7847f070e06e4cef508f9292423ca7689a10c363c7c79e945521ea249a861c61b1cdd63de241932da6c245241cb846eb00f63c4c0397c126595c9eb9389e8a6bb27a41b0935caa4f27a4b9398e0ae635cc4a9351f393ce16142a99434b4b756b4b20565d93d63954b2e5aa793d606f4c70965d84825972733c16d1cce6a9abf4c76b256621dc1a589e8a03341bc83a894909fa4e72a59c9ed02d2414abb1c92f2ec5444646691109cd31ebc3d987d8a9f70e8cc154e83851241648be982aac8715fcb215181842e4602746d235280d564e4f2857f2b2541fe4f7907f15a25642b2dd6f5153a596abb0cbc1177e58dcb079750a23755243894f199e323c5c82a50ab9aee21cc6bc55f385de57ca8d3c9ed05065082c95c39734c55f4e72e825b2fa53b0e1238fa4a9e706cca795a17ab7a685ab45c47f339160fe3a189c1134a60fad08c423342160fe4a3983ea1e727a48799820a45704e4915572786c26962ccbd9970e5e3072b24d08d216d4f1697791f4adb74e3c9cb96dab4f303f474fc03701a943ce9f99170ae2b1e94b8a50f1a3024142cb8c74b32e13e5685c91aab32f1cbcccb902d172616ac7ca89ef21e227b43d590f3119a165c8118ba9205e086c01e8e9f205a2e4c879803d0b5643c43d487ab119a165c8118ba9043627b420a9a790a0a23349e25a79b1e603ec4e1900334f25924b93908d055e45144f48fad06225a2a74fc41531f630dc617816926c605f4a9a818f29b649b474f89c5200669e4b249727055e48948a289e906223b0c07d8f71ab8e0352878d0f130b13e567ca9997205e1cbc7b88c2f186e63ec4f6992b1ee2469c85588cd0a0a40b45c985ab20462ea43d598592e4e446cc798a5b05125324bb09290a1572334282902d1726165c20a90ab278a40b45c993091d1a271cb228e829d1b27b420a902d1726408c5d4821b29924edc93897d124da4bbc1cb89eb129660f2855d1a7119a14148168b930b5642ac88d89c70a0a27b48168b9320462ea43a1870d276253244a591c1a76e49b2bb0d3b72135446e8168b930b2e4f163a593c4a34f27b47d78e5705ee0e848d387ab2235469e4f68faf119a14148168b930b2e167c2d58415234e271c75297610e86173c79a96452355469e4f683a13452252c2cb859f27721d0c8d3592b988631040d9997b2dd24f647b889ed205a2e4c2cb859f20462ea41b9992b050627b2c95c505119a64ac17b83a104be47043a593c50b9e63cc8808e8d067a125ca7d969d094e104c9dc592ba05a2e4c4f6902317525aecc9594c922fa4edc7345623867a4b2c88089ad0dbd64ae4f6842f205a2e4c8118ba92d7665ecc95902d1726408c5d483a3273164aec9584a72c460fc41ef953d0e52096c9cc98e126aa030cac084750882110c4fc834d259564ae8168b9320462ea44f691892731588e8118ba9011240b45c996bb0b2e129c25494f30e52588c9cc98e100ee569c22095809ee327b47b883a105ee395c7d7902d172605a410d911b0f565ca4734818f07be64aa88dc7430a0a40b45c9859f0b2e23342e79023175253242d485ab30b242ac79a8963138e1c3438493e927a243944d686191292446c3734f71a05a2e4c8118ba9299227b40b4938d1ee205a420a902d1726408c5d487ab2c9e52ca7b8c9490e8614142cf8597119a173c2d485ab0436616485594f71e6a3dc4386870927d240647d686171f4219ecbf4803134b552ce84d8fa0b2e3141446693c4b4573974d15568b81aa08fcae34f959f2a2054ccb902d172616942d585972d162324cb8880113d22054ccb902d1726224ca59597191364eec8168b930e8623242cb859f2c221564cb885cea96716a42cb87290e1a1c24cc194b323e6120c4f789c325b947ce9fe807d2ade1854bf44f9593da2324ccb902d1726165c2d585a520462ea4817889f113a1eac4e38f9523e640b45c985ab0b2e232444e8f95138e16948118ba921a21c244e08c4118861a5434789ed27fa63dc86197452c7263ca8f9d8fb186e30bc0b497292c9e4bbc39290d10e1227044f79127071645f44f593fd2a9e27a48bb885b23e6186cca689412ec963de4f781b92ede5dd48bb89eaad17232440c968b0e12227289bcc2f246e4742a84da2132096046400881b13d2120c9b04ea5938e22729b0d19b14e242229c6c9ed34ea) (q (ReplayFast.packedGroup 6 0x5df4639502da05a4c82806d02d2019408e8119320ac475e34b115523aa463e8a7b6cf6d13d169fe72a9a7ea6ff39549bf51c1a38227b2832d06513dd495e92b89ee9d1b3a344f65811b02227baba6cf032e993bbe777948a9ddb1aa43538eecb28b65144f6590d938e6432843d087201162dec5b89eea0631a7c81856b7ad6e660aa8cd51926f968ce7819a32acdf270cb37590382e2640acb8c57532e15d8e4709762b42368444f654fb82d653ea79ecf3d2f3d514ea2989eca5834b044f75253a4a627ba8f6c21b23d95686ad089eeaf6f5edc4f2589b8502626a835c2ef20d549864c79260aedf5dbc4f751e5843a4792a68c49f29a154167829504a26344c44f3536193de127c0e082f926c1463e9b089eeacbb3944b2e588d91c26232d2ec1b534b9401e7279006a13f200c84f56d18f425b42b57d6fd2d5e3074817931718ee32948c7973b320a4284b4689ef243e67bcc3d9a2313da420c68a89bb13822a5c97c89c720261e7c4f788cd17565dbcbba89eb13d2279c9c290d5274652bc8b68fa2a027404ca7294af2c4a52acbbe8b951e7218f4cc090d6a9cb00f43cf94e52dfe227c4f488b522d152ae5d588cd17525abc60e902f262e31dc652918f2e766414c3d9a2313da420c68a879f152e4be44e3968d13de5894cae94ab051205b4a5280ed27695abed1189c72d1a27bc8418d15152e1e7cb7e96af204640b4cd78bab172a589444697150e862524c8b977133423d2c406849f21b227a297cd2f93446420c68a879f2a92271cb4689ef119a5b3c07480ad015e512ccdc902d335e2e54b128729276a3f52a25c9ed119a1e7c65294ab262e40bc60e87432bae645cbf156cf919a688c4f690831a2a1e7c4dd89c12a92271cb468ba9204666e45d49023201a4c5c4668ca513de463c63b973b243e6414cf7901330f54be65d5902325f22eac811900d262e27b4b4689ef13ce02bc056917d2d9e5bf4b5756cfad1a27bc24f8ca53446271c8418d15231e31dcb9d921f320a67bc86992f725d2586c4f481d503b65b3cadb52f9a01a4c5c6528c7d25f25cecc82944b28b54ed63a185052ffa53dc3c493b49fab23343cf86970e7e1c744a499171e964eeaa55c9ef22fa23348c78c772e76487cc8299ef30f6127cd3859b9ad5e1d0caeb99172fc5404e4f79a450dba5dbc24f89eb34e24bbc1cb861b31d6447acd7d023205a2eac5ca88b5222145d68ba99aeae5b5cb44f351338f3e22ac7e89132b447688c5ca955f3446404cb4689ef2106345434b901124021cfc31c86690cce4e34cdc932913d252ac9ab555f994a40b4806931713ce2eacaaf94af1faa463cb9d8697320a4284bbe95591839404ed118b95205a403498b90831a2a30bc61b8fd5231e3294b9d8697320a55648508c1d2026407c8089907265227a489f863929565dea89fc697240152aec6e91409d5b1e8c40a8eacb44715fc3948697248561666529904a5bf237496f568d8d465a344e19558ad1b5a34b57902d338a2e52b46c9ed183a40bc98b8ca5210634548c7973b320a4284b4689c32a92616439e8217082a00f43519011279a1c647b297d11fbe1b343659a231f2a52ac3db913ead1b616439e99c529ae27a44e1880b2d1a1a8c80889e9130e162cb9188ab0e321b2ca7f5859983a279c5d594af2efa67145ca5509a5f65422734ce69222143bec82973aaa135424b9d5083a10632948155083a10630748179317231e5abc8118bab205a2e54ccb874b25e24bec63a8c6925f200f42b9869713da6704a3484150c7618e4d5290ef30b25dd44f45083a1064c5c8069023205a2eac5ca90b10e5e18c43a185730e3a1414aee89490d4e1aa4ba6963aa1074bc48418c7525f632948155603a0464032751c9e906c20914a9050a198ee31ccbde5083adfa31a2c2cd8dd115e3f44bd09858a8975bf4b5750b1a62e3f6c817900d185e3074811902d17562e54858938d13dd61ee63e921f351d475607d807901a9569679795a4adf315644d596f8adaf1a5c77f86350bfe5b5a7f0c24723f9463e9788c7725f5516e63b8c8928b5557e4f38bab295e4772d39c2ed34e5690682880d4a5f331f497892f925f6487c6348c74a8fb5ad40be51238e7a448aabcc94b085619babf5c6392fd53d9631c9204a6ff4d9c9bf57eb8e8641f2c90c8b50afe695a8d4d1a92f85470620a91c0aaa318f4a03522f92925bd49178fa6b3e301f4241958183765602af2c24b2bc9683e72a8e4d31c2683a74fd6a1042e04e47d290511d3d584eb09858b13cd584eb0989eca42358dcc939211239552e675c9154ab5756ac4f4508f93d65c5c84755ab868a56aa847c92712360f4c9405613ac2653bc4f45613ac2615fc4f294c91016423ca64880b310a63d42c785911efe45f44f5919d08164d94a5c8fad0c3267c4aa88fa0a11f2684355861b0e7a47fcc7a89eb08160e2c2c8858f1efe25ec4bf919d20e2270c8a490771292423cad691df297251bcc9082892e125faa847c9490d56186c39e91ff13d63c0cd1986390282423c7b283d324f152e6ad694b91f5e4fccabc8fa0a5474a8ca3e56e392923bb2b09d61311d623b4ad656139016584c8ce96e2ac27584c1c598f513d5584e8a481b9093e11bc17b82f90b16584c4f5857f13ca69044d0955f1292186c39e91490372127c237857f13ca27acc0685910b1e) (ReplayFast.packedGroup 6 0x481c03b92249e633c5c48c890f11be23749778f31272e3ea44f689ef3362394c72b8f852a6d3cc678b88dd13de4bbc7d58f31037666c472893529e633eac78b88dd25de41249a950f5b1ae43d47988f331df2237cb7e873d1ffe271cc2f96c50e32086cc6b90f51e6a3cc4801934513ca687c4f6803d2b0a07649034fffa1ea3eac78b88dd13de4bbc7ff82f726a53ffe97788dd13de126c87250f591c2237cb7189ed08563c5c97781691cd53c5e46e89ef13da3c5c4f48289050e63da78bc8dd13de4bbc78b849b21ca27b4c6b891911c2243c46f89c707ee43d479a8fd12e765b8a87ac7ab138e237c47089ed2b5a3c5c7a383f714b60a1c144890f2482226487a934511be2384ad68fff11ba27bc24d98d7220246d47659a1f1232243c4f688e111be595446f88e12b5a490c10d89e513da558cb2093970c623eacd3695851f4204ac01e8e871f4943d64f295ad2dc63bb4ab196411f5618c484d8fa09d0f3a1c9034f1791ba27bc24d88dd13da0a24c6b8f1725de43d49cb96ab2fc2237497789ed31ae0a241438f1721ea4e5cb5589ef208e0be49db91f7079653eab55cf3313de0a248238a5b0f56271c1fb96ab13ca1cf49e3909aa1eb140c77c88dd13de27b41449047121e246446f90f52c021164144904707ee052c17c8e82a1eb3be446e89ef11c2237c96896e2ae775954ab15601a7765802968c9ed08565732a9bcef9277654da78bc8e111be56b2af3d7e121d95006026866eae0b1cbc89659b3a28264827b3c85f33523d9ad0fc9e7343e4e5c2a998d6b43f279c48b88e1121e687c487891913ce27b446e99b3122e5c1446f88e131ae4bbca005a1f919a5fe2a00c9ef295250047d489ed0506687c1f395e71e8e3c5c96855e793d2579cc7b5a1f93da0a0c73558f785de126cc7098f6a80327b42dd828325a20f9c73559b393ce2334487891713da279cb8288e125de5fe41419a28aff33be4bd097f8ae0b10a44669704a38f544c39791c6a8d327bc24d9108a7ab18c490786510ced4b464f6972102d21d0cd1f866e9f7f3efc43588691f4d508631d9872b1af691446e89ef31ae50844f692ef25a2412487d91f705f24edaa9bc5032c031cf433752d191ba27bc24d98d711be23844f689191226243c4e392d12c021cf4a9b51cd9fa24902a9bc90f0c7a237c47095ad1dda1c4ab00c8df121e2384489891913da635c46e89ef0936271c9688eed11be243c4708913123227b4c6b88dd13de126c4e392d128424bbcad696af2dc61cf47d587132c3a41640a6982aa5a31cf40b496552d5e4b4437582272c01595639e95ad0d5258ecb2293bb0a0658cc9f4867b0082193420a81a325893a0674093e8a5c34ebcb214f47938e3f22c07d80f28253ba6462881910b1635e35688dd13de246448981b92d5d508646e89ef2842244c48c86ad03725abaa10c9ed08562374a1089191226238448788df31ae27bcad68ee908865894177873d13d24b3c7a386a90dd64b840fc98c89dd327bcad69a45138e129c1e483cb078e463c77488c510325f94c8686a92486492410d85a3271659549034ee9a5961cf47748f470e7a54dc049836d239a08940f786a903fe1baac6bd3972776140c39e866e9e8f1aa436f52f1918a206444b541f918a507aa10d4211232244c46e89ef0d5a1cf49785421a8423d1c8da83c9078e23744f792ef119a279c46298d720924d4acd2c6ff2525508646e8913123227bc4f68287051250841e583f3334a0be4143828928423a0a7a3c9ed079623744f789171232244c9778f470f560fcc143828927aa140c9cb8fab20b2508409892a09e8f27b49778429121e23741e389172e0a4e5c7d589ef21ca0bdc9a954218d5a4dd4b5752f183721b7a961c57925855e7e63e98c0a6a74d4c4f656af8e7a1b7a9a9c41526a53e7e3d58283118a3c827ccd1b5247144f62c5913ca4f749e4528927a9f37584c35587129f3b26fc7ce8f9b1f323e7c8739588ad1b6384bb759f9901627bc23f99f8ae5b279c2c5972cb447688cb469083138e27bc68a96af13da5e7c61796fd183a40bc61b92f126fa63ecc018bab1752310462193d92dd250eca2e98412d762e54b8a99970e8627b414194210d2e186c79c8f4728d25c2431c9453074627accd99401207e687a978d6fd183a40bcd1189c72d1a27bcb5789ed05065e7c6178415007a4bc454b90831a2a329487790090d2e4becb9d990503725ef487a90d521424bbc1d0838b0746569431e863b33024b149b099e113ce2ea4cce98c718864b4c9908b95220e5002ad2d9c11e721b1c36686bf172a4994c20892d318e4c24ae4932117562ea4b7c95a4a14327bc0dc89ed082a49c48c4816d25d143d665282172dfa307481790ef2d1a27bc0dc9a2313da5abc8418d15138e27acb2e9453071618f49db995931263ce40388e8521e95696b5d95a4af3f5abcd1189c734e9408e81198fb30065b54cce537dac0630dcc019137183a6672a84d321318e48dc60e52f5a5ea5422877d32329164becc3d90eea12b3c0c84a56db9dfe5b6a8eed60323b960166a09804b2d33504cb458019a826002980cd3f32d15a56b4a9300b3075a546975693ad264c02b9ecc9b2e79629664d98a49fb73f6c63a50099fb631da978cfdb25e14c5e98b8c74a9174c5c63b5323a62e4bc2bbed77d26454c96bbe9324a643)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x576e7d193af2bb562b6177841502d20e2c12598ad2a9643dc8fb8d872f7e650469a978105264a62cdfd775335556fe4f299c5271a27bace6d9cd2079642646188a711354d066b393412f8235ba855cd67261e4c2c6b7910f1aaa3e32be0d3012f8265a28d2d1a521566422c45cbc10bda2efad0bd695233243fcd0b536ba6d627a2988cdb91a4a359c68c91991a5235bc988930f31e2594c6dc89eb305a5ab4c4595bea6d7120c9b54fd99f921644d51578fa0de5e3c7d35855a2964062c84d9a92d214dae10b936ab0cb3c8cc0b8f491e2a6192adfd1b92b7d466669292ab24a552de04583492b4d631ebe189eab3ff591ccff534786c24d1abc0cd35305a0a54bc05a9d990a4c84d4e98c6ac53346c6949628ad7b1c84b5e536b93d200f49b551a9901646a444e54b599261bfc64852859cc63984baa56ad9e0a3c1cb8654879e1a3c3cb86582d9cb2396cbaa51a9930e66bc4c99060a4a766648538f8c9d071414741925313d24ca44f355a193de2684ad0525393de1a8c46e92529d073a0c0dc91a8b28736e46b3910f32854f5ec6e93851f4546a68d4850109f63a0c9eb89ed02d247ea9ebc9ed082a05a49eb93a1305a4fd4af09486a7af27944f68415007a4f5aca0c9e9221e359c4f684151c02355cccc8d6f1afe479c7f79941305a51fac83c9ed310a641aa93c9e9037640fca935aa9869656bac47c86f256546a64f689e51d06279cc4289ed037606f4c83d17d320d49864599260b42b152c2959a14a8d73c4ca359552a68f00f49a3824b235167bea4599ef35414266177907b2b4d505e8f38e01282d6946d2889e4a9270e5ca495487b07a504c39f869727264e44cb08553290d3a0e2828e82a477264491d92c50a76068cc678fa6a99f27b414194ce9d0727944f389ed310a62444f68169082a00f4c4297b123ee0a1ca6482171d0642647d05891a2fa0e8c0568071312142660c395d0aab34c84aac8c1ca7ff0c4cb654f9f8f0e3e7ad4ed6e932395f0e01e83610496693c52c97c29f973f2ccf057c9abda5f22978c58f25e16a064d691fea8df3f44a375235806a48d279dc6971e755f26b428fa2af6f47fc7d34f3b8de23cecbdb593fb27e52aa892d8071ab5687e61b9a1ea35f26ac9f34f63a85a669a739d54f33c15a3e35189eea99f533c4f65aab8cce6aaabebc6f10a924e4295dd08d1306663ad55c66d0e521a5cba255f7a04657dc8164ec58d46270c762549fb1e265a281cc24b08fa40e29dad2ab27693e3668c9804b2b327acd539958a9fb631cc9f4f1b9e3a3c6aa67c4332ed14b5e96b90e8b00b660cc0255bfa63256fabb0cd151756408c4f3980533323464bb09321335547ee4f6839723f55f9e14393749d7f10344f7838b2d1a3afcbf3547f93da0e2ca3f5931b302463a743d5c71f994dbe4f5824b26de3a1aaf0d2ef2f6162b61c598ad2bc142c61ca973ea9ff27bc24d8397257944fe30492649e373c6c82d5907a0b25ec2ad0c9ef11ba568280fd6612a0d516e9fa8a7124dd4a664f4824b08fa4a627eaca7124d95dd60dc9774b3733c1c7858f0f27353b1e7638ecf21b5512e0e981eead9f41649a94f4b93da45241c59737112d5a2eb4589eeb3433e849db94c2ad1b5a344f751c79df63bf48e3556991ba55a2cd7c80b12ed695609c9a54b16b0e2c1cb98b513d567ee23f99faa76b4884ccc5169a46e631c8b455bfab7e534a8b4d237194a5bf4a7254aba26a5d4ad0bcd6f261a35fcb2991e7342d539663493d4a2db125424789f8a027092c15c52f9a36a5bfad02d2ef340953ce90e8d671ad53a363c08f20b0e7162cc39500f80fa403a729c9ed1ca6393c0b58e8c9ee7584c7b9510593ce02bc882597b9882310ccbd94f32a794b4e3d591b5112d423ec3d8c69344150062839400a8f3085c09f840d2bff05a4aff5a339dfe3bec9cb9a32a1b70cdc532833caf533adcbd48fa4a2df0bbc1c5916f21b562864e38896a14327ac46f92b4a27b270c89e547b8c6251ea8f4cd1b23d13c0e475878122923bf47808f03129242841cb9613211a4b944e193f33142268430d8f7f2dce249c4789479211d569639e8f9aa1431e044758949217d580620697e6a17f268485f4e719342430ace7c80f10164afa75cceb9339d54b699298c12c6e63ca8bac9e70a0a45d4a964e75881a39d2bd4d7a91ce244babf0c169082a4e22b55d6e30d4e64baa48d6a52f826002bcad795249a4af43569490a26f40b489b8c1c9da707d4769553f93ca085c01e841b2a7d4df6617937cb00b6664c0297c1af8234a2b4dc58b2d353a1e7d0923528813f861698fe0adab0d74ae54e6da9c60acaba4c2d3048e0acaa37d14128de3e8aa6fc9c30f3e537c80097489cef39dc7364f97b1ca3e5ac01c9ef03725dbac0bc9e91fa245dace1c91d3386605a816d02d31f6600cb6a9840b4db1a5caac5655935a12744924ecbac265d5a7ffc4930932538ac37cfa7271e61ba799d32b2a7a63029ead93f2ea66294c6bd1352f3d687ea3198fa9e63242c4868676aad3260440595689e2f4bbc78b9a3511ba27bc79889c713da237c47095ad1e2e687cc6b8919121e5b8c39e8eed1df23cd49ea93cd277a400c9a28f8513d20bbc2418e8f268a1054a94932931ee22d4867553793de126c884873d2e3d3e16ad69003268a647c92089e5082a577c01e817d0272) (ReplayFast.packedGroup 6 0x5af281cd03913d15806b0089eab40b0e2cd02500fa01e27a2bfccefb2ff14dfe17b937eb023205cc08574d9e025d32778cef11ddd3f062538fc0a38f471c4f25775aeea27ba961c80d258549ee93d89eaa9cf539c4f659038376640abbed3212ef95d8ebb189eaa9f706eca7d5a73850269ca9eec63d27b94ed69da9198a64340b49905513aa26576a8bfc07122fd47768ee98faacfb43fc98650138836404ab68d6d12efd44fe3f4913e9ec71a5c7b15523909a213cb5758afab1e62ba95dc58b0e7e4f1a87ad32913d15b5e4f69a171d8a27bc9c69a171d8a27bc0b484152dae43d41cb905325764bc486a89ab0d2e1e1c462873d0c36558c4a489272a463c844979a68a5771eacd1a56d7b2e6685ac83d32913cd5516ac7858b2a8a62ba7dfc9971f7d637ed0b9aab31bd42c685889ea9e9713ec2e99a90a52b0d8494a50ab84963cb289fc9eb271e44fc837561f8fae2b0c3ed516393ce23348b15283a506587aac9c77b0fc63fd2c71d3bb240966fe4d6849b2b21685ed0b99bf31c61c9c89e58e3b1c6564c85558e3b42e270cc715593b42e564cd0b99bf0b16270cc71880b119a3d2aac9d8f513d566fecdf9a170d46564c4f689e7310a270cc83958f2dae4aec84689eb081659f4b09838b02d255b4b3592731e060a1c96998af1f564164a7892cf220261b40c899d6b20f564c4f68169082a685ccdf89e71386641c9b29592b20f27acc8395a0b1c7685cb3e9592b37f271c4f69a172292564cb3ed5a113d62684351967d29e14daeb8d91faa507203cbea508993de11fc8445a17adfa685ac66cb95341942264f79089319a4a0cc7058718d2e1cfcc385a1793de27b40b49a17082a414c1cb849b2b264dac2c599bf2b0a638c4f482ef3199638e0b4841520a60e5cd1a87ab26ad4dae4f689ef342e05a4ac9849b072e279cc42841513de577c84d90473199414e4e39052b42f27bcd0b89ed02d210544f482ef26d6564a930c9bb24c13f062098fc0a157564c4f489ed02d21054177936ab42f27b40b489ef2b26685c85598e327e644ec855959313da05a48d9513baed26084b12913ab1c742acc71959327f256fc4f789eb342e3a0cc9887ab2e521ea4af089eb13da0e844dd89c1119a162c4c8873f27ae180c95a92e72c9e4dd4c485931ab2627b40b493f92b7e1054c9889ef13d6685c74188cd20ea3bac4f681692b2646cc8554eeba7ea1f543bd89ed119a162c0b48e83082a1cfc77551b3882a660484d936120b142aeac989ed02d24fe4adf8415326227bc4f59a171d0623342c5873f21564fcc3b697bf24da1eac7759074a1574fe4c6e873f31c626ec4e0959313da05a4adf841513de27acd0b8e83119a162c4c890ab0f565e84af08603256a641c97350aba7f21cfc34b98e313762704c9888cd13da05a4adf89eb342e3a0c20a90ab25de49ccb8b93ef236e244448a86e6a1574fe4c9888cd13da05a4adf89eb342e3a0c83a9593082a00f44c890ab1fbe46ca855d93127f223344f789ed02d256fc4f59a171d0641d44c896610e7e564c20a858b320e3f72775c03d320e4b147ee81a3319d638e9fc95bf326223342c58fc90f52638ad0bd9312b7e4fe44e393570f52638e4f593852ee26374c715931a71a27ba741daab1d0566fe34b873f26d1557e4e3879f26ad56fe9b29592a7f34fe4ac989e713da05a44f78415320d444e4f782ef2225641ea64909b320d44eecc090d6a7f3361c60e902f1756408ca45959313ce52bc6e389ed1c0227bc6528d67138e4fe44f58db922be44ec4f48d57221e56fc2bf8b952abe4c84cdf97bd320a64c46ef9a16ab7f44ec4f4910f1aae4fe44f5915f1b72271c34b8d87183a40bc9918bab2046522c97d959313ce52bc6e389ed1c0232946b395bf2f7a641497e8eeb21564e344f750ab9bbe685ac98d38d13dd3bae4f78ca52eea66aa89dd3f913d665fc89d959313ce27b477598851a2a4fe44e386971b0e30748178bab2046522ca5781691c023294adf97bd320a64c468c8ddf215564c620a89ef3262426c82350abb4465a4c6929779292234a44f68415007a27ac8af8db91b8e05a485593112ca6355498c94d31bae372cade91e7268263c469a8d37290e5ab494293e328d648ea89dd38d13dd3bae9fc89eb32fe27ac3cf9385138e22ac44c880d1dd56196cc099c8b26330745d589e7295e56fc4f78ca533564d3c24f9930a7f34d94ac955bfa0464c84bac8b94b3b71844ced5593ab2627bcce289e4ab275bf4ac989eb21aa3074adf894913ca67142bf8729194a1a5c79c92430c76199c32e98cf27f261944f5865d319e271c3338ddf0e7a186c34b8b9313da05a470089491a4a44ec17790d5129227942bf8729115e68744c893851e2a3c8c9dd92cf25c644047d3876d0ef640dcba5834b1cfe3de289dcd57227627942bf8729116a1e7c791978f2eea3cea89dd13b1b0e5dd4815586593d222bcd0e899130c94fe64f285370a5e3e8cbd087810faa1f6c446888327f258ba815d00d264640b4a4592fb1a2a40acc3d99052d265de487f994333325d849c9970cab2727b4206838b02d256fc4f299c50afe1ca465286972486271c939818f2b2627b41c5921f172630748168d25201a359c88782ef08fa651cbbb9795269e67bc87786f10dde5a54955970d2d4a4c2cc56559393d222bcac980412589)) (q (ReplayFast.packedGroup 6 0x25248af96a70d5a06f40dd90590e7a65cc30d97051ace377c9a7910f05de4c2c20a9199285269fc4e38a7121925b149de8d8723ce3fbc98c98fb2182576c8148dd72f4636e41259a07027e5fec01d80350302638475b97351ed969fe4f782ef20b269fc0b693b72a4a45f485e9380b4ff443c6ef89ef28fe36e46c39416ad4f57ec4a489e513d239c44f7857f09065cbcb5389c714e25dd41779109135a186c83990c30f121e0420a8eed2d565abc92196c51f563cd4c1b9003116a4764d3f803b2aae5e6c73e92c4ad4f57ec4a489e513d239c44f7857f09065dd4177961b21a64bbc4d6873d0c365a9c3c08eed29065214b8292310c7a4eec20a92c51f5600d4b3a55fb93ca27a473889ef0afe120c1cb82ef2a5253fca3498e1138e12a425386ad0e7a5564b8f92432d8a52c410d8415006a5ce4962817b1eda0734ab99a82aab3271c462857f0e7a5564462857f2c8a1aa4353889b2bf62054af693bb3092169cb195559a676584492186392bda628475297a10b4657aa839c6312c8567f631c96109ce339c44f6593f97262794c9f98c09ce3270c4f2857f2e5e1cf435596172676584431c908d1ce25cbc4e1873d0d564cec4f296110c7242344f484150afe4f34c559529229263dc14494e69ce339c483b861b331e67f49f890029ce339c43c089a111ba252435589c3315641cc40f90952dc55446bda94f52a2162ae46e9542aa235ed4b9e944731e66302c9fd43b264a54b478691caa0b723744a489e70e962684c2b4f299e52416a99ad69b266a64fca62977ca63f457cade5235872e57cabced1cb26495cbe4f489eb09125cbc4f7813f2f3a27b2b97c6ab2e5d49fe3c09071129242fab97c9e913d61224b9789ef027e092c80b89ecae5f2794b9789ed13d227ac244927f23ea04fcd169235263e086ca8893b731555cbe4f2872f263d4cd6a55969a9eff05b4c87523592924bbc20589a10e7a186c85f948529061e0431e8631277648c47d59235258946de30d89490a0a1d2c8525929b2e264a2918c4fd24615a6e63e8c852ea650ac9ea5137a01a44dab25c03d2c9555164c3869d134266bacdfc9e7175652bcbbe52b990024ae2b6bc74b28693b6e46488011db54ae64d592b8b0e3642c7de9208a21720048855651a95248e2a0ec2d506ba0ae2c07d80f28394ae63c388c525714c0698096512f815246b5294912ca3482cb2850f5a1ea685c40098712dae27accdf9364b0e327bc4e199d4b37f685ccdf88c90b1643d44009871138e62843d387a92ee25512c38d6d713d643d44f699bf30e20e2cb9b9a172d36552c1449448b0e3685c400956b30e20e2cb9b8169342e156439f86971192102ca0d89c1236e4e42cdfda1721ea2004cdf89ef13866752cebcdbb33ae27aacdfd9bf13da279cc4290f5342e5b5c4f58f7f07165122cdfd9bf2dae4d944f559bf93da43d4ab58d25337e371cd0b8f7f10021e1c46289ab2572595c34b96d713d60e2c6ef8bab2c06279ca57921d1b76688cc428d8733e6345499a9241172a4774a45987b194a5cbcaac990533564c6cbbc8d19320e524498696532b0e2eacd0b90f510025b5c4f5933524822e544f394af0d2e27b475f99f31a2a4774aac8ca53356346446296572e5e12a4253803d02d2102cab58d25337e1e1c4d592b9349e4564458978329aa53747729966ab0f65f48f397a3263a63ec86095db2052375cac3988706620ccc8445a4f9a5227ac3d59a4f28b635546ad98f130fe5c3275fc9ed13ce685c87a96d713d662147bf8ebf2a955cbeaa4972f0f4e62ba99ac9ed13ce6214b6b89eb21ea685c7bf89c72a960a1cb4659bfb42e43d47bf89e721ea5b5c4f68697310a66fc4f5838b2cee411c8444f7facae20044c395551efd641e8cc99071aa9686e23e9a1aa1eb5b5c4f59a1721ea27b4d02838b2d1d43d687a96d713d627b40b4843326695c764e39406a1eb5b5c4f589e9349e685cbfe90f4a36f26ec4e39717236d43d6b6b89eb13d2693cd0b88c521ea270c40b95552e3943d6b6b89eb13d2693c87a9a172dae27ac4f489e713da05a420688c5138e5cdc93998df265143d6d0b89ed13ce231487a89ef2dae27ac741840d02d2685c46289e9200215fcc909a572c4e4d1c9a29038a003279c99489e8a1eb41d4d5590f4b49f1eac3cf9a4ea3e3397c8f84e839d06685cb6b9001102e27a44e189eb0d464654125836113da5554d02840b24ae4b54ac680792a41495e40b89c30b1e495ab8ed2f1112e495eb099256a0033a0c4e19a1720021a8c4d1971d0f3e563c9789070a0033a0cb098e83342e270c3cf9000b3af675ca3890292bb6446486050cb938e377c8654e8393de27a417796d726ba27aaadfd46323a14fe6aed90c0a36735acb5698b8a3bb518c8ee5417a61650a4b299416a19740cc81495dab0ff61fcbc15119a2324c74ade90cb1b8d44ee6de99d6a637349498290a72d255096a12931aab7b56f498d59d7ab7a3732c36cd711b014c3e6b7930ea5f735bc6c05323a6464bea8f1cdff23c548a66ff9228b1f738048f14fcf9c023f3aaedce01245148668da8747243149269c592489ddf270c4f75465a8ca27a284aceff212967fead399feb16b4bbcc5a5959b2b227ba75fcebf13d55b6e77d96daa807500c4f7545b9296516a7b3c85b1ecd579e4c095e6b4ff395cd3f56bd8d2e) (q (ReplayFast.packedGroup 6 0x1a5c377861328e95a9eb5389ecaa87186c4a4867ab3cf5544ce050c98b7a5342d26c5510de2583280bc9ab0c361cf4d3453cba79661ea761c4730926463a94ec73d25396486c299920b1c758ecc7154cda21e65f2a5dd4bb13d15c569cb949b919a1e7ca4d93852e2a186c282894932e258ecbc79a6f285e17f4a6656a9928e5aa2c14c92f3051681e49c9a02a9071cf430d8949290540d69c296e2b4ff25247fc5215928253aaa02c9e711925012b21d643242a27acd3f89ef354e00d4b2e81bd206a106c4f2857f340e06ec3569945138e490ab03c9eb027e11fcb038ec33125590e90a964334fe27944f7857f13d6106c09f847f13da0e2c80b816926f65dbc1239a4d13d2271c8649634ac872794d3f89ef2c861cbc0de81bb13d648542bf89ed328a0e2c4e399e70c6e18d48e691f513d1590ed3f89eb13ca27b4b219a7f13de27ac4f6838b23ea27a2b21d76f138e590c92086370c6a3f42d3fc9e513d669fc2bf89ed25de0e2caa15a7f93ca47d474d89e8ac635b047d059cbb05a672cb1852e190124b82c1ac573306964562e99914b06b1cfcc1a5637ac6e5df29e2cfa32c761854cd3527b97564c929bcc29d26f1488e3559200b24f35acc1698b8b46f5d54b188203346d5e766348bab204631c464289e717265e74ba998a51f6e60ccc9393249edb0bbc7b6579da04631c45c989e5190a5d4cc5294b52f393b0e76189eb027a488c93d521593ca48549e289ed13de29c48fa9a7f13d1675e4e38dbb1bbe675c6c39516a78b4f144f650b58d561cf485a53c593ca3a6c4f49215229227942bf93c52a85648639e99213366450ccfe501385b2404a73cce7902f148f677d8ef90afa485a85bceff0d5e42da85fd0bf1f4548564f69215205248f44f59a2d13de0e2ca298e5302da500a91ec9ed205227ac91e838b2aa2270cad2523d93ca15fc91e92ef2a8548f64e189eb13ca40a42bf96e7280d550e4e186ab0e7a550c99d87130c724232d26c9eb027e6932b53d3b72e3948564f692152d4d42fe3c290bea42b27b44f59029242a0e2cb0995510d561cf44e18712a42b27b44f5840d13d22794355873d1016270c457857f242a48f288ad3dd222941a63e687c5114539c63a39400a02700ec8094ff9a2b646947fc573da21e5cf44f44f3398d25184c22973d1e655a6e634913718e230bc60e98412d355cf6a5a96992acd612ec258fa6ac13279cc6591f3239140a64f6841520525824cb9973d13de0e5c4f28e7133d215fc45788c510026a4ca73918902da66c2859d9730e7a3c5c9c290b2b51b31a45c9913718e231f46428c2f351a2792859ceed2165505e942948731615826b9e89ef1ce227944f696090c7a18e431d8415282e41a41cb94e723ee0a24cd883cb29f541a64f28e712e7a27bc4f696090c7218eca0b8c2f172618c460e98411bbe18f46b390291a4a31a489b8c71201a4c5cd1093231b8e457c8348c7d190a544497e931b1b0e47349c28711277632947d59a6f2da65a6c68d9629255652449809341261e479c7f7931931f6432c6eb97a31b720e2cbb781bb2cd941a630d89e52e7a27bc73889ed2c1218e431d94170afe18f4318902903725dd48e688af1fa24e143868711137627049dd853125863c8c83486dd22ca47dc87690f2a82f271c8e6560993ca39c4b0489c72482203440496aaac135cf4b0489ed13de0e5c24d90e505f20bdc9a993b720b247dc1e594faac132794b9e89ef0afe27b48148e711b8e457c39e861b2d3a4f0c7fe85032c120bbc17b82f91aaa361c9c2963b1bbe505cbb78db927a95826b04873d2786140cb4e861b1ffa2524814915f1b8e2794b9e89ef0afe27b473890bd25de0e2c6dc93852c7652144d68d872f6e2794738973d205227b4b048d871a4a31a45c9913718e231f4642900d262e688439e89491e3e186c85e92ef32325764bda89ef0afe5a744f39557183a2eac6179841327e47ac955932325fa4c6ca4893c30a064e14b1d9485134e0e2c6dc8ffd22be371c6b38fed194a377c39996ed234a346cb1497c0af6f434c6aa8ddf27a9505e0dd845f20b24d4abe0d7c1282d555e39e93c30a064e14b1d9556a17b1cf49e1850312923c7c30d965f217a1dec3c089112c765156a2a97b6a17b1cf49e18503129242f4b2f560993ca39c4b9e902913da15fcb4e873d2786140c6ef97751aaa58246dc861b1ffa457c6e393852c76361c9ea5557a74248bcb7193819fa263ba9eacd672e7a39c46348b93226e31c48069317344230bc4f28ca52c225c1497a99051376270460e931b234a610487f941727aa466285ed0e50f0226b4b1d9484ae6b15fcc0959e9938e67a2929cd25320a5de492999992ea652d4a7c5029ae7a39c4d3f89e4a19327b431d8639239a271cb535a7f93da5a9c4e3924110122034b5556a793d6102c4f7838b2ede06f40dd905924e259749db560993de127c0dc847f2ede463c4e39608ae7b39c474d89e4b1af5ed4c6b973cabf74694621560fafd65b8a9eacbab13ce4f5499a8bc1177e58dcb0798f2a47b58449e9923cae5f58a46ad51639292186c85259afa69666bad46d69b2a3a5d4cc459a8c9d2741bc7498fa69ce327b473889e70a0a1d0c4a497eb1fd65d348b14e719aae2e4c8068c69262e44dc65292f53442641498d90ff13d239c44f784832e5e27942bf95fb1b8e) (ReplayFast.packedGroup 6 0x4e14ba089e5082a05a4bd8927333d6544c2818fa2a28f27ac7e298291f4d67ae4f68425050e0a244f2872f0afe22bc7d599eb101a1aa496191471f426274d4991010c8e4eac38e819124314b264f2872f0afe22bc276914725923c74a895a5f93d663d4b0d84831aaa11ec87d94cf194a2e4c8069a1718d24c5c8af8db91ace27b460e841502d252ccbd8902d24e6371c6c3828934424c6c212843134be4e1c63e97bf33da504414d82992ca63454cc5931924a64c2a9c0d63b27023e8ab1ec9e50afe22bc29c91c72c7a3d24c0b50fb93d64e14ba089ed13ca186c4a4857f31ea3bb439e970521f6120c17796a52eea53fcb0d91ff25de5214c99982ea1f727b44f2857f270a2524776873d2e0a105430d90fb05f20bdc40793b7300e3c24786876d0ef662d4876914f2bf240a287dd8f513ca15fc9c289491dda1cf4b8290fb0c3627b4791863d279a3c7c3378f390e3a26ec4e090290e4a1f3c3e087d32cbe4bbcc5a92d72fd93c8e4f689e50afe4e144a48eed0e7a5c1420a98f5115e3c8c97788e121da47dc9e8914f29393c8ec7a89e50afe4e144a48eed0e7a5c1487d89ed082a186c457983d1e4640a41418373229e49b416696232a725efc9f998bf20d2520c4d68335324a467c880917d29764b0c9c88fa91f4e3d7ca1759338c7a62fac03c9ed082a1cf49c289491dda27942bf861b115e3c8c814914f300e45f47e98671006a4eecc9992c4b17f27b420a873d1292186c78f923127764b147d598bea1f727b487d90492c420be49db549dadc65efc814880d29393c8e4f2857f270a22bc29e872921aa522479196e31f4e2034b42562193da10544f288af234e126c1cb902921da14f4b10574193da5d044f489e71fc62794397913d0906586c97782ef29fe644c4f5574193ce3f8c4f5938513ca4e84c6897409fc727ac4f68fe325de0e5c7c098d713da69d47f1839725de60d27c0c9e909060bbcc89583593ce23344f2857513d61cfca4b983531a23e049c299150c3650d44a485052f9a4724c8c911f2a0e550c2eb9a8913321b5cc2d99a929d63e4cbdc5917a3063db27f1d8d713ca27b47f189e70aea2334c8a841502d25ca44f5874b322e65c48f9928d13da10544f294b320b54a36b0d848313d222bcbd89273251a063cce792c52db60104b5b56b1a0664664b5895daae2f27944f68fe313ce15d4466841502d25c5cb9489a111ba52cc7c1982926e5635ec6b89e905de120c4f589ed2c120a0cc2b92ef072e644ac2bc2ef09064314b84924d2be6692c46e90b4b227279c3a589e50aea23344a4905b3226615ac6bc9eb28574e14b07543793ce1d2c2ba88cd286e26b4c2b56b1ad6266dac03c7d30f92227a853d1e72c2b5e8ccdb5437859a0b3ca1b9614ac4327a493999cf21e55e7e40f96e2a6f363748e4969cac131cf44a49608b02b50a497d8f333029613ec27817aafff457c6dd55bfab7e4022d0fda1f20114e1e9c3990b02725ffa9c4c9e9090601d4d299389052e4de283cce631cb606e4113849f012641e2a55d4fd29565e7cc5256a5935a268486957bd9ace443cbde92212d495f4ebe98e8b04365882c34c8c730d13ca684f904a9e4b197c95b4f1b9e361f5c7928f28a607231498157bd9a4a5ef4b5290a728cd62f669298bd300d3f9e7f389e6af5747a4892516587260bdcc4d530da61a5c64c004e8d9d1a3e9a9fcda8b10f24c22b97cd252e5d407680e866eb03f1a6cc0f531daf464c74c7d90c12bb666dc4988dd49f9f66dc7e793f8a61750a4c7d91e7261640cac03d49f214e601ac78d8f1214e4592c72d16b31ca5eaa911c63d24454476b1d911caf6b5ed4a1598d6a6175e8ccdb95daaa1331a4a84530f85de53fa96cc2f725b15cee77d8efd2e753b6e7848f0f1db569861af821934c1488e4e19222a16f27bc77d90b6a4ff3bf4780927eab7f4034adf9136b43f4df4b019a1e9f9f375c7e759b79bae66dacc1cd1b330563ee6ef98faa3c7377c8f15801b0024c3a87fd0ff261d5a96b52930aaf7b6004985530db0024c32990d3212f79601ec039968a2cb601c6ae58f1b1e2357299ac21b0e295426a849334a02f1a5c80b54e5aa125392952d501254951d64d59474a3e339648f856d7adae279ac1ad83513cd4dfe728937e9de30d247785509a3ba542298dd90525ea4c6ab36c3133041432e4bc899512ed4d06af69628a6034edc7355491938e41cab14c8c52f42225ab69c17524ed54464f489e5115e20042bf8f23293156964e3929ca15f5e84b9a58058fa219bac25d84b13d1447688e8fa2b07760ecc025513af42544a9d2c9ed082a4edca734fe789fe3f9a952d2a525514c9ec589326a3bb477489b5193a3264e94857527b972649ec4f25929a87664a2a01c3c9078e4b2aa29c40d076205eacfec63d1e7149eecb8927aa287359c8879428ae2b4bb4219926d08aa49bac5bc94913de186c39e816d0c7a62dc9e187cf2e9541a64a489ef0c364e142bf96ab101a63bc83498b52cbd69bed379714ac1f1cf44f391f32c1d5396a3194e4a23b185488e525593de495492d58abb15627ba9f7daab27dd66ceac9903aa82f27bc4cf88dd130220148815255959e4952ce5d285339542fe83890bea9174034816948b26425ef4c828f8d3332505c74a5649ac9227baa8bd32119094b7e4f7898325bd6456c8a89e6a8eb)))) (q (q (ReplayFast.packedGroup 6 0x4fd48d65497aae269844f681bb037a4164bd85915aae206e44f598f513da291ca49930f1b8e0bbcd309a1718d231f465281bb037a4164bf0841502d24fd4af09915292e11448be80351b0e5c54bb4998b2f7e41ec12295a930663e94bf6949f30b9525e4f681bb037a4164bd8591593d655c40dc98f513da291ca49930f037606f482c9a612bc24fd4c1e97e105de4e144f2857f0d5a279c466873f31a25ec4bb49915292e52549b9845122fa5efc3c48fa927e6464c7d187c3311a3d3c95a882332d5524e4f5938513ca35549499571037227acc7a8b93201a6984d0b8c69262e32940dd81bd22be36e46b389ed183a5f849a7841502d2524c8168dc7211e4bd4c8296951dc645f401a8d873316611ccf6965326325c54b584ee3aae269844f681bb037a4164bd85a6193da55c40dd81bd20b227942bf873d0d5a5c1420a9271148e27ac4a4980713d20bbcd3098b7261e4bbc1d0845122fa47049db8035354a4b148148ee3286e10bc16692cb1de23f5a938c6ad08c2270c9e69270b00f25244f689e50afe1ab439e9705082a186c0de98f5270a62dc97783a1072e45f4c1e93b71f5200d4c03880d285e4eec0a0984eb16f27b44f28415037606f482c93532e1249c417b8f39316e40a2ab8d57121f627a4b5289eb13da69d41cb89e521861e049495a75a1f627a4241961b2ae2279435589c30e5e15fc9215571aae269d44f6974121f627a424182ef2d4a55c44f58ea12eea252430d90d32e961e04b0d83a323b21cf44f2857f02d2684c1f590592d464e243538639306e1c72d09d7412ae227b487d89e9090627acb528ea12c36329417794ff0c364bbc88f892921a6125cd30910f1aae26ec4e0976934263eec7bd51d992921cf430d89e50afe27b40b484152fc25cecc7f963b27761b7c9de8f352306476480158ff9292186c4f689e52e7663fa750c9ed0e7a186c4f2857f082a5f844f482ef09061aac4e18ea1277a460c8ec8f6d20f652c473787892b52436c229972927bd55c687d89e92d4a0bbc24189eb13da2794ab8966f0c625dd4a7f961b25de5212ab8d0fb13d25d04c2b89eaa90b1cf430d89491cde52143c08eecb26718f4936585793da1cf430d96a51292615c977839712361e04776993313da25241cb861b25de246c3c489e505de114cab899c5205164cebba948332665212c2bc9492d4a120c4f695f330ae4314b0d927f050623744e190b5277640a440f9588a1f7279445789eb13da4e1487d857f34be4bbc1d083a3072e62649d0872f259258f4b5295131f5614c440686a931de4b0c82c938f305e5c6c88f945b0db65c0c957871cac7b27acc4c93a12c7a4e1496489e50e5e27b4d2f839725de15fc8d6894b21f627b44f5938531324e84d2f83a313ca5da482c8fab2bba3e8a9fac9ed082a05a49fa551393d64e149d092c913ca1cbc2bf88af2a263e8c78891c7255a20c48a352938e5e15fcaee963b259946b64f5938f307a60bc7d38aa10c0e46b432a864925261b44369871cb13327b4d2f83a321f610540b4989905f2411c82c80352ed2063c9625899994a2e4c80690fb342e31a498b8c1d205a6884c8294cf263627b4bf09a5f072e371c1d192ef1a4a27acc7a915f1b72359c4f2989928c6443cb52977521a660a463e84971b0e504495589ed13d663d4bba8c7d34c2120c0b484152fc2533cd0b8c691e12527cb4c903b20f60914bdf976920b201d4192835b053e51da955d8b32ea64aacbde9653263263ec81995db336e5e8c8f39429317a4cac30d89492c0a541c8e5927aa8c732945c9900d21f6685c6349317183a40b4d109905299e4c6ca3189ed2fc2697c1cb8dc707464bbc4f598f513ca15fc9c2974122be36e46b38d5529f2355487d94cf17264034d0b8c69262e329460e902d34424c6c4f6816928c61054bf09a5f072e371c69289eb31ea5d048af8db91ace2794b56988b29363bec353902521fe635421284311b0e594c98c98fb2066576ccdb97a323ce4e1ca1458d59726307481689ed02d25f844f5915f1b72359cbb48d872ca64c64c7d90332bb666dcbd191e728524becb9e98471ad641e4cc598b918fa0a84a088d1531a9526e4f589e50afe4e14a4d89e513d64e1487d857f13da697c1d193ab02d210547d5917d006a063c962549baf423e8c27184f727d153e6c5991b933da3decb518d871df61a9cb29931931f640ccaed99b72f46479ca1491992ea6504463e89490c7241e4c1e988d239653e481256b1b1f65ac2a4fc9e531165ab45c98c1d205a5044887900d262e6884c82931b1a4a27acc7a915f1b72359cba992ab2f7a594c98c98fb2066576ccdb97a323ce50a4c5e949f2656519c9928d1529362eaa7bdcb93201a685c6349317183a40b4d10931b1ace67b4c82946313da5f841cb8dc72e8227ac8af8db9084a10c46c39653263263ec81995db336e5e8c8f39429233252acba9984128223dec63e8195093e435cd2381ef318a11ec1b696dead4727b40b484152ed21eac82c8fab1f46186c4a4873d0a064eec80e96a2a04b2e4c8069317205a6884c828d2513ca4664ccc94ab2ef2409468a9a6f17554e1ec2393870432460a9d5c9ed13ca5da43d590591f563e8c27184f727d1697e87d89ed34be0be417b971b23ee5ec482c81952755697e87d89eb34be63d495f849713da4e84b0d847b08ea) (q (ReplayFast.packedGroup 6 0x59d476184a92c9654ac8a98225042a54b2871c9ef0126127c87195a6b0bf270c765557593da43d44a4931f2aea27bcc2f89c7152e5ddc79689e7093e61dc97783a330c21eac82c972d1f564722c30da452202279c46685050e8627ac4c88949007a55ecae793f306126184b3096471fba587a796d31f2aea617c4e389ef082a553cc3b917d1e5a0c4c0dc9106b0ef617c4e39575082a4c7cd1383132af63cb41439376b0bf10544a4803d06c24c7cc2f957513de4c7caa79877082a0d84aa4857f32fe47c44f5958d04960e2c23e973eb0ef61dc4f7849f13de105418b8315231e55ec79697e6b0ef3c4c92197ef0d3e1a84bd089ef30ee3f248da849f21c6565ac2fc9e70e86162cc3985051f9e5084ba697cd2fc618f4350880d2942617caa99369231a6944c445575882a00f41b0931f0d46270cce289871016674c7b98ecb1cca55d410d90cf263e202c4e18f13062a0c34abd92d325aa565a867c9e70e863f3c8c695612f9a4f347d5917d34a2433a959d0592af555868c69560a1c70c2c8c74ecb8d463b2cce953cf850600f4ae782d7279e492a7fdc21b21ea279c3a18283007a573c16d957b047e4fccbe189eb082a0d849db91c12d86554c4a58fb334a23fecc7490e30efa4acc4239138aa5b10548b999cd32d95d5e2c5874305060d8435189c327c24584bab863d043600f4bd28edf2af546e6143828922fa4ddac93c03d2af608fc9db935330a245f298fd31f13d93f3e8e49872a63f27a4bba935d13d643d486a95a0aefb554ca9a977ca6831a7c3509340a63b4c74bd18dd3263e3f3abbec0792449504ea09957ab53b4edc76f5413847e4e92c44d53524495a468ad9691311161ae01e8ede9f6f279c7d3978f1f6e141cc354ec39d8627baab8d57113d95e7e4f68407084249a28d4c8c3235156864d089c32b425624781979ea5f7532c94451b3a3663c1c97d4e69919a39a2c07d80f282544464559110ab9327ac125841500e60c5cb9fd73f20b159664248d66b037102c14182411d1a0af48fe4e8d85ee0904d4d560f8f02583abc5c8c5129266b4cb199370c364e9cbd096e30aa25e2c7464ffbb07219cc7fd981aabcb1af4952558d93d611f4ac695e52cb158deba996372b9156664f782ef2ea65664d4e55c9aea652acae4977ca4eb03f493a52fb9ace35544f4942925f6649c8dc527580720b6493a5443a0b2489296cc28725b1442e88589e8a56f250c95b4f5b9ff2456c4d38f5ab00b1f4cc0257ddafba279a8d9cd551f1a519c6aa89e928524bec8d9915aa54727ac206813f2546510aa8bd137185e5474a8b58a390022282cb2c94932c95726ae498f2a98b2eac9be8c2f341a545ea8b94c531456136617999d309a5724a965a9db53a50ecc515a0792921e7c930861b0d2e1cf44d6974b23a647fc7ad877b0de61bb47d39019229624a4d03592393ce1e7c4a4960f119a141483799230fc1633ec67981f27ce45044cc990933513faeb54869731ba4504c84977b0c763facd438941353d6776c3a99dcb2af279c4669956a8a727b41c589ed081a514c8a658aba1aa40d2aa0c8c331d139c64558533107d3fa63a58fe8afbb5f747389540b25330bc89b937d23a22e54c948baab0db4e14ba754f3b2fa53ccc365071aaaa41c2ce3c7ab112d672e10199cab53b2ea48119a9d13cd674e4f7880b33a55d3ea54974eb313524c46287873312671c7904f1ba92623143c389e51e423c6c29797a0a4bf524c4f7899f13ca497cb059070aae30e2cb355493a92627bc4f289c32ae2590c355873d3156584431c863b211960566aa981513d142b64f79385215959e64f789c32cf155c6a4989ef338a2792a49c9e52926271c83989ed292655c420a97e131fe27a4177848313ca15fc25384a914e2271cd0b86ad037a06ec82c873d2ae64ef474c9916b42f63fc4f489ed292655c4d0b91492eea0bbc241964314e2271ca349109135a430c3c091d8b1ff27b4a499571342e05a4b21938531fd59be6b5986d23ce59bac7fc9c713ca490484098feaae327944f694930afe129c2548a71138e55c44f494912b4a40a420a9a732ae655c44f489ed29264524bba89e50afe29c4a349109135a5abaab9c73d13d20bbc24186ad31c25b149de9739006a4b140bd81cd350655ccd2956af93ca569481496430c36271c4a490c30f021f343e296ab1dda628479a96aeaae3524c4f295a5138e55c4b21566f9fde43f4a1297b31f9d55c64f2924112924e144068eed325d524ea4989ed2ae2102c1c589e52cde1ab40de81bb20b24ee42bf872f337559be4f6957113ca59bcbb75493aae2524cd3081bd03766512d30d4932ae227b41c5976f34c227a48fa82ef26b226b47509716a92727b4ab8840b07162794a4989e923ea41ac0de81bb316e41642bf873d24e141ae4f695710716524c4f482ef23ea11fcbb7906b30ae2374c89549393da55c41c589e5292606f40dd980720b2590cb848f38a92727b4ab8976f10160e2ca49964321da663ad30ce9b13c9524ece289e4aae355c44f2857f0d5a524c39792cca927524c4f482ef34c255c452381bd13da5f8420a8169322a45f401a998b34a607340e49362b22b55c4d3089ed037606f482c97b0a92755c44f598f534c227942bf89ed037606f482c8a47270a524c987991527424b24a4b92ef22fa3ea49c089e50e5e) (ReplayFast.packedGroup 6 0x105414192b50c7a4f8493652b5b31e279c87a969ca7c3691c16782cd06693b2e2c5874313d6264414186a31386202c7658e651f3a4f8446e99d326da1c4c10d872b0c7a561420a926d028260849f992b5125246a48745a7f93d6457c6dc8d671aaa3e3487f9653263263ec81995db336e5e8c8f39a7f2851663ecc78edb13de127cbe796bb3152463c79796fd32ba4edccc050c1b36e576c819d033138e4302cc7c9eb263e2644405998e9db73b6c205985f13ce6a5c01e9875138e61cc31e94c0b0eb4c7cbe7828310023b6cc2f89e730ea3e7cd4bc58b0e4e1a5cd4b585f9db6102c01e985f3532556c4e398730c7a5302aadd7cf263e6a64c3a8edb30be0a0c4008f9eb0eb61d42c588010d46270c4c394212ab56a6698f88013532271ccea8edb30be64ccc2f931f1db62004d4c89c733aa5f3c2058283094e12a41c58e652d7600f424f916526ea463c23883af33ca4bcc736952b1cd64c04112816b015a3fc2d4cd85f1db64c7c40097cf05063e7c76d97cf1ca65aec205931f10020a0c35189c3130e3b2c7b999d33532681410d95e92ae24f4c211842f30364edc9e6967126ea023496d8747221a520408080ff017654acb269666b0bf4c7c393985f13de3b6c1c5968a9db74c7c76d931f13d6505c8948a712f9e0a0caba961d129610a430d89ab2cae3b74b805575a63e27aca0b97cf2252271c5389575329627aca0b90f521aa264440082830b1e1644ad693971f5e1d9c84f9661111645c4d4a938b20ba4b6c980894b0e7a3c7a894d31f1db65f3c98f89eb282e5aec894995d22f944a6be7931f13d6505cb7e96bb05063b144c888012aea68a497993f3093e024c1b9937704be0d044319129058a4d0a76dc9e70b163b6c34b9475258e5be2be7d7cf13de592c1c5968ab26700f41c582173266624a7cfc9ef071668a4ab8982102da09049bb5933b2ba4f02b25d7cf13de43d44a49575263e27ac4c890d532fe4e14b2589c7007a1054c9997cf13de127c87a964b138e4c7c7cf96fb050e0a249ba9377231e0fd4cc056fba1ea4c7c4f596fb101a62aab7dd0f5263e5f3c4f7964b2df63e7c24f8415007a27ac9c290d513222524aba8f3f17561d0c4668f790c765fe4b3295a90a7621f49524f798a0a233420a89c11376271c4a48fa30a665a0c9528f792e1e18f493692c521e657c444493431f4e1fdcb0c570f929214144668f790e865c3c82a91b11f4e587c34891572b513cfe87a931f2f9e592cb7d8d87295e00f44f595753446345479f8ef9315564ce4f38743119a655cc9986312cca5f8ac99d9331fa23e8c8ba8fab237164ce31d9664a2eb279c28288cd0e86271c4a48fa30a664a947bc91750c7a49b496290f32be222247ee96189e7f30bc4f78f9f183a10544e089bb138e27ac9c2915f21aa26446dc8d25194a3e8cbb88533259e4a9479f873d326610544e389eb132227bc4a483971e2e3dd49dc905734324dfc8799403236a4fcc444887727625984a2f59339b8e57ec5ca8729115e5d148799932abf7687c6b38d5526426414b499779291643fcb29931931f640ccaed99b72f46479c8d994292bf63a527cfc9eb270a65fc31897e30f52140cc2486530e7a4152bf1c73d2fc55beeb2589c7263e27ac9c2997f21aa2644be789ef129255d440093030f0e2314b7e8fa31f5614cc9679a152df61eac14382891f3e431c9ba917d271e3df495f91172e255bee20a89eb13225bec45890f324d20e848e0564baf9e27bc98f957513d6592c24f90f5348e65fc7e787ab1f9246d419a8789325a27bc24f8289050e4dd48c783970e7a4194ad883f70c626602c96d8ab325a430a7e7d7cf13de4c7caba89eb093e43d4d238415007a4e14cbf899112923f3c98f89eb21ea69b440698aab4db4c7c4f5938532fe4354d3686970e7a558cb6293691f093f3e4f387431f9e1414c3994212fc614cc350880d294218f4952936924ba554ca9a82b1244a57c48e183592c8e587ab25c9eb270a65fc86a88012606231492e8fa30a664b3cb7d87ab25e15bee3c38415007a27ac4c8894927d60ac495293f32df6211c82e86112cc23c5c73757cfa63e1a8c4e1880b1cca674cbe7838b093e513abe7d31f31ea27aa7bac9ef072e3dd49a9531da852479c98e520f8e4e18c43a1858b352e483cbe751b3a8ce359c8d9525d9162400aabac9ed2aea4c7c141957b062649744f7964b0d5a127c8c7564ba4ba27bcb2589e70b161d0c98f9575050655ec18993f72f1a5d1410d94b7007a592c4f3978d333e0d8498f9575050655ec18a87432e8a086c94783132f865e94ae7925d13de5d64d1389c11376271c2c593f71f8223247fd81c11d86466c24c93cea96f127c9b094b72d855e36aba82832af64c7cbe183612f4a00f4ae7964b24ba27bcbac89c713ce1d0c1899a2727e627ac4c892ef2cc227044dd858b0612435416d84150c7a18ec9ee926d1fa20af4160978d1192412c79487851112503cc9e98e9294659548808340aeb3279c2c5874327ee3f044f590d513220c549f98415007a0d84a10871926d24f34bac872b2aa64a3ca9a817b1dbe3a2475d81411f663ffc84c983f1192412cc7490a0a4bb592c4f395752f8627ac35189c324ba3b14a5b9756ac9755d4141803d2b9e0b5c16a931f2af60c541848313047e0d84b5d8f1330be27bcaa78fc126ea))) (q (ReplayFast.packedGroup 6 0xb5416b915f1d12271c4e191a71b8e361cb29931931f640ccaed99b72f46479c8a18f8d2b322e5416299fd24d95dce4f683a323113a26b7e8fc106c2105401e873d0d2e4a749e693692a6a3b7c03c928f021a3a24bb99098afff4c7c87a861b284a27b414196fd082a00f439e86972ffe5514c9289c7152e4d6ca129925138e27b41418e970c7a5c241d083a3294d3a5ea1290f5263e5bf4c9289c113761cf44f682832ffe5514b5d8415007a1a5c79c97451d2e3c4c5ca8721254a56fc8be8fab315556fe68a9a23194a4c7c87a8c2f2b7e61ecc829693284a271c8d38dc713da361c30d8283082a1cf490f8c7d20ae692c9a497bf1fa669fca5790f5194a4d3cba992bf21925312d3fda7f2fee43249f6535b93d64d6c1c595e933ce4ee4d2593492f7e086c7e991af27e609049a98373011e5fdc9c985bd21c23e44a688fa70d761af4b59833aa367450c8d95925adfa27b420a803d324a27acba4863d29815d264f6992513d60e2ca1296fd007a105414197490e7a5ffcaa2861b0d2e446c90097451d2e0dccc4d97f71d9243d44a583f12fba54ec33b4ec9a9924c02bfbc9ed0716626c1b982832bd25fdcd259353084610bca008ec901fe0404a95964d2b8a599a952c72b0c361cf434b880130d2669c8d786bd0d763c7c80592a4b24b1a5cab189ed284a0a0cbff8415007a43547e899250c7a5b0c53890451cd55b0e31e89ed27720e841d194a6b24b5ffc39e997f2b614116162997f24ba0ac2aa2c6971386584c8a49545279a4112bffd42513da5aec1418415007a27a4ae7957b047e5ffca1289e92f8627acc9289c7234e65cac92c9e9253a4ca2bffd7ff138e3c4c31e93b924da0e8c8be82bd1f961144c924f13adfa509439e86972e8a3a5c789807900e65b0abffd29d265165f6cbe91e71fde4c74bff966ea84b27b4a1289eb081636ec692931f0d2e487c63e9a231a2a43d46178ca52dfa582460e94af007a57ec9bc907f1756687cc3d99052d265de49ad8d552f9e56946c38b952a2e522cba99467261a594c89294870c7a5302be7d4252dfa27ac4f6803d08165f3c31e94c0af9f5094afd869720fe27ac4f6838b0e7a3e6cbe7828705126762be7d0f50e7a1a5cafd907f1f365094b0493c30a0e27ac4f6838b2f9e6562a43c69720fe27b46c39149194a30bc9bc8bab343e61ecc8289491a4a1cf478f97450e56521c6b391b31eb635ac8f399d6a90f1cac30d873d0d2e603c3d591aea24b31f4c5c9125250a521c99351afa35e2004cd3905d0d765792c07c9490c361cf434b99a7301e61a64e098689f37270c7cd535b93d627b41c596fd007a102c39e869706c24d6c125847d2b925e5c143929f2f7e5bac9b78f131daa414405697452a0618f4ad29272abf750949ae89eaa84b50944f690f50e7a1a5cb7e9609315665fc406803d2bf6271cad293692d8a4974ac281d9240d57eeafd90f52c12649cad29328b24f649c87a931f13da4354b048697284a41fcb7e8415007a62ac39e97d732c63eaccbf95a11322252430d8f172a525df49db95b920b24b144e3923126d254549c795a32b09649e4f690f5263e5bf420a803d284a62ac40686970e7a5f5c2998fab20fe582486a95a11322252430d99270c7a4b1491893d305123a748be970b23ee3e9cb36877b2e964af29e9c361082a00f44a4935b2af64f4c9f9901eb24f43d434b907f2c1227b439e93c32e8a141c74e9926abf743d498f89ed21aa582434b942520fe5bf46c398ab082a00f49bc8bab101a1cf4beb853332c63eaca57997f2b4226448af89490c363494d118d15185e57ec4f6869720fe4354ad0839709364392afdcdc72bf618f49629231271e69f484d9058b4fb18f44f68415254a5c249369a7d303957ee4f696fd082a307439e8697194a3ce4ba28e972b622e5439589c12bf636e41c5945302d64edc82c82412f7e49a2a12d0f52c125094ad28f3921ea43544f6931f2b424b7cb7e8d8713d25e2c820803d06c2355cd118c2f194a3b34144952709065324b3a5425a65227a2bd9cfef2f6650948604ecd9b8e443c6b38c1d205e27b420a915f1292186c69286971a2a4d6c76693d31b726464c5891d120124f2cc8296932ef267b4b29931931f640ccaed99b72f46479c8a1919933324d3cb5696a5290541064f489ed2a525df414498f6aa77554ca9a953aaefb27b4a9483972dfa10547e086972efa55242bf9041042a3a5c9dc961d0952462ca01578ba5be43544a4861b0e7a1a5c8d7978b26062314cb1878713563c5caf68fa32f423c849d99a68b44b479c98c97a3218363ec86055b993da27bc1cb96fd1d3a670431e863b0c7247dc9ff94fe9d3b0a247898073062e4164b3a8e9d2b715d6e462880122b1410601e957b2b9e4104bad9a2535395df64f68415007a5df44e389c329ce504c0b680ad20860e5c4f7504393da105434b970923123ce474b9042aefb0d84b7e803d0e7a1a5c94e93690e325b14bbe96b8b0fb3a5c820531fa63e27b2bf7d7ef30fa4dd2be7c03302da614298fd31f2f9e3b6ccc78e6513de0e2cb454e6585061a8c4e18987101639947b999d32bd255c49e6849f22ca4edc3a38743012266348da82c126862272cc6d98d2419663ebe7931f331e279c76589ef093e4ad44e38a7130e6483c31e9864a56b4c7cbe78edb331e279c76589ef093e) (q (ReplayFast.packedGroup 6 0x4354a0493a322824b9ca60933d13ce45bc9b6956133ba502424f977b25de4a0cb3052e7938e5082b30c9eb13ce162c86a93a3228250844e09661111a2024973566193d61dbc4c896613086279c2c590d527464504a1089c124c222ac3a19979267e3d14b1691b528de18eca059745271e3d02a37c9e728de3e8cabb8fa70f12515c27c833510f644047fb9244aef74f4417c82f7276e10548a75421a8425deaa04c9eb29824cf44f3916f26da677486a849f13221dbc1779409138e39c2a04d9dd05de27aca60933d13ce45bc9b6956121aa127c4c8876f0e86162c9fb940921f24bbc1d083a31ce227048cb999128461c844f589910ede610c86a92611156162ccc8962d236a230c87489fb1e8220fc1a5924f1f16560aa11d62d2e8a46d431d93bb2aee1e24a2b9423061248fcb6591c0a1f30bbc24f90f9257a06fc0e092eb062668a4c058fa927fd465e177849f111a3f447d4919726ea4404883830b2b4d39c62c594212ef63f448a09991a59e664473859f5ae464204cfa59dda9824db44f5933d13ce162c86a99dcaac34db499e89e72292270c813880b2ac14db699e89e722de27a49b6838b08fa458417799c8a6db27a49b69774a80f501c0b68e52a2c30e2c3a191492aa245829b6c9eb21aa5304930933d13ce162c4e1898311ba50849b6908d2b123e7491c88c321ce43a449c9a033086498c9cd87652d063e527a0c6c90d8a4992973c9eb21aa49844f3858b0e864eec7d1974509fe1b1c36692e724c945bea60933d13ce45bc7a0955f300666e28b7d9b913d2127c0dc916eb3734cf44f387430b16655c28288cd29821e7c4f599b91322461c977913f20e9461e99e89e729824a0ccdc8f412abe4f42cdcc9e9267a5304cb299b92ee94cf6a60933d0c72461c35091410c761c3c388957d11563f4444c557da30e1a8cbba89e8a30f4cf4318863d230e55f4809933d2d7618e431d94c113d64ddc7e890e327464eec3c09576a6ef55f4b5d83730126127c4f4954f05de45f49bb9013093e4cf4318957d1f825aecaa7917d05de56ec1a383430c7a62a47978e732f8a41ec01b873d1db251342c593692eba039c91395cb0262060a8c3c2172fa1438ec54849f2a9e0bbc871917d2b7645248c3544d806e011c1b98093289a483411482252f76572c8bd9552aafb4cf431886390c7618f4a60957d07161034acb8fd12986271ca3f927305366082a61d33d0c7a18c4abe94c329821e7c87a8949267a18ecacb86392afa18c489991f9323e1e04a8288ab1fa2400c3859549270a404c97c840d071618f404997ef31fa110c823813328825f1493c99351d8e4144bd4912f1f66141caf88fb6b1fb53043cf95972afa63f41c5968aa3f353043cf98fd3005565eabe849f13d206e48b7557da67a18e431d9013298227acabe8fd10ede264497c938527764e8c73882ef0696565aabec9e92afa270cbba557d93d24cf431c863b2afa4234bba557d93d255f48a49774aafb53044f4879f2afa553c99e86390c76085cbba807d350a584c8fc9986a67b4cf44e1997f138e600a99ed33d0d721cf4ad8933d2982567486c85910d3e3f44bb887631d8a4cfa99ec73d2e8a1b3439e95b1267a65fcace90d907163d64b1282f905ee5e3ca6087631d8a4cfabc7d5ad1f5a66827acd5b12c265a2acbfd4c12b3a43d44f590d521b2404c39e997f152e3d62cbfc73d2b3a27accbf95b09eb3271c4f593a3228226443b788ab0126127c4a493851f463ea4a0585031eb25e3c9fd94bd2c4a67fabc7d78f271e41bc7d383730ef6564cbf4915d2b2e0b3416382f922fa68a286cd4c12b3a1e7cc7e9774ab3b127c4f482ef2b3a271c4e190d8ab3b1cf44f495b12c265dd29bbc9c326ed404ea6090132b39692e4f48801349668a433b90b130415676cf989e8a1634fcc7b399789d8b1adc3659744a027127c8098ec52ee9404e4f581b922dd4dde4e39376af2f4354a2c501b93d6103423e838b06c20a0c125901b2f2e404c858903f2b394dded1393772406097c18296809ca7394cca45227895210bc91358fdac2663f2a04c429072e64ac9759a289e4f279c27c8f2728115306a6089ef284a1a8c83f569f93da4d4c76093eaa84b5094a7889eaa84b53044f794252d3e59e298fc2c52686400a87ecf8d28ce50a4c5c91e71ad643f2a60c9ed284a5bf401e841505f20bdc9db94c1284a27b498f95a52c4a5ffc4e3968505f20bdc9db89ed2dfa00f439e8697284a58944f3997f26d24974ac281d9240d5306a6089eaad0b1a5cab1858b31ba567cc71531f93da5bf420a803d284a0be417b93b7263e43d430d96fd2ffe27b4a129625082a0be417b93b723ee60849f9894b05de00f439e899132fe62acb42853325524b14918938f303a4d4c9aa9058a63f53044f557b38afe22bc79c9a932e1147de4f691f724da0a248be50fda1fa5ecabffd42505de27a296fc9ed32564e941449374a84b509434b92df284a27b414190f5082a5ffc4f3931f138e631c87a97ff2856688ac63c9eb07164ee4b4e52dfa0fe4b7cc6389e8a63f5ffc4f39a2321ea1cf4b7e89ed0b16105401e8697279a50aca6089eab4473454d118ca5263e43d461797ff1752687cc3d99052d26279cc9c8d672dfa3074cce937d0b1650944f68283082a00f490f89e91aae5f0cbd395cf2af6443ccf689eb1b72) (ReplayFast.packedGroup 6 0x1f4241803d06c24754d3c8edf2f1140a6ce09028b1472314c515637985e3074cce937d18d25a6c89a96369cf301dc01e847503ae27e420c81791cf2069c7738fa504760ae2b28d38f28e63e9c30899a4a4b727bc40f86b524b54e5646693952ca14c6ed10931ab10327bc35589a11016270c92a509b882a426a753d34b103e4952755ceab1d4e077287ad0f53381575624495d534793ad610d87189d5f3abc75a595ba62e6884d47995b23a152a67d194a931013ad675a81dcadaf279cb6b85532e9d52260b49442b2c3426c82c598993864aea73cc217006e39e4a6e5a65806e6992aefc6310c7a577a9fac415007a05e2962c86f10e24c22958c07701f64ac2a21c217007a105484d953528864b12b1bcc1d2c6d612eb849640a97327e4b5a8419258968b64f59a2d3341683e23f9a0e9d673acca5c5643b382590a774d7831da25802d54d49313561e1c4f489e50afe2064354855724926aa47744f0d9e163c34c255405a80a50e2af0d4930f0e6704b2195e127ea6624cb0525f8afe2792ce0c9e50afe524cce089e924be524cce089e9100223144f289ed115e3a94a4489eb07165eca92fc9ef2aaa497aa44d493338227a44f2853d13221ca4a449510b38327942bf99c1138e666ca4989e526064d02ce0c9e5338267144f759c1b3362524a4989e50e5267044f299c52eee3b644f299c529264354b0599732dc63ebcc955777aeee27aace0d96333824a7431c89bb1e365e84c07592b93da64ac0e092de9db32794394999b1292524c3c38ed913ca1ca4ce2999b1292524c98188c50f0e27b4b9b89eb21aa57b478d9aab0faa62ecd2197292ee26854c5a86650cd65d1276cd963338218e43339a42a6834d0476c577793da0bbcbbb573793da0e2ca4988c52e6e6522d55daab13c965264f6954b05120e2ca49878713ca65249f795ccb3372794ccd929cadfb46d4c505405a92627944f38743280960c6a4989e513ce15ccc18599bb3362a5c4f287292dfa271c4f689eb0716679accdd6fd138e469ccb99492a3233c34785949313ca4644ccd5439a872524ab7ec9ef0d46270c76c89e4a3eb27b48fa89e90d2e5304b7e89e731ba4e8c4e399f4a74743d4b7e89e7274627acc55838b2aa25a72cfad9f530e562ae87a96fd2c114f0610b93c0adfb4e8cb7e89eb0716085cb0094c9278300f49e053a3a1ea47d4a6093a3315627a28fad1f5326e270c4e390f5335a58248b7838b2e3a5a1c0b6968ca2df53048b79937152e26ec4e099ad13ce4e4c30d873d0d2e6a944d691d31fd21bb4aa09264a3eb27ac1c591f4a4cb1b0c35f86c13382499446f93bab54b64dc4e396fd138600f420a90d32a4a05b4d5259adb26e2a5c4e189c722de1a5ca6099ad0716444c4d691d3340e1afccf359ad9b7266b4b5d99371386271ca9282832ee669241d084511f95692601e869734e66924cf095c71e7261f2cd6d9371386271c8b796fd2982681ccd6934f21a566b66c399ad1ace443ca60920b1a4a43d48b796fd183a40bc6528949325243bc98282ef326e2a5cd0398db1aae67b4b298c2f201261ecc82915f138644048cc83972286371cd125101a98245bcd0389c3138e0bbc87258db915662ac3b7899131b614cc406883f22024be4998593785de43d48b796fd0e7a1a5ca60993713ce162cb91924326d24f343958feb22de1a5c87a993713ce5c8c2c592430e561cf4b5493932982633cc914feb93d60e2c23e8feb25460d8481c554193ce55048745937a53a4ca2cd6d0f522de1cf434b94c1335a186cc9b9963334e3d0c4f6916f3272279cb5e96bb32c65e5ca60926113d60e2c31e8639228218ecaf6971d0d2e1cf4c1188a11156406a7a1c9e9115620047a18639277645043b19159108265e27a1c9e9100222ac37698690e7a1a5cba2872b0d761af47a1950120163c7abcbd16f0e7a1a5c30d99a70d7e5d12930c73d0d2e186ccd39963326e61a4cd6926121aa3ab4bcb99e322824eecad6940b202e1df44258ff4ad7b45bca60879f335a1cf4b5e994b0c7618e48dd95ed342a4bc4b70941f1376270445389430cc63d8aca5d6bd118a1e7ccd6873d0d2e5d14ca587210e5627048188a83128650b48188943150623143cf99ad0d2e4f14a059085349a266c4269594a78b2064462879f0d2e4f14af687e50c2a548aa16d6e1114e50b44fd899b349a583484285572d7e4f12a91d523218d5af6462879f0e7a1a5c54b858f0b2246ecb5e97450e563f0c4a78943278a229c3f288a1218e57b4427884d22454f16cd6873d0d2e50b44fd93c513361dfcd268f4ca06323143cf99ad0d2e507c7828f0d349a40c44cd90a3287a431c281877f2f9146ee462879f0e7a1a5c9dd877f218e46eccd386630cc242727e1c5910b1e2a5c462879f335a1a5ca0f8fc3349a1544378899b2e22428c983516f93da1a5c8b790f5267a279c2c5874329824fdc9b688ab28120e2c2069821280e45844e395b12e464f3438c9421210245048a885330d9a43ca8b0d33d13ce45bca0491613005501e24f91610e86162c9fb840d07160bbc23e94071e7a689c97595b12e4650848bc90812282661496783092b6960864f391610e86162c9fb840d071622ac464880105063a94a3f9a292772501c9e6894b30425d1479389bb13824fcc390910b0c22692aa04d36d267a279c2c594c113d6))))) (q (q (q (ReplayFast.packedGroup 6 0x55b4194832d008a4942781d86f13d20bbc88a84830d562794a49964324be270c7819077118a5bc4b8d88173552585c7d190d127e24482c37d86f1d362792c37d86f31ea27aac37d11530de4d92951c9eb08fe0e2c803816b2545445688a89eb2c86085cd14873d1f3568a631e86312fa1445688a986f34520e5c355873d13864cec4d09149082a629c20a89c3229253bcb7394e705120a1cc7b58a793d2202cc5399af1f56163cb739961309568a6d1489c32c265b9c39e86ab1342237430d9115042e61bc01e841502fa520c4a49230a22b68a439e89a12292524c8148283082a186ccb191a7222a3e6ac37c6ab0e7a584c4e193c6a127186c318873d129251ecb2d90931ffa192cc37522ba3ea06e4bf091d7245568a6d1495691e0647d44e1941b11ba584c8a4912b29263d9440f880b12d246ac4f4924313ce120c03e954f2ade6a1430d81411f5250ba7b2c6ab3452584cab489c320064d14a0d91f51e0644aca4981b92292490c10d8f650c3668a4b09941b2ad23c0c895949329923e244e19003248616ac9a29a47093e252486f87892fb23e64a6f57d9a486086c01e920700ee1cf4bec4f6593ce1d0c7b292051eae54349ca93c70c7a3eac3d594432e12112c8ed57d9a78e4f34a214f89b452584ca0d95691e0644aca4989c32006490c2d5821b268a23748a4892912563e24d149613283647d4ab48f032256524c0dc9149233a2604bec89e92a625ecc86282ef20f60e841d194651f62571c9c789e70e86655a7c4c977133a3e24be698e7299227a445588a520c25bdc7b58f6929123cc499d93cd082a18e4cb08f84b1cf16ac10d934500fa553c903803135095f364f387432f9944ae4a489c311ba205c981912b118a639cc3497f5200642e44f4897d12f224a492198eb265222a4a7555699386506cab495712926205c14191f50372270ca0d88dd2c2645242418ed3082a5dccaae8fb130623eac77c8f010d6a417c865924312fa086c8c28e8b207a0914c8d89e50e4a524cc348817138648e4b3f87b1117e418cca69a02b237646c81f917d32a960c6d149571292661a440b899f13ca270ca0d88dd2c2660c47569239116a48f4a2c95b320be22fc8659243242a4252c18d613138660c4ab884152292524cd1482830c7218ec9ee90beb063557478398310d66490cbc39a6aaad355a44f4555daae20a0c8a484152926205cd14899f13ca506c46e96132aba18e431d93dd2fe250e4d0490beaabb68a4b09941b2ae2524cc348817133e27944e188dd2aba55c420a91f5090606e47699493102e0a0c4f289c32c261ad435992172f4e60c47da8fa52b3654baaaed0cb2aba490cb08978712fa3da4d3592392cfe1ec43d688bf20c665344a08f251245682635a9a08b4d755c48fa9a292c26506c0dc84831da6524cc348817133e0a0c4f289c311ba69ac9a295c1117e65348759582b06347d4ab89a292c26506c0dc89c313ca524c40b92172f4e267c46e9831093e024c1b997d2aae30a0cab8979f22920a0c20a9027277155c68fa979f042e06e4ab8999503e245248f2807d0c7a684420a9a832f3249b2ab8c9c313d255a4a0d579f9386584cbcf544f83720b64169922aabff27ac87a847f03720e2cb218217081a3ba409f95ff345d4a8eb2182172545506eb21941b289e27ac1c581b908fe53248fa957120b2619c0f599f6aae327ac8a4944f2ae1506ea2789eb071645244f390c513d2270c9ab87ab2ae1513e24f89eb07164524a2782f705f24edabcfc6ab2be71cf43895a29b45245248d351f5a3ea6702d14da2920520e5c8a481b92be627a44e1880b2f3e506c4f394c92cd6543c82c566b8d560e5c8a49a29138640a40dc95f313d2202cbcf941b13ce5324b358faf274959ae1cb9149037257cc4f489c32e121cf4389858f2676578c7d6966b134266bab35c1b913d611fcb35816d20995e7e1cb9149037257cc3d487a721725e7c3d5970913d242e44e1873d0e26163c4d099aeaf3f45241cb87ab0f3e5e7cd149709205247d4c3c89c3037227ac23f95e91d1a59ac213816d245a67dc7d080712dba078ab8dd14902d247ead14c1b908560e5c8a495f313d268a4b8d8e5105ee62544f58397229206e4af998f513d15c6e8a48397085606e4af989e934524524b8d91fab4533a6c4f289c32992279c9ab87ab34513e5ec61863d28fd48b69168f969d1b0e5c8a4828705ee3a34af483c52659696617b9a58a37b27a442e91bcb3ef06d4cfb558b81fa562acd7c981335d3dde4f38505119a58643ea8f771fb93d963598f64a45745ac10b922b2c7d5b968b888af2e8d50164d690e5299245f2730c9490d5a3bb4bb7938513d5629e47298a6ae0f104cb83541581aa17649455183842e05a48c19414a2574e144e195552255397e72c8e5f1cc258fac18c9e50afe590cc189404a3c346748f05489a91200f4b7253f993ce2eaca5791dca52b4a544f452c5a58a4fe443a9a8aaf1301f41b09788ae4f27a481f9726a7f34b149fc534ba6964712767cecf201d5ece4f4848305de4a6a7dcc6ad259951564e389c328a950762179879084654ac10b92f3283a05dc4fc96df1f7151567288e5513de45f4bd8841527725974d14894b1cae3ebccd8904727a2597c872877b0c363bb44d6873d1e3e515276fd9632775507620a803d283948be95c922eb4f3) (ReplayFast.packedGroup 6 0x271c9d097a12b5a5b8c9ef8f47236a089c0228193318946fe8df931b34426414c1296ab02d249ba9d3c9e726ae162c3d498e2a4df5aac2bf89490c364eecb9d9640b04b30745d599c5172a5dfca728db91ace466487f9653183a524cce2931923ce50a4a798d77304a6114b97997b28fa30bca8d59bdaeea3552af5c8c5138e2004bf28787314258a4b2295eb104e66f2d33da6724de2794ce281b9129218c439e861b32e64e9c4f595ff2f0624cca36922f13d1699ece2926f13ca085c0dc8a7134ce55242c589e7247207cc0f4997313d63ba409f840d33f64144baf8fcca473671410b978532e627aad33d9c524de279410b9a67118a06e425384a9138e48e4d1d98a10f56475c20a98e52f0a65cc4f55a6783722004c089a6713d149becf4977513d14c666e389eb1b72457c98c50ad882a42b401e88c5100249bc93987ab20b25524c5188b126e165f6a14997d23ce62e49899285305a4c74cfd8db8a0ab14143a19054a37f30744e39023205a2eac5ca9241115e46fc84099009e0f67e4b4598ed05ee3eb4cd052a3842e27ac951968b05ee6682853cd671a4a46648d990ff214d3fe67fc8f072d2167168fa99c513d244f4ac859c5b38a47d4b4791c529821e7c9f2932913cd47168e299c529821e7c8fa8eef2d1e670477d8ef91dfa164431d850320224fa4ca889e7007e01f490351c586c26702cedceef2d1e676c89e8ea7238957cea3686ad2be5509e4f499f1207e509c7d051b5a36a233480259d1b3a25114a5c5131a86244c2af7c73d2bde3c7c9c08fa6abc33294ba959fb837267eab6ada4113cd45ce01e841522e65b547d255b7842e04c4adb5431a86216849475127a76e510a950d4cf2925643639f96452e89492639f8fec9eff27b44f5976f2d1a06ec7bf536ba6d627b286ed1f51f5627b42c588cd042e3dc47e890dd249257d47f288b124ba64340579a9326a745f49a94f71807a085c4f4972700fa0d84cf88f70a897127cb0d93d1208e05c40a4944b25414aeeb1d92bab37b26accde5353a8aa4d4aa47d3c12c0139be3088787125e39bc78b948ea15b590ca6795552159533eb2194cf20522794cf491a732e5533e4f288af2eb61eac4f699e9299e0e5c89392d102e666c2a67c9e533d2533c4f288af2eb61eaccf492b930a65782a13c1bd284e02b403a84831d9e3a7a853d653214d4c6698c9614a14f4c648535615ac2a48a2a3ec21702d200f420a947ca14f429c9144e639cc668aab93ce511cae5c9aac8d1f52d1e5642ce2d1f5338a27ba914d22931f6478a939d273138e671c9375291ab8e4a42b72d6e513d144561cb91152a6d5786af09028a80b44f488a9404a23b18c488e534ba27a4d2c4f7596194b66582a54d7a129514c0698089eca15b497c8565381ab5a4e02a24c38b222a51228e7d13d239d3c167828f0cab17562c4f255d5890657544f75a65b4ca2792d16da2d2c855396a72951cb51b6704d465053a0a63bba8e2d13d23895c1e2539706a4b73bbc92d52278452489abced9c12f393c3e7879266aa133bec77e8ef92dc54ac69589345042e54244f499f3007a1054a6e93712ba2695431892f1072e3ebc1438fa3346a1cf4b1d962ab4ab18c409c8415007a085c9db9a55030a53ec0d490591f425294283873d2a8557468289725050e41649db94fb0296574430e873d0d0a18c47fe562b8c2a58ac3288ffca5630e5c9a28217256254244f499f330f200f420a958b29ba4dc408080ff28864edc14382b127d65c9475e8ec11f4a04e49fa8ea91d6e3b9c8b690e507e20f32a84c21700fa5ae2bb2c4fd2ec95476617951d2a1148a69149032a9835304ce05229a4524454aed4ea79d4e27baaf1c9ef13861cf43559563216e578a730d1151cc144f64d089eeb2fb4454cbe531da22a4c7287ed11521f96626cc489eea0e341c44f7566fa22a59bac7dd11531f54c3e88a930eaeeb4454bba54ffa22a53fab45d1152d1551a688a9468b0074454c01568da22a5a329b0d11526c1677e88a99dea31f44548c752c1a22a4b02d38d11534e1698e88a9a62b3474454cd1576fa22a5dba9f2d3e513dd5556aaa89eea5cb4b944f759d9a22a6762aa3d1152a8d5cae88a972aa1a74454869565fa22a597acd8d1153361442688a9108af5b4454bd65097a22a425a97bd11525ed59d688a9674ac374454b0d554daa9a27baa92d1152a494f4688a93d0a1cb445487258f5903a27ba87ac8eb13dd53a640f89eea5d34454974525f901627ba8bfc8dd13dd676e4c189eea49b44549264f0f91da27ba833d11520cd69761d19a5ca26f44dc9be8b951756665c84854d5a76e5352785cf0b1e1e676a88ad11513d94a467d0929122fd5cc6b98803d3483571cd2051498afe2e5288ad1152292279c92f94e921ea63d44f454e993d6162c4e194e926c9497e87a89e931ea590a87ad14913ce43d44f2949324be270c40b88c9249622742ce913ca1eb445403e90f5090645244f3873f0d564a6c91189c31d6a0d841778e8f2a3e4f1cbf0986aa53745242c589e6a1eb63d487a96430d5645244f381bd03766624d1650f593d6590c88a90f528d93b3e767929a9d733ae41e65149a29261bc99489e8a29361bc4f491491e061aac88a81690afe270c03e94c905de120cc42836134b26a0c8be8fa12a4e4514b4b9903213611bc94a90513312)) (q (ReplayFast.packedGroup 6 0x4a043c4861b2f5a670a7a3d6431e8e279c8fa94cd310a51e27a3d37b13d227ac2c588cd2a96271c7a387a72209552ebb7954b037a06ec82c527dad2667cc68a547fa8fe51549db537b93d627b41c5937b026e092c205927d08fe5bacb21836126ba01f4a6699d9207e3944144803321560ae4aaf8ed52da940fe4f6935d13d60e2c9bd81370496102c93e847f2dd6590c1b0807d299a40fcd0d8ed72f1239540de92911d095e26b21836100fa27ac4f6838b26f604dc9ae99d9138e092c23f96eb0816533482c978900725e4c73d92e1251d67664f589ed07164dec09b824b2c860d8403e99d913d627b4726816d321d676681f99d92a4a686c1959a9aa6bb27ac177935d2c85533610b9642a9e753cca6689e89d0b3a144e392f6b50367cc8fe52f793da0e2c97b52e1a6e24b8492057ad87165eb4d4090e4b51f5604cf0508f98fa30bc8479a8f31f247427f0c40b1fc141b6777906d26e241c2836d06d2cc6440caaa8f0f24b64b94bd0882d2eb5581e09f95deb54f5324950547993d60e2ca3c9aa72c0d4bce9c293972239580680188092c815d964a49764af635ec41d082872c02200497994daaf6308ec1d082872f6209044f595eb26a15ec6bd897e1204204e47d28077007a085c4e399e910022314b6c9a3b1d4a481ca185351850e0e84bd85631ac62549c01989e900fa0d84c42935113ce141ca56858b23de085ca0a5631aa4e00cc4f4807d06c206f4b938a470d5a58c428281bb13d21cf403e8361148e398c17796092786577c09c8a332e6158c639e89e72c62085c945909723aa5c1407e9a9d2a4158c62bf8217251568b639e9527006627a403e8361037a06ec82c97270d5a085c94597052ab268b49d29972a833162ca0c53679f4a4d9cb1859b783ba291c0f352299ace611ec239428aaff3e34b3e56c7827e085cb63957ea77f085c47b88f929c25142759ceb3277d58e64319639207956f611d8fa4ad43120cb505719a1fe5c64b3e58f198d25ed284bc07d06c20352925d345115e481aa18d4312495665e8169997172951e6b21947913d5699ed33909726314cbe692932f31e253cc8f395bd245266dccde913aa6e3163c354873d278d3a164f393570f4e44129e8d3d105ee5324b67569fa482162cbea935734761eac01e969f1d0a4dc28dac1b9119a279c11391b5009253240499333a2fa512ace2c9c7248229c4d3399c50856543c0b490acabd74e149d095ad2bd566f6cde9332b38b271c4f59a6714e267144f393570f5668d4a1559c593d64e144e38a7134ce27ac92089e529924e9c10b950f338a18f431c863b20b23e12ce2c73d338a271c9208a710372699c4f589e529924e9c10b950f0126129c25496fd2a9256b430a950b0f56222c01e97212e56411c7d0919d2d824dfc9f994e121e25d1aa85d24113ca543ca64972113ca085ca878093299206e4a85972b1f420db4a65803d20b2481ca6e80ff143239e2b7ec9c72c823ea43d496fd2a155c860b6841520b248ccb9085072af14e9ea8793a12b5a4164d1a96e30c623be4b20562b8c621a9c39e962ab4cf67146528d87138e31a46e39a6729265dd44f48d55274e49045ca900d262e5d3c743910513ce2eaca5791dd26366884c8290a534ce5dd44f489c7274e524cba78e87220a279c538847f2d164d8417b92fb338a11fc0dc980d2482085c7749785274207acad698ed29f668ec82c95c72a7d4beed3399c514e25a2c17b847f26c2524c0dc89c72eea27a4ba78e87220a4e9c92082172f0a4edc0f594fb25f542964f58db922be4e84ad698ed1a2a429ca8e8169129218c430d973b2c8144169ab87a925754bee23f93611f42279c10b99fb2b8e4bec3d597f29d0f699cbba89e9138e4e9ca498a711f5e4e14acf8e86a5f711fc0dc8e5f301a67ec4f390511f42571c01792fb22093a1ece289eb08fe06e4c0689e7042e3ba409f840d2f0a45ac82881e903d6252439e861b1d0e141c02290a52ebd3a1ea7d8e86ae9f6714d33977513d2524c538974f270a27acd0792a2ae9f699ca498217274e5dd44f489c72e9e3bfc7d58ef90d52163cc769a3b200656dc82c8415007a5c94c12873f298e154c9e6938b1f0a54d48985825b4ce5dd44f493a7138e490465284a7095229c4c12574fb4ce5dd44f489c7274e490465284a7095229c4c129a672eea27a44e393a72482524c25384a92abe4d5c2c5974f2fd61eacd1d8169204200f491597250272075c23a99d12be96096ce28c69172a403498b8c1d205a4c6c6b397751aaa6884c828bab2926279ca57977f29ca466487f82170372361cc128ef31dea07dcc85978526296096ce28c69172a403498b8c1d205a4c6c6b397751aaa6884c828bab2926279ca57977f29ca466487f94c92546457c10b89e91b8e06e46c38d25304a11fcc06813f081a53647839a3731b243f298ad4291b72479c98a9318a1fb345487e53a7aeea27a44e38809101a4e9cd33977513d229c4cfc89eb03725894aa3880d1012127ca4984a70952271ccae91bf2abe4d5cba797eb0f5659147d693a120f26214a3e97e124023e8477b836d2fb6587420a803d1d7a3b828dfda67292652bcce2977513d229c4cfc81b92c4a551c40688091aaa329425384a91b0e271c6348bab2c064c5c8df9a670126524cbba89e914e267e44f58ac5101a2024b12849f0372) (q (ReplayFast.packedGroup 6 0x359c8fa8c692a323f1c7c6942929e65cf4bd58ca526553f064f694931f823d1c9c2873d0b164d5c3d491cd271a3f5483e4fc193ce5324b5d9a8f22fa69cad47d49323ea01f424194c9351d46ce79a938d185d450e4f689e909060bbc8a191b31f82662c6174fc1a3ea27a4bba8c7d18d2307481793171f8268045d49023333a6884c784fc1a92627a475791f51f8267c4177807d0906085c63490bb269e463c24b89e9183a40bca4995af06c23a8ccbd973123a22ea4cce8ca5295542eea4991f513d267c403e84831aae085c7c68d150f3e42ecb93803d06c23a8cb6a51b393da47d44f4977518fa355c60e8c69172a40b4a0891b3308227b44f482ef0906662ac20cc2f30825ae4b74969931823294af0983aad7330bca4989ed13d247d4bba8c7d18d230745ca91b305de01f42418d57042e56bc91096b91d460d24ccc8ba9194a54f4a19984d2c6e3cdccc15859a3ea31a460e902f262e2ea48119a21194a6412c78d41131e168068fa89e92eea31f4a4999f105de120c60e902f18d25324cf09a0132b66162757d1f500fa120c10b81391d5e4fd2cc5c169292627a403e803d33165f84d2951b3a3ea31a460e902f262e2e548169a21194a641279ad493042e186c39e89ed12923cd44a491f518d2307481793172926085c30d8f470e7a27b46b39385194a5cbc8119a21320a5b446aa91b318fa5d3c77f8f47270a27b477d8ef90b221ea4b7191b51f913bfeb1d96c51dfe18e4b9188e124d66234c9789e72efe05045ca94af29ca4664a1490211e3e456a8d9c9ed1e8e32949c2894923ea31a460e902f262e186ca498d6720465044d10990523665d4cc52944729ea5a64b9e98f328526304cce8415007a494c6178d1502d25cec7ef963b3466647a79ac9e91aae120cbba82ef22863cd44a491f518d2307481793170c363d1c7d7878111be5d2cc8c918f269e63846529199320a6884afb908e9e6b3cd477d8ef90b2218ec3d498490a065b8c01f901d02d210540be4f35a3ea120c6348c1d205e4c5c30d873d13da58ec79a91f518d2307481793170c363d1c77f863911c249ac0a096a1269e3294b91992f2332279c5d58b95320a52bc9904f359f4656b48f98ca50e324ca42d590031e6a1b7c4d6918f269e4664c829a212046665c5d556c5ac76085c39e89ed1fa23e8cad68fab23e65b14cb08f84ada33d1c9c289ed1292524c8fa82170c361cf4241807d05de67c4b688efb1df23ea42c8863b0f52558cc2485032dc65b5cb1986ad007e40740b494c90b52463c903817d22fa3e84b3a974b061e0f94c0c56d19e8e4e1439e963b239a18e4a778712a39b1cf48e68fa3265247cab97c9ed17562ea42c593570f561ea4b2298e32e465b144068f84a36732946928d6723ea46648d9942929e63454b97879f1e664d5cb68977f2c76574cc97520ba3ce345490598149fab27b4141863d0c7618e47e884151faa297498f4fd59faa68fa742c7c70fa23f22be8c7c90fa63f229ccd56b26f93cbea498f2f273157ceaf989e70e86162cbe8971f1d0a6682be8d5f313ce162c3a1949323ea683cbe899a1115642a2cd0d4f1292557cea4994c913da0e2c23f8f4729e2102caf999a1292653c4af988ab13da581c7ec8fa92c02163c7ec8fa9292653c49798f46b3434f049b295b7334204fc1df90591f5e0bdc96c92a70f122524498873d1dda5fb499d88e1323d393e12383cf077d3f66a4994c91fb227b4a4991f52c0e102c1c5847f00fa0bbc1b0824b064a1cf472781bb026e47b48aa83bf0e2e4a1cbe54fd9abe61e7ca7888ab13da581c23f8e4f1f5a06ec09b8fd92ff61c8c39899b526f64e2c46588c11e8e24f4455876f0b22223cc0b94e11f1e23d47c390a3219a4adabfdd49329e227b4b03873d1e8e1c5c2c8858f25e557cea4994c913da57cc82c840b07161cf4bfd95f313da524cb0394f129923d1c7278fa927424e14d2d57fbafa24f04cd08217027e47f4bfd82f71d325b64ae193f49c9f1cf44f69059071611fc7a38fa1208e3ebc12092a70f124e844a4861b2b5a5d2cb8f918eabe7524c68a908313da47d4b03987929e231a4af98bab2c064c5ca6494af194a0e2c7a3915f08fe359c6c38e4f1cae56dc0dd81372d1a4554254873d20e62e549fc9a21320a5a4cb1a949313da56dca788f470b22163c97956358e261c5cb1a86a92c8a1c8c39891ed200e3f246aa88cb3396601469297792752519cc5c9999300259dcb3798710406559c90491a50c0e183c49b99a4acef3eb44f68f471b8e59dc81a53a9826e395ca8e93a903125352c02c73d13da55ac30d9804b397672cbaa55f38b161d0caf995ab278e3d1c35486a730d956aea789492abe7162c8fa9493299227b423f8217027e1034af994932992162c3a197d10b1622ac85455f393d201f4cf895f305de0774cd0863d2b56090c73a8eb11d223e92be8c9ed081a47d409f9493042e0e2c23f93c12fa24fd4adb97fb276e05b49e69059208e5ccc35691fd1cfa3aca7a3d1f513d6590c7a39a0f13da0e2ca474f4793da27ac7a386313006590c4f3873d2992186c7fe86852cba53529bdd5d72c01600e3189803138e4dec4f492dd2c8a4d5ac01c9eb2ede06f4c0191651efd600e4f5976f037a06ec82c8f4730061cf4318840b071611fcb2189492cb6632c7bf8e5105ee090496c92a7280a) (ReplayFast.packedGroup 6 0x541c3bd9325236e4bbcb2f8f531751482e8fa8c6926d640bc98b9a213542329498d8d552a12186ca3481bb037a25244f68f4722be371c4e38d87241644445d597d520b234548538db9328a3e5a888d1f518d2580c98b8ca526366884d5095091e8e4e14a348a9713da457c4e3999d185e552c8cc971913da371ca498d671b0e36e4b2990a7263234548f3911128525dfca309845252610549af520b9aaa4664b8c91f5037231f46528d251e8e54248af8dc71ace361c9059469037606f44f689c720b251fa905cdb92ca6429c9059318a6d7186c39e9469152e06ec0de894913da524c60e8fb90c624164328867b28aa141c28298e113ce02bc9195509a8d2271ca49849b2a12279ca64936b13da0e5c87282f72be54dae4f694932a12279c24d9469138e0e5c87282f70c62270454b82ef13d23d1c78b94c912924e149b596f525821ab4c708fb91f521c1c391934d0c364e04af78ffd271e424c3b6877b0d063e1c3f6988ea583126ca8489e713da524ca3489c7072e439417b894929924dacb7a9469138e126c96089ed072e439417789e91e8e3c5c8768fc5292654244f394c905ee589454b936b270a51ec73093a131de5b8ab7ac6310e7a5bd2a3dd47b1f4d54264f68397093651a44e390e505de0bdc17c936b13d254247d155f393da56dcb674fa3afd63d1c9c28fa30e8651a454b8505119a27b44e3949323e639842a9924721b951a64a4949328d2085caf989ed2e3e10a430d83970e7a0a0c20a803d2c3a50044f38505208f19bc80e816902f95006af989ed2e3e10a41cb828328d25874a4995b71292085c132861b09361cf41b996bb2802411c1689897271a04e477d8676a8d31cf4b8f89ed0c3618c4a3495f3222a27a4ab597d11d0a19baa34d71f0e7a5524a348f3513d151a6b8f858b13ce0dcc2bf95f313da10a4132849b072e524c8fa848300fa0bbca3494b125da085c75590512e8639dc99b4eab9d563ae2b8fd5f3093627b41cb873d1e8e186c4a4971f2b5a4424b8f94931e8e18ec31c9183270a5b12884cef90e261ab4353910913d24e14b2096e302d25ceaad6c61b0e7a3d1c2c795ad27764e148c155ada926162c4f394c90b22085c7a38f1713da460c9c295ad2c763eb4935814120b24084b6c84152b0a4fd47fe91a302da06a48239366ae3f27b4af9839729263d1c318971f1df255242c892f313d258c4a3455f393da524c7a3861b2be618c49d08f0112923be4b8f95490b2256b4979878113d25d2c24182ef2c62463ab8fc6311df2252430d873d13da3d1cb8f963327d2140c7bb9640a7d33d1c9d097a1129218c430d873d13da19ec326984927d23dde979878113d25d2c24182ef231d3c2e4a489e70b1614147858f769e033c04af9910f1e8e57cc9d0873d1d0256b47d796d1351e27b2b68cf3513d13a06af986311e02186c39e8e812c65443e8db89e69d0319447fe4f01abe627b4ab589e91e02162c7404f01abe627b4ab589e91e8e4e844f38e812b5a3ebcd474e819e8e4e843188ef92f42252417784830c361cf44f6971f2c66463cba587810f9e3a0277ccef91e02163cb204f3593da55ac7a393a1270a458cad697d0abe757cc6dc8d871e6a594c88791831a4a57cc6dc8d871e6a594c8fa8c69183a40bc98b9493042e27b46b38f472da24e14652972f1aaa408cd10931b320a43fccf693b51aee35e4a309845082a21dcc5894ab333a4d7c617510fa21e3074817949323ea085c4f68d6718d256dc91082832a325324b5d8f2f33c245f48238c7d1f5e3a64d398d55271a30bcb349999183a40bc8fa8c69262e4c8c4f694932b6e3cbc63e94c92d7645f4141904733c23a649c68c2f32b659a497e9695194a3f548a4969ab33343fccf6999928c254f48e8941123ea5cf460e8ca52ea6660c8548f32aa33443ca8c8fc11aa95466887951913da1054a498d671e8e67b4a30984526be50aa854d72f333954665d494932a32279c2c588ab2151546668a90832a325a4a887cc1d205e47d46349317264627b4a498d671e8e27a46ab848300fa5dd4177910f18fa67b4b9383611d4656bccc59a8f1d1e54f41a58c2f17524bfc8e8995b333a3454a0897b525fa5a54cd995e0a5ff47d460e902f18d24c5c9918ba92046688497f98592d25460ea4991f513d267c4177807d090627b4b9383611d46662c74796092b8e58c474f535fa6be460a79acd871e6a479caf993189e6b3cd48a191b3271a59a28d9cf352286524c10b861b0e7a27b47a391b31a2a0a0cadb938d301646cc68a8f35228622ac2c590a8b017279ca6496bb33c2411c8be980b1f5e3a641548fd52a9215fc2c8858f2b5a5b64ac5963b27764e5c9358fa51ffa050477d551993da47d46348c1d205e4c5c9cc9a21194a6412b34d1f518d23074817931713da59a4a4995190b1647d46348c1d205e4c5c39e89ed194a6414d109137332e18f431d87192c760a0cadb8faf294d59a65d4939934423294c825519a3ea31a460e902f262e27b45d5939934423294c824efb83524fd27eac9ed29265324adb99e11f5e3f54b208efb1df25b8a8d9d1b31e6a450c30d873d129254642c5938d1faa59a2a8cd1431f8235547a393850e7a4e34a8c8b950afe4904be8880d27764f0aa8cd49313ce52bc5d591f52a324f64b749229194a54747c65519a926279ca578bab183a)))) (q (q (ReplayFast.packedGroup 6 0x44b44f694931e8e27a4adb938d1cd25324a15541198d25044af094ab1922324c9ec945d2ddd39a64f4949328d227b489691b71e8e6784a1551b7851a5152d23da47236e51a44f6912d2926279ca6493538506271cb5d9352b48f4e34896d12d1e8e524cd238e690c6251a44f6977513d24e149b58949138e1cf49d090c30ef63c2cb7191630a0657ba785c73d1e1647ccbd050c39e8e51a4a49912d152e54244f6977513d239a4d2389c113764dac4e390c30dba1b644cc9a4529924cccbb256e3a9924ccec42822726655d96bb28f4727421cf430d8631270a25248b186772dc6140c866880d31de57bc3f6886f271e64ea896d36b129251a44e38f470c3644b49c2878113d25d2c869512d9cd244b4a49974d13ce5324a34936b13da271cb0d8e692a123d1c8fa94932e9a5d94a348a97194a31a45d59603262e31f44e389ed26d65dbc6dc915f1b8e361c24189e91aaa4e149498b9527f2688498d9411320a429c7a3848313d24e148ce976527421cf4318879f2bae24f44558f510ede4e04ba296cd0c0e195c74950a79a2a429cba98c913166085c0b4841503a657f2b0dd61b310a45f2896c61b0e7a2524318867722c6140cb1d86512e895d364a485052e9a39a42c58f472742186c3a586310cf618c43a586510ca644b435494a89cd351a44e3950913da4dacbb78db912923d1c8af8dc72926085c6528e691a2a00f420a91832a1227b47348415292600f48fa95b71a2a51a44e38ca518d23074817931726d65dbc6dc89491e8e457c6e38d87226a5dd44f48d55270a4bbc7a389ed2eea27a49c28415292600f410b89490a0a1d0c82389ed2eea27a4a499469138e56dca6493d120b245f4b278fa91f45411e30d91f32776411a977c9e7175653249e8902325de0e848be9a2126364edc7d49885320a429c7ef8c2f2ea66674c1e963b29fa68cc9c09308a30731f430d873d23065ce428290470c7a18ec8e4817d1f463eac0c791f6ae731054a49803d23ea56dc6348c1d205e4c5c10b8d8713ce2eaca64902320b2688498d941128aa6414ae38fa1276e6214b9c9a7902fa5fcc6aa923131665d4c8534e69a92651a44e389ed042e4dac4a48f471cd25dd424f89e90ede579c7d4803102da65945d588cd0a0a4a0c3a19a7135464f2497786390c2e4074823841727b565964f695e702da524c0188fa928d2271c73499651e8e5dd44f49385042e4dac30d873d2c764664406904f1fa24eecd1991670282399cc285199a92651a44e3950913da32948fa8e69226a4dacbb7996518d23074817931720464c6cbba89e91aaa6884c8291992ea63d1c3b789c113765bfc46091b5185e6674a7e92c5202a6a2aaf3d1f5292651a44e389ed1cd26594a64977513d222ac7a3876f093e085c9b5917d25d2579cce7816b305604c4a7081eb336d65967a389ed2eea27a43b79385093e1e7ca3489c726d65dbc4a489e732ca233494196192faa69c49e4880d25de3d84bb193bb0f6a620a734d493042e39a44f394c9314a1cf4a3489bb2a12186c3cf936b129227b44e394931e8e47d424182ef332a434cb52911f2cea5d2c494892f12563ea43c0963b0dce47fc37d9854b14b355465291f518d2307481793171cd22eac8119a21320a31f4a08931b2926279ca579469138226eca84861b0f3e271c4f6936b2ede3d1c4f488ab23325d4cc528c91192652d4a23921b264a1c14d058b952f224064277914b12723d72bc8c9e90f3e4daca84894928d2271c7a397912a0e4e749779397111a43b47b75199a926532410b8db91ace361c8cc97192b6e105482c965328aa4c647d095c7276e479cb9c97f3308d39a6282873d28d22a5c30d9493042e25244f69183007a10547349047101a472288fc4832d4a586c977911ea6d74dac30d873d28d22a5c0dd89ed29263d1c8c196312e4e4e847dc86312b8e279c8f989490a0a5d3433d864d29514daea349493042e06ec0de8a4713da271c9b5807d2cbe68c41d0917d276e00c482c8361082a4704731973902fa69040c79608b4634dacb2f9469292627b40dd81bd138e4164a2a95f2acbf0bbca49807d28d22a5c35682170e7a06ec0de89ed2eca5c1482c965f0f1268c439e8f471f5264448f992f2b46345f4d18565f85de524c03e9469152e085ca84861b0e7a06f44a489ed138e3d1cb2f917d316a6444cab536ba8d22a5c9b5902d0e7a1ab4a7b920b269e45a4b82977ea41754247a3938528d22a5c9b5902d241620349dd8d5523ea31a4817931734426a84652931b0e7a27044dd81bb037a25244f689c71ace361c8cc971920b23fe48fa81bd037654244f6905929ee279ca348a9726d640b490596251aaa31a4817931734426a84652931b12923d1c8af8dc7138e524c6c3954b310a36e48be90a72cbe4e0c68a8789055659ca7fccff92852479ca3f8fef263153dea848f47270a51a454b936b205a482c40693bb112622346aa91f518d240bc98b9a21354206e463e9411194a4c6c30d873d138226ec0dd81bd1292271c6b38d870a0a5864a7b98c30cf61dec79591a52bb267b4ba991992852479c7f79945263140b639e9023205a2eac5ca999731a247247f6520ba6d654248fa81b90c361cf4a348a9718fa32940dd86ad129227b44e394931e8e31a4a08920b269e45a4ba998a52eca5c14a5a94472d3257645ca977f323a) (q (ReplayFast.packedGroup 6 0x463c63e53adb48e65cc7a35237a49a279c4f69a471e8e105491b8169275a27b491b8169082a691c7a3907320a665ca9d6d32913d265cc1cb842b275a414c856523793da48dcbba924d17564df46179169319a1cf42bf97050d4e691c4f49853215d6336c6689e4a46f49345d58ca526fa1cf48b48c2f246e279cd239a8d295e68348de8b95138e2a5cb8286ad0d521a9cd3189ed348e3d1c91a9972b4c742bc4f4524d8b164932d41c9e900fa0bbcd41524da49a00f410b9a470ab21d0cd3188c913da3d1ca6b924d348e15643a188c913da3d1c2829a45352265ccaac94c90b3e16841cb849b32c24924c08990ca9af535c4f488010a0a65cc9238fe5251201c49a2925d35264e92926d18f348e533c4f4848313ca27b47a393fd32e6556417786ad072e4932d31da4711923d1c28299730e96698c4f291911e9625243c389ab0c363c5cd3b5a63b48e698ca0680db13da3d1ccb983970e96329428280ad015e4f0cd23940d23ea62844008f70b14327b4d239559172a271ca0688c933e647d4c50959f34761ea495d821729125a6a9e1d961278627b47a39a4732e60e5c96899b0b4c7691c46489ed1e8e06e4cb98559281a127406d9811231e02b4d3189c73142567c3d496452c825c8c86e5a63a31e691c4f681b91e8e65cc24e9811072e698c83389e92d3e27b4a879058ad3f27b41cb93a52d3d6586318863d32c25c22c86da93113e5c24c86518f93da3d1cd239973072e06e44f294cf2ab2698c4f45a8393da691c4f49a8309060cbc8c759f3b3e653bed2399731e8d67ce8fa99f313d2120c4f68397082a53bccbb89c72966469ccd1902905e60bd403e95812d9d65decf989e9348e65dca999a46b2ef4ca4cbb54efb3e627a44f69a47037a06ec82c94ef26524e94a9954efb3e627a4a77940d348d4e964e394552749638631886ad31c21cf4ba2821b0e5e64429a1d19d231d67cecf99a46ad7727b44f391f503723d1cb5d9a4710024d0c745847f28da5b1cd078d5527165384a27917711ea23bcb2c9087108a543cac1544f93da10541419a4723ea11fc1c59a0f289e580c21496e533bd580ed2389ed13ce47d46348bab2c064c5c9cc9a21194a6414a57938d236e3d1c0dc946d10024d0c23f96c7271645dc42e8861261246f4a34885b29c223ec47a898b289e581c9df82172f0a683c90e92f524fa67b461784150506361c6e3986932fa54249e094732ca23ec4cfd8fe1340613c4c1353c1b48e32948fa8c1d2782546cc9091fc9d1727b44f3912d13da3a2c4f394c913da279c9a19a4710025aec8f4950f291a4c048f0972a9d17279c9a19a47100247d410b81b91e8e0b4c16c944f1d1646748c494e12f8e4604b1c5301a3ea06e48c089ed2d7645f49a1803d082a0a0c400821708524c048019a812db25594ade56e5a6023b04d4051bd985e32948fa8c692a3a52ac5ca999d20e63072b95c1b9299245f4b95518993da279c9a19189082a0a0cd2388011e8e47d48de96e5042e49d4bef94e122d66324cdb9a2f028249a48a796cd27e65072b72d4cf348d46f6d2389ed13ce4d0c8de91892dca49640f881f71cba15fc4f69343244e10541419a4710025c94ae28423200667a4d179056a4b3533cd2356e5a99e0b4c9a18415050620048fa803d042e5384b9291fd336e030405c93f32dca4964d4a51bd93da279c9a19189348e20047a391bd23ea489c20a828303722794c3c803d042e5384903835d25d20b4c8fe93f31da26a548b88f4524b2577c0f3956b2dbe3ef42119277118a5d6c3e498390f8e19cc33a8ff31eaa26ecbf252e993da279c9a181b924ea5aec141916b31925dccd1792e8a4b3050492c5343a44e0a0c8fa88b1115622bc9a197072f4a279416982d7289e5db401e821708ea664c92594e300ee0894cb68fa4a313691ca679a4710023d1c8de89ed13ce489c20a828330f200f48c489c714e249d4bef98c92eda07c48b5961d348e20047a397c70f62210c8ac561da3fa0ac49f98ed106ba57147a284232c3a400c93b98a323be25243e496b530725daa8c4c9ed13ce5aec8c494c922f946264f68283231227b44f396bb03724ba2c64d1f5037220044f394e123020a0c20a97df24ea29c410b803d30f2489c7a398c9336e110c098995d33c2654c9f9823b352a3e94431943eb2a7654c73696a71f4939b64f3828323fa39b4d4d822532e9538614184152fbe085c01e9879244e3d1c9c5807729c24e7c9f999e523fa39b4a95903d339a65babefd1f503723d1c23a81f7289e63249c594e1273e5f7a93ad227082a0a0c40091f503723d1c93a847503ee63249c594e1273e627a93ad275035e06ac16c8e5d1cb63964c3c88011e8e572c8b995c506de5f1c4319296b45f5aec8fa8217007a489c20a8283037245f4038995d0892513cd17995f03c60ac48fe81f703e2571476884232da668428dbc9ed23ea0e2cd0791b6ac834eecb20597793ce23242c599771fce205440c98e2ad4f50fc43197c6a36f27b48db96a6a3d3691ccb98f46aa1354248f4512da9924d4aa34cf8d2a1367cc68a589fa7e6627ad23da472a1227b4a34912d236e39a4d4789e705de524c03e8483138e1cf454b82171e8e0a0c20a938d06c23abc4f69469225a46dc7349a8f271a50ac7a34eaf9d5e694c4a4969d2f9a2334b078fb134ca5ebca4a4e69b48e) (ReplayFast.packedGroup 5 0x1c04400947334f61df4ca753fdb48e1ab40dc93fca107691ccb98f46abe73294af999f31a2a420c8fa8c69185e3f6c5d5937d34426414b49924d13da691c6c3932913d2355490e8f8d2cfa543cc1693852d763494a3398b929e6479c7f79a672be64ca44f4950f1e8e3ec478b92b8b4cf127cd3352b9b48e1e1c4a48f471356186c95c9a76aa1f57cc99489e9270a27b4a87841523d20e5cb2991f5042e11fc09f8e4f33f5594e6dc95f323ea67cc9948d55249a34546348c2f1fb62eac9be9a21320a3e348419693348e27a490e967d1b0e594cb5d91e9183a3d1c78b9a470f0e25247a3915f249a67cc68a8d2528ce27b48fa8d871356186c95c8e6f124e5c34496932f2612546a9c2da471e8e4e1476f90b2adb301dcb6c924b1139543eaf9932913d218c4a8790b3b48e3d1c4a490b2aa1f57cc4f68f47348e65cca87932913d220041cb8631118a53249e889c71df258ac9d396292f425f9477e9549256157ce8fa8c69185e3f6c5d5937d34426414af9973523ea27b42bf821733e634548419693249a691c7a38d871ee2487440088af248251544f681bd274a53baa2ad45506c203146aa8f0528a23e34abf97511b72594c89694c91a4a4e94a33942726315156b9a89ed348e15fc7b8880124825154cf999e92ee6571c457803d082a3d1cb9282b12d1247d44f699f3090601f474f81bd31c2449ab44cf052d1253244f694552ee6571cd2388c51f4247049a992331296141cc045427b17253cc8f34f7193da67ccd2391f513d23dc4241807d06c228a4b929a2d1d3d5cd68fa89ed348e1eac14382892e6a27a41b09426abe747d42bf9a4701f63dc4af987ab302557ce8fa80fb1ee2691c40089ed2be647d407d8f71348e15fc3979853259a1a9c85755f3abe6515492055f3abe647d407d8f7133d2691aaf9d1e913da0e5ca6495f2a49b691c7a391f518d249344f38bab246e30749a790232f3a27a44009411226a3294ba9999d2f3a27a495089ed249a279c91b941134ba691cbce89e92f626214d538fa0b33b30bccce94ab2dd25174a1d9211042e66fc5ca88af1e0a5264c79919d1cbd48464f28b9324225472a08d79d13d249345d59237183a408c8fa89ed082a691c7a38c7d194a5044bbf999d185e67a4a599972af3b49345d59237183a408c8fa979d185e66749d6924d175648dc60e979d185e66744f391f533e64ca42419023269e27b46348ed3194a52acb74943b2a7a4844122951d172667c4aa792b2a75b31f46529410af3b493465289ed02d2279c9948415348e5e749d6918f20a62004920518fa49a279c4f691f506c26214b939426af3b48dc9268c1d2f3a))) (q (ReplayFast.packedGroup 4 0x57cc92a5649abe6592285bd5f3216d59eeaf9967aaa9b57ccaa654edabe653b28e7d5f3239d4686af991a0a97f57cca5f58f5abe663d287ad5f321e953a6af994e8a11757cc845525fabe6497a8bfd5f322fd3bbeaf98eeeb48f53c4a4955f3abe6279cd23858b281957ce4f69a472be63d1c40094cf310a53248be956b28923d1caf992a113da55ac98154498372089ca248093338a512a7a3d2a113da691c7a389e909060bbca4895f32a4e27b2a48c9e5292253fccb952a1abe627b4950952713da57cc0b49558aa4f6214a939a82a5434a84af989ed348e6214a6495b72f623e82981da471e8e4c0ccb192f2aab32794af99a471e8e65ccaac91faabe757cc9879083254227a2987c9ed21062794d2384832ab24c3aaf9da4732e63d1a841d0832be6162cd41972713da691c0dd95c73459420e84195f313da691c9a289c7234e5ff4bf597a10f563eac9d25345abe6691c2ac9a47100257cc2c588c9113a22b49a299f313da46349fe986921061d0cb7995f30e8618c4d1c9055348e20042c588c9113a22b445298691e8e19f4341867f1ece69ec7c390e928e63efab79c217007a5bcc92596d927e601c4a21863d279a4edc8488faf1d8250647b58f672ece126c9a15419b48e50643a18f192c7551ced2398691002162c464889d34f6) (q (ReplayFast.packedGroup 3 0x52facedd08b2c0e27ac77799dab47b590c89e9863347a5b22cedd56333b5581eb0394f12c854d969b289eb310227a4845913d1dde4954a76967b13da5754cc599892c86422c89e8eef26ca27ac92a98f529d253b4c4089ed2cf627a4aea998b275e4e84aa6933522fe473c03e836131a65e84b21803f30916626cc489e6a6cb590c845913d1dde4d948369a4724be468487a9371275e57ccaf1506dac864d9483694f12c85634ec699206ac0f590c777925f13da581c84590b71df2558cb245643ac8659eca49506dabe641b2cedd5f333b56206af998809d4f57cc753534babe64d2a89ed5f322796626af99988a4ab) (ReplayFast.packedGroup 2 0x1dde422cab196432c0e27ac8458eef310244f492a94e926ca63d49dd99db042e1cf44f6934b1d4e52fc8ce911d30c618540a086e723fe3ff499c921327e96206ced908b2c0e27ac777913d310249544f494e931ea4eecd1e908b1dde558ad1ecea7347a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008008000088080000000000000000000048020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008008000088080000000000000000000048020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008008000088080000000000000000000048020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 90, 175, 183, 187, 207, 219, 231, 234] 0x48008008000088080000000000000000000048020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

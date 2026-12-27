import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1b62744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13683c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe3dc037e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x149e8c288)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc9d8c240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13466127c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xff5f725e)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1646c1580)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x125643274)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf0dda256)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1576a7290)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1736df2a0)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 4 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1388c0)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x14f69752c)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd1d9c244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1408d0)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x131832)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14e86c)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc2d7e23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12ce52278)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf95eb25a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15e6b5294)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144e82502)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110619430)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x117197) (leaf 0x17d6f32a6)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(bitC h 10 1 5 (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c678cb)) (.fork (leaf 0x1422744d895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13783e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe6dc6250)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14ce9228a)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcdd94242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x136e664ca)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1025fd260)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d8ea)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11d88a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x15aeae292)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdc5b124a)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)) (leaf 0xd219c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb5d64234)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12163b272)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xed5d3254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x15369f28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd55a3246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13be70280)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1328b4)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x16eed629e)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc658523e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x130e5a27a)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xfc5f13e0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12781e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x15587a)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 54 4 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1288a0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14be9028a)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcbd9031e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13f84e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1656c3584)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126e46274)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12c828)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x1596ab292)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12589a)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10ce12266)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x1766e55c8)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 5 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f637270)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14785e)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x123816)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13ae6e280)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x16c6d129c)) (leaf 0x7e0ec1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc4581300)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14b866)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe05b924c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x145e84506)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11161b434)) (leaf 0x1de37c6784f)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x1548f8)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b62f26e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe7dc8250)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14685c)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x122814)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x137e684ce)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1035ff260)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x168eca29a)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13c848)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf75e725a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15d6b3294)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x142e7e4fa)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x134838)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x17a6ed2a4)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xb7d68236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12363f272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeedd63aa)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1488e0)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x124818)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x109e0c264)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x150870)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13365f27c)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12f8ae)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd296)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe2dbe37a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x148e8a288)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1857032aa)) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba354668c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x116e2626c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe45c1380)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xcad8e240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x134e6227c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xffdf825e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x164ec2582)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125e44274)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf1ddc256)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x149862)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd9dac248)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x142854)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x133836)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x151872)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x15069928c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd259d338)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13a66d280)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x105603262)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x16b6cf29c)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc357f2fc)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12de54278)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12e8ac)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdfdb824c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x145683504)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110e1a432)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x17e6f52a6)) (leaf 0x1de33c5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 4 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xced96242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1376674cc)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x102dfe260)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1686c929a)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbfd782ee)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf5de4258)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14a8e4)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdcdb224a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x14267d4f8)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10e615266)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb6d66234)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12263d272)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee5d5254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd5da4346)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x141852)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16fed829e)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc758723e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfcdf23e2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe25bd24e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148689288)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2043e)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x184f022aa)) (leaf 0x1be36c4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 21 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c668cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11862926c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe65c5250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c69128a)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x121892)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13666527e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1308b0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x165ec4586)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf3de0258)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x159eac556)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdbdb024a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14167b4f4)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x176ee65ca)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb4d62234)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x15269d28e)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd45a1246)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b66f280)) (leaf 0x1181df))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x106e06262)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14f86e)) (leaf 0xf61ac1d82b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x11f80e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12fe5827a)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x160eba296)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe0dba24c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x146685508)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1816fb2a8)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11c63126e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x129822)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14ee9628c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd0d9a244)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x103e00260)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1696cb29a)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11e80c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12be50278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x15deb4294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12681c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144681286)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10fe18268)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x153876)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb8d6a236)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12b8a6)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1566a5290)) (leaf 0x2023e47a8b9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13de744e6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1726dd2a0)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfedf625e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14c868)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe35bf37c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x14968b288)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x11562326a)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x15687c)) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 4 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1368bc)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe45c124e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c516)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xca58d240)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1346614c0)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xff5f73ec)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x164ec2298)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf15db256)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x157ea8290)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd95ab248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11de34270)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd1d9c336)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x139e6c280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1318b2)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14e8ec)) (leaf 0xea1941a825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xc357f23c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12d653278)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12e82c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15e6b5568)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdf5b736c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x145683286)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110e1a268)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6)) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1422744d81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe6dc638a)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce92522)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xce595242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13766727e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1025fd3f8)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x167ec829a)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xbf57723a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12964b276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15b6af292)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdc5b1360)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14267d284)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10de14426)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 4 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x121e3c272)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeddd4254)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x153ea028e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd5da4246)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13be704de)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x16f6d729e)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc6d8623e)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13165b27a)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1616bb574)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12789e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x147e88288)) (leaf 0x1f63d4798b3))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2026a)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x1558fa)) (leaf 0x1ba36c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae15429843) (leaf 0x117e2826c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe5dc4250)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14be9051e)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x121812)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13f8ce)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x130830)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x165ec4298)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12c8a8)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xdb5af24a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ce12422)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x176ee62a2)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb4561234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11fe38270)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1478de)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x123896)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13ae6e4da)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x106605262)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x16ced229c)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc4d82302)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1606b9296)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe05b9370)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x146685286)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x111e1c268)) (leaf 0x1be33c4784f)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x180efa2a8)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 3 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2844e895) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11be3026e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xe7dc838e)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1468dc)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x122894)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13866927e)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x1035ff3fc)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x14224447889) (leaf 0x168eca592)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc157b2f4)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13c8c8)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf7de825a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15d6b3564)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1438d6)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x1348b8)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x17aeee2a4)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb8569236)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13a844)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12b826)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x155ea4290)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x124898)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1508f0)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfe5f525e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe35bf24e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x114e22442)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x185703604)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 47 3 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c678c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11762726c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x128820)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14b68f28a)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcb58f240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134e624c2)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1656c3298)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x126645274)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf25dd256)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12581a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1428d4)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10c611266)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1518f2)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11ee36270)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13a66d4d8)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x105e04262)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x16bed029c)) (leaf 0xda1ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc3d802fe)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d84a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfadee25c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15eeb656a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdfdb836e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145e84286)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11161b268)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x154878)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11ae2e26e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe75c738c)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xcf597242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x137e6827e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x102dfe3fa)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1686c9590)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc05792f0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a64d276)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12d8aa)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15ceb2294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdcdb2362)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x142e7e284)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x179eec2a4)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11b806)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xee5d53a8)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148860)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd65a5348)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1418d2)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1706d929e)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc758730c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x132e5e27c)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12f82e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x161ebc576)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe2dbe24e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148689510)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x184f02602)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 60 6 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xae15429813) (leaf 0x118e2a26c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c691520)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xcd593242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x136e6627e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x101dfc260)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14d86a)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdbdb035e)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x141e7c284)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10d613424)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb5563234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1398c2)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd4da2246)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b66f4dc)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x107607262)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14f8ee)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11f88e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13065927a)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfbdf03de)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x160eba572)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe0dba372)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144858)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x181efc2a8)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 50 4 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x138840)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1298a2)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14f69728c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd159b244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x140850)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x103e003fe)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1696cb594)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x11e88c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12c651278)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf8dea25a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15deb4566)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdedb624c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x144e82286)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110619268)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1538f6)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb956b236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x124e42274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf05d9256)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x156ea6290)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xd85a9248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13e675282)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x172ede2a0)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x120890)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x133e604be)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfedf63ea)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14c8e8)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe3dc024e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14968b514)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x115623444)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1568fc)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 22 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18042fd8d029b771cc43b34db9850e0c226dbc6970d3e1dca6d9c64f1b6536d6673863d1b67194c6814db1838233f26d7c48d0d6a11e26d6c75f09c61fe426e4dab814a029c6804da9865a0bfa6d3c219042e33f26d2c5f30ec1339e3b1863919ce18f26d1c215042633f26d0c1f103ee34026cfcc0d183935366a68a389b3b353451b4d9b9a9a28d26cccd4d1465365e6a68a309a6734cc4aa4d959a66254a6c9cd3312a13646699894e9b1f34cc4a64d319a62251a6c6cd311289362e69889429b1334c44a04d879a6224fa691cd231251361669189269b07348c4924d819a46248a6bfcd23124135f66a289189af734bc4614d799a5e23026bbcd2f117d35d669788bc9ae734ec4504d359a6a22426b8cd35111d34de69b88829a5734dc4404d3f90e634fc69588649adf34fc4304d6d8ce6204433b4d6b8e4a0f1c2904d698e6216643604d678eb6018413b80969acb06f416d4d638c521a743384d618ebe138c3f284e09abf1d7c17b8d5d890e13826adc76105e206d40f24d5989ca11fc2604d5788be11843b94c4d989a33f26aacd07077e187c1da4d5381361d6a6a8ca4b149a353e2cd81b70ec135365168d0b145d352e29885330a6a14dc6818d498c16183c3b94c398eb61d8401281ed1872026a6a3c17f03061d7c2488524986b1d6c04b8c3501393216020803a9a4f226444d8d218792013c3b14d23923a342448f4d319276124c49e4d2d92561e844964d2992ae349607280ed0eba12bc3af4d33929234444a54d439212241c3ce88dc990723c404588f29a8b351448188f111e634e46a28d3d1a5e240c64188b3118623546a28d2f1a76240c641890511d223ac46e88d11182350c4584d39918e1e6c4644c8391e623c44548793115535166a28c831a5e231469e88b71a72229c69a88971a6634946948d2d1a62348c6908c1b1832209a690cd211069348e69188429a6334c44264d2d9a5a216a694cd2910d53496692887a9a6734cc4444c839a5e34f469d8d351a6e236446d88c71192230c45988b5115222ac45188911106320c6958d2710c6219442f8853190a2142641c87310da21bc0488c829a8b34bc69e8d3b11da23bc46e8d4111aa230c45a8d43914222643c6889a9a8323744638797119134fe69f884f1a0a214269fcd2710a5320e219875a9a5f22e468788ba9a7b34ec69c88a49a7734ec69e8d2f1a56349c43a887710de218c432885f10a6320c4284d3d9a6e221269dcd35112534e669c8d371a66221a69ccd35112934de43e8d0d10fd34d64458d07111934ce6928d2f10f134966948d2510d134a66968d2910b134b66988d2d109534c66988d331832305c4124d339a4220ca698cd23108134be6928d2b10cd34966948d2510ad34a66968d29109134b66968d2f182e30544114d2f9a4220c2696cd23107d34ae6928d2710a934966948d25108d34a66948d2b182a304c4104d2b9a4220ba694cd231079349e69288451a4e34a46088c0f103934a6690882a9a4f348c41c4d259a4a349c6098c11103d349e690882c9a4b20ec691c757106d34863a988289a3f00243ed800a9a3b00243ec800a9a3700243eb800a9a3300243ea800a9a2f00243e7800a9a2b00243dd800a9a2700143c180069a2300143c080069a1f00143bf80069a1b00143be80069a1700043bd80029a1300043bc80029a0f00043bb80029a0b00043ba80029a071d643aa876e9a031d5c3a9876c99ff1d543ac876a99fb1d4c3ab876899f7002c3a8800899f31d340054cf78e7e002a67ac73d001533ce39d800a99e31abc0054cef8b5e001a676c5ad000d33ae2d5800699d316a40034ce78b4e001a672c5a5000d338e2d1800699c316840034cdf8b3e001a66ec59d000d336e2be800299b315ec0014cd78af2000a66ac5770015334e252800699a3128c0034ccf8942001a666c49f000d332e24e80069993126c0034cc78932001a662c497000d330e24a8006998311dc0014cbf88ea000a65ec473000532ee1fa800699730fcc0034cb787e2001a65ac3ef000d32ce1f6800699630fac0034caf87d2001a656c3e7000d32ae1f2800699530f8c0034ca78766000a652c3b10005328e1d7800299430eac0034c9f8752001a64ec3a7000d326e1d2800699330e8c0034c978742001a64ac39f000d324e1ce800699230e6c0034c8f8732001a646c36f0005322e1b6800299130dac0014c8786d2000a642c3670005320e1b280029903001c1b1800498ff001c1b0800498fb001c1af800498f7001c1ae800498f3001c1ad800498ef001c1ac800498eb000c1ab800098e7000c1aa800098e3000c1a9800098df000c1a8800098db000c1a7800098d7000c1a6800098d30d240044c6786760022632c3390011318e17c800898c30a040044c5f8372001262ec18b0001316e0c3800898b303640024c5781ae001262ac0d50009314e069800498a303440024c4f819e0012626c0c30001312e0608000989302fc0004c4780de0012622c06d0009310e0358004988301a40024c3f80ce001261ec065000930ee01c8000987300d40024c378066001261ac031000930ce0028021000d30c6002801f000d30be002801d000d30b6002801b000d30ae0028019000d30a60028017000d309e00080150005309600080130005308e000801100053086000800f0005307e000800d0005) (q (ReplayFast.packedGroup 6 0x148a794cd0b04163bc2793c2f70dda1d82792cea7072a1d6a775cdbd1dd6340a791c7230e3e1dca790c1a1063a0ab278fc6510c9a1dca78ec1a1061e0ab278dc3db1ba93c661bc85ce9e2f060c2b8875a9a7f046408b8cfc9afb0f6c2214c838ebe12447554d4181963aba697c2610caa1d8a69ec1eb0ec134ee14682e10559351668283709af3122429985269af7187c30d8cfe9a471d6c6a98791014134c6129824f0ee134ce54f8209154134b633a88130ce13c467888d2d1a6634c46c289391a4635ec6bc8d451a7634f46978919120e246c4638d411906232448484111135320e45088b5190623244638909120e22a4455808908561d6a641c8c31162230446b88e9190623fa6bccd7911a235f46a188e49af735f46a18d7b11d224046a2891a9a5b34a44b04f1192ea25cc78889631a5a2592788cd85126a36346ca8d379a52257a6c2cd851a6e34d44808f111af623aa69bc9171a6a23ec47888f3122a24243cf89069a6b3c4447388e51a823c566bb88cc9e2335dc6bc88d29aef35dc7888f151a6a34dc7898d3e9e2b349c44f4f119e0222ba789cf131e221d6c436839510dd3c4e3b08f131e221d6c437839310d93c4e3af886f005e21b2788c86d1d4e21ba787ca1f1a2a2882786ca591a26296a785ca671d7629a2784cf090eb62cac13e8b289e132ca47288b2a9e0f2e847568ba29c5738ac5ea831317a538ae71587669ae72ff468e8bfe9e0b301468f8c069af735e446b8d7b1e0234f44594d799af23c146938d729e0b3c044584f0393b2054c4ed4f019152398c4554eff920e242477ec46d08ce340a77dc04300753be61ba841e9def1d9c38786731deb16e47084e538c8e394a779cd0f1a013bc60d681c503193bbe1bd84c29ddb121c26f4eeb8b0e175a774c3c10a413b9e36d86ca9dcb2df41648b7e9dc70fe41ba83709dc318941de83b49dbf1d7c26e8ed91942340a76ec7631db6205431f4edb8c6e1d8a76cc75f1d56331426e4ed78ebe15ac2458eaa9dab2bbc5788e6f0cd21d8a769c7670e1e205438b4d658eca0bc46b24ed1897a1d72767c75b088e3ae4766c4531a053b2e6d58d010046021a753cea700561d7a764c2e3051e0ab2763c289055e3b1616182c51a013b0e03d807d19f93b0614f829d19f93afe3b081eb03de1e1c728875a9d7b18243098d029d771d942df81c90ec13ae63ad84471956110a75bc6390ec53ad6187828d06113ace09f8d009d6319943358d029d5f04bc3c481329d5b0b943b24eab89b21d7a71cc20d1c713aa634c86a30ee53a9e01683970ec1389e1968e269d4b11bc23887729bcf18cc6f34ea38b6e33fa750c6310b6e19ca74fc4010c6619ca715cbd317aa38ac39387629d3b36f468185810ba93a6e27087e309bd3a6632e86591a053a5e2a287729d2b163c71e8e938d9e1b543b94e9183d21d82747c991134d3a364ec814313b537362548dcc9d17115422b8e4a9d13161431f4e87813e1d6a742c6410ec537be1468dee9d0716643758df09c930a1c7244e818ad60f542868e189cff100431986789cfb1d7427284a908f612fa73dc48b0a45384e3958e129cf30edc6f54e598d16396273bc2cf0ee139d636288090d91357e17a8d5e9ce72ee468c8bba9cb71a2c72d4df3995e37ca738c5b30cf139be577825715e139b65be8b7f0db61b746814e6b81421d6a734cd030b0e1902733c56b0ade354a732c75b0f1e026a731c06307ba1d6a730cac315ad397e59b8d17167139565f18e549cbb0a341804e5b87fa16cc33c8e079032381a72cc4050e8a16cc33a4e579a362fba72acd1b17d9394e31486769ca31aa413c87609c9f0ff42104e4d895212346e94e4b8e5a1ca43b94e49861e0c1a721ce430891391e6748ced0b9939163ae84c7099612f2721c7e30895390671e86c10dae1cb43b94ccb8eba12f466584ba9c7f163c6748e3d8d86206c3634e3b87ee0ed271cc30f060538de3ae84e508f6130a71ac4e709c138ce27384eb0ee538be68c8e2e9c632df41638b7e9c5f0b7415f82eb05f538b63ae84c9099a12f2715cbd3063e2f52714c5f70fca17d2713c1010611389632d87729a372f9c68d8be89c4716dc31885810afd388624886c09c3f15ac70c4e159c2a1d6a70ec3450d1616cc7034e1b9b7e1c3a70cc7330922148a705c62f1c15385e2ff86df0ba1385622187f10889384e39787729c2314342858cfe9c1f100420f4e0d8b6637a2705c62d19fd382629688030a49381e1fe8e058d4a19d2701c4d90ffa136a700c5fd0bfe1dca6ffc41f0fe210726feccb91a0537ee3ae8df908fa11fc67f8d030b6e16042e74df98eba12ec3fe84b89bef164c2f64df585621f041594def8ece04046f74df399de340a6f8c7610bde20342f64db59b6a1d8a6f7c311060937b66df8d689bd718cc2868401076937a6314869d0cf5379e3188cfe9bcb1d846f187c503d1378e0f687609bc316c46efc5850b9d37760df81bb19f9376e3b08d031b7a16342fa4dd9855a0ad462a82c31a0136c60e18db09baf1d741bf84e90985375639a85229ba73424282847d08f1374639287109b9f05b408481669b9b1d7c24684d89b9709541288d009b5f12a46d74dc98e821c8c370874a9b8f347c3a186e70e5a1d3a6e2c7670e3e1ca46e04dc38be220242fa4dc18ece1c5c40c87129b7f1acc35a8cfe9b7b) (ReplayFast.packedGroup 6 0x3c2c53d4fe59fca36647f38a089fcb3f8c7f289f49fc73f847f189e09fc33f747f089ca9fbb3f747ef89b69fbb35fc7ee89a89e93342c3b085950bee17142bf4d7f9b0e35fc4c94d879a52361c4bf4c859a0e308c6d18c849a53363c694896a9ae739443554fdb9a0e01ec0208113007539e668383cd1cf135de2ba83e09b0b36146bb4f019b0a23dc7808fdb121d363e6c28d8f1ae623e27eccfd91e9140067ec90009ffb3ff4800503196f22e32817cb7b171540b65bc8b8aa0572d4c5b3502996a62d92813cb151a5540965768b02a0472bac581502195da2c0280fcaeb160140765618ad8a0372a6c5585019953a2ac280bca9d156540566c08a849a9b27f46a6501393fe3532808c9d713d5403e4ea89eaa01b275c4f6500b935e2702788cf11133d4026788899c9aef23dc6c74d859b0a35dc4674d859196238a801cbf32005360e5f890029b1b2fcc5fc4d9597e22fe2803d007130d34de80389849e23401c78889889b2336444b65007a00e34dc6ca8d8d1b06361449b50079b2225c2802cd9112dd400e5fa8d9e9caf2f9472b4f4997a23d22800cbcf1e913d1e5e68f469fff2f2c7a34fd9973e3f627fecb9d1fb13c4e5cd8f129ff72e647894d6f972e35ba7fccb951add3fde5ab8f099fea2d22695cb271a5535c65928d709cbf2c8c72f8f091661397e72f8b3e9feb3fcc7fa8b1d1e122cb27face5f16753fce5838ff195e63fbe56e8fed95923fae55c8fe995463cce5468d519e1629da6c0ca491b0136265238d889b1729146c54f0d9482364a785cd971e163c3451f8d51149d3c367868a5c9e173c2c5354d4d941e35326ceca0d1b39366e5058d9a9e1f281c6cc4d979fce365c7878a051e662852787cf0f14453f9e4f88fe593ba3f8e4e38fe193663f7e4d28fdd931e35fe4bd8d879a52259a6c7c90d1e0134a67ed8d291b1e361c497890b1afd34a669489589fb723d46b9c8cb11bd35d642f8d749e0b21746ba4d9f9b3e3c146b98c029e0b3c146054d9f9b3e3f6c6b98c009fb73c146044fd99fb22edc7838baa9fb339cc5e14f139e262ed47838ba89e2739cc5e04d6f9ade2ecc7838ba69adf39cc5df4d2b9a563c2459a4d2b9cbe2d0a6b8cd711e122cca6b8ce5f1681349e6938f09165d349e72f8b3c9b0336046938d5114ad349e7868a649b033c2c5394d899b1236046a88a549b033c345314d899e1629c26c5cd8b1b1235445294d899e1a29826c5cf0b14dd364e6c98d8b1aa229426c5cf0d14bd364e7858a6c9a9b35346c98f331439364e7878a2a9b3b36746c98f331435364e7878a289b37366c6c98f331431364e7878a269b3336646c98f33142d364e7878a249b2336446c98d831266362a6c8cd2912b93c067808d911b1236044984f019a52256a6bacd751e02349c6b88d2b1ade3c4a7ebcbad1e4e2eba728ce5104fa1d6a77cc16d02d605c477c875c989b1d943a382db01e23132796caef15e23b547964ee78b1e3b9a7eacd0b0b7616542bf4fd39a0e0ee41da4eed8ebe13947764fd19a0e00fc01d4ef19a163bc2777c75d09d23bba770cd071dc138e63b3820d061e38e43db83069dc734147714fcf9a0e017c01d4fcd9a16065c144818c9f97345c33086b09c8f341c020820f00753a0e74187609b9b37343af4e239a16388a71dcd071c7537ae6838dea9ab335643ae4d4782f6351a6d7cd091b5d3d166748ced1e8a391a77dc07f1a0e017410781071df53f2621087e9084d3f1e33987f50cf53f163d481669ccb39947434e4d8d6a3932714ce290ec13f0e68780709f8313743af4fbf89c61d7a7dec3050ecd3eee26f875e9f7313843af4fb789861d727dac21d0ec53ece685857e9f6317b43b04faf9a3a0d1a7d6c63f0ec53eae31d87629b8f1a8c6e34fa99a1606327d3ce630eb20f7a7d2c63d0ec53e8e68683ac9f43345c3584dc39b861d827cfc5f70ec13e762f887609f37086c3b14f99843e1d8a7cbc2210ec53e5611187629f27345c1414f919a22129a7c7cd070075346668c82fa9f1b343401b4f8b9a1211e27c4cd1503113e1e0f387609f0b0b6c3b24f83897e1d727c0c4c10eb93dfe25d875c9efb07bc3b04f7b83ca1d827bcc7130ecd3dde38b87669eeb1c3c3b34f738e321d9a7b8c7150ecd3dbe38887669edb02643ad4f6b812e1d6a7b4c3010ecd3d9e224875a9ecb341c1da4f63889a1d6a7b0c4430eb534e6222875a9e2b111c3ad4d1f9a3e0d2a7a2c80f0ba5360e6c18f451222350c4838909122611643ad88f311ee238478a88c70106232269ac8c7081e23227a2cf451a6a23cc4788d391a6a23c47a28f611e2a238c4658d751e02349c6b88d2b1e2635bc42e878510bd34e646e88e11a723c527b0c8c700f2232274ccaef1d322bc27afc687080a35b27aec1c5038e33f27adc0e90ebd3d66338880f0ced3d5e4c584ed13193d561488cfc9ea7347c19f834a9ea302743ad4f4f8ebe13946ae4f4d8ebe36b476c84e91a053d2e33086670ee53c4e78988709a6b34d447d4f499c562f6a7a3ce2b17b13d1669a88fc9a4f349c44e4f019e0222b27a1c4db0ebd3d0609887a302693cfe54f81f915413cf64ec853913b53cee577865515e13ce64ec853f13b53cde3458ea10ce616e467f4f359d7619ca799ca131e2e2842798c9e713b21ee44ed4f2f953e180c5504f2d8cc61dca795ce6300be))) (q (q (ReplayFast.packedGroup 6 0x362685b8d88a02b42dc80a4d379e0a34da6c8cf051b21401e78290069fd335d485b8f051fd22b7a6a8cf05216e35d46a84f0b9aea3c1485b8f0a9fbb3c146ba8fdc9fc33c146ba8fe09fdb35d485b8f051fd93cce6ba8f05216e3ccc55d4d299aea3c146944fe39aea3c147f189f29aff3c146ba8d7e9b0f3c146ba8d869b1f3c146ba8d8e9b0b3c146ba8d84a01740248054ffd9fae3ff27eccfd71fb140067eb90009e273f5c7894ffb9fae3fea815d0b9205540a685c90289ae344cc6b84d2ba2662c5c6955165a1722d3a8b1d0b916a145862c481a30ec545563b18cff22aa161475b515f81de03c467e515d8f5a3e12767c75b18f60e1c767515b8eb609dc7a88d5300ba009c67e515981c61d72863c595218d455e7d588051f494556311862519fd4476343911ca2a71d841c886eb1f6145464ec815113b5453e3b1804b063a3e6a7e2c16d1f89453639984910a55452e4848459120d3c063b18ac71cde3c027bfc55b1efd45260bd807702cd451e6ba8f051b0e3a3c6bf8f5712f1451634384030ce5450e0f981f50ee14506025804d1d6d44fe2dc913d8d0619ca86ac31d21a944ee79f8a93227329d453e4f1195522aac79f8a751b3144c629287ff0a4544de2d885b519fd40267829009226e25dc89a91311e2144de69b8f10a26b439c4b150b98eca2d141498b469e0b24ac065892c9faf3f5c3b24d759aea0e0c78250b7a16e42e43b1513396361a5458c51319b22401a83ed07d0ec544be20483d51ec944b6205838d20ad39263b383291c9144ae205838d1a8944a62c0858b1f65443e88786c8a24f10242058cfea0ff114c1be907f224b1f9c210512388aa115c3b951218eb611441e78f62a23f1d8c2c4911d878e3ada88dc7e91d0938ee1ea8e3aa233156c1c08dfea22f16643664ce58ba233942e75115870203843ae5113835e3ea264dcc9f1936107270ac75b07b63852701ce030ebd44463af84e5090e3d0a887cce30d814436191830b0611442e22e845b0ee544260718764a20f0e2c1c4875f02fe1d6a882c75f09ca12147df51038ebe13942428d60a16736f485951018e664192858d0b10bad43fe0ff8d00a1fb1d74272847f1ab21f847db4d39995a32dc69c50fb89ca340a87ccb87171238c45b48b70a1ef160c7d950d58096435287ac98b01ee2632879c9d90a86276a878c2e706323eba780cacf15c62be26a1c3d50a4536166c28d431e0143be53e8a92a1db262c27c898ca1d711fc874c55b1ad5439e4c580f313194396577825f15e1438e3af84870d9233447dc50e196ba2dc286fc75b00c23daa86ec5471a05436e6ca8d8299271d7c6418491192543664c584f71319435e4d889b8999f1d7c242852b199e3ee286ac0c90259434e1888308a1a33e9c6bb86aca19f27642a389da9d632bbc7588af0a19b32bc6548fa4a19732ec6598fa4a19303241594cb59d0a32d475b50c78b0a3eca862c1790302427a861c111022633f2860c105020e33f285ed0bd05c61d7285fc7611f3a201c6d250bd86fe1b8c84a50bb958e2b3a85cca3b034628f285bca3b0b1228f284fc2c1213d42d623d8f8a998f1cd41ed8f1b198e14a2649cc931f7142ae29890aaa167340c775858721631f842ea50af87221d6a832c53320c942b63ad817f1ed542ae29b8772a1532b9c57e4ca1994232547df50a795fa2c42852c1b11f51318e6318770a1471d846de8d030b1a3e7a850c0eb0ebd34be6978d00a13f0afc3b8509d8a6a340a84dc17b0eb5426625484ad19fd425e4dc89cca09341243b250958ba220142e9509387223a0a848c53507a614a2847c75b0d4e1d6c1ed83911ec1419e1be85d120ce327c3f38424a11b0eec7b2508b8f4a059a844c37f0ba23284768508786e63512842c4850a6614aa841ccd3199214aa840c5cf1936175a734c7631b6a36cc1e28e68a0ff0df42298424a0fb36cc68185871f5941ee0718764a0f31d6c22883d11ecd41de0758764a0eb0f5c7b250738d260e04838c3c70ab6107a837c0eb0ec941b617682dd1f0941ae24883db0e6e148a834c55720c5419e64f8c9b08414196244852aa0c712ac2a84cdb9b7a150466d5061879e1144227505f8ebe1bac641505d86ee351282dc4b3096233fa82cc0df19f93b7e7d88f9d19be3b7a82bc3791a894156145828919f9414e1e18451084541466818dbd0b1e3e7a827c3cf0a6a14b43fd8528a09b16147ea504b87963f4a824c7ab1f093d561478f54a08f032417481a11e421f441555045832a3ea2724ce490ecd410e0cc8fa8a083012c7da503f861e0c2266dce010a7636f266cccd919b61b0281ecafd15fe39bc5718ac5159d40ee0cc819b1b931d8c3418eb69acb0b843b282851ac934763448d1d0aba372281ccb5916e540de5ac8b6c9a4f2d2c58f8d26a06b2bd4584503395962b927efcacb15bd3f9e5528aba9e173c2c5474d9994f22a3a786ca7915293c3e7878f0c9b2f277c4f94fdd9fba27226c9c9b513913f964da89ce9aff35fc4d34feb92d2260a694cd2912f93fd64b4897c9fef3fcc5c08ff716d53fce7848ff716dd3c267848ff31fea2d32784cf0916b53fce7f88d271fe62c827f8cfef1fe22c2a7f7cfed1fde2bda7f6cfe91fda2b827f4cfe91fd62b327f4cf331fd22af2799cd511e662a9a6a8cf0b1aa22a42785cf0b1fca364c6cb8a429e17) (ReplayFast.packedGroup 6 0x100c8e0527b8d0639c293cc48d1bd93f061c584e91f8149ae93587629b6f139c2758db6a4ef344c681527585e20af2939c0770eb549c609e8132a4df315415a526da3de1074915922902cd49ae8d18db4a4d33c5c6415267871a48fa738c69d1ce149960a0813b0ee135562838d549a7b1d847be87871a79498e282850719fd498678b8166a4bf2a7c75e8aa0a4bb11fc29984e51f21496e78b85671b9d469e13691a6a4b3123c7c5508ba136422a829d23d0fba414a92bc5870cbe3eb27e5c4651f95495623184691cd9401e5019229140140ae815900724a62602803d0071331494e4c5898d12f21ec44bb5251956e2ad410886210ec532fe5be918d16fd329e6538cbf19fd493e3d9812aa49b3c9c17886c8a49716e48434c3da35232126f7cdef0ecd3d961de8f64988734047598049188b31146218c3d1f8546b66bd91aca49316146bd8fb2a48f1ccc2819065213a14aa922c75f072248fa921d1f31d4f2be457d8f3b15b63f7a712c6571c493c967928ea70eb54906108861d0ec548fe3af856b190548f61e18451084938563ad86a71c2948ee4ec814d13b548e6190812ca01b1d9c1888fbca023404480689d913b627443dc89c4a46f1a0c30e867c99631084658841ea46b04548a44dcd8ebe1bac6e64d8b8ece3dbc4018f72a2c72a7c3088aa0a04f409c8b14d2b9a56458a814cd2b2051366e6cd8d8a9a6f34dc4cc502ba00e266a8b1d163205536068b18b629cbf397c57a8b0e9fe3349c85b8d751e0a3fc26c4cd89216e360454352339b122a0a8b2cd891501397e72f91649ae32c4c6b852319cde1d8c75884f509e63cb2917cf270ec948b604183ff0eb548ae041840f0eb548a60bb85610eb946563b186830b0a16dc8408e889bcb37948ca5051a0a21d82913ce750ec21b2436286ef1a9e07928bdc767021645ea912c16d2182059a8decf5d19fa3d548de52239ca209dc90a875aa0eb18541df9074a0831d8c18e9040a4431acc2c88e22a25b12b48964ecf98f23b3a863c5b1218d413630d904ca43f0a240d99042990b307c6425113838a444a90ec1c105364112771c38d1dc5486e3159074a31b0b4c8c65219851e082c0cc8ef0a2af455c3b1515da2ba1d92878c26721e135966b287649fd740147f54deb877a0f646f552178416093290ac68707fa19da909cf7124230d143b2520f8eb601547a8520d8e623dca905c75b1d0e1e647b652098e4a3dc282dd05b0aa13da63b383411ed1481e7608fa8a40b10142b3850920d1444e14d9112a4072c446b85201a21e340a8ffc4e91f7547f624090b4a3f704240b68130a3f30a5414b8cfca3ef01fc0408cfca1cf409c8144d7fa3d647943b84d879b0e35fc74790e712ed3c9679283930ebd30fe34386769cd71d6c7a887871cd530f661e8c3f026147d657c91f3a2ca2c3472f4f358d063cd28f8c0af08b21d6a623c23915b5310e6218c47026131166208c45026147be21187dd084943ee27490faa3db242448380af22961d6a853d0a71ae1479654f91e5154147ae5508a9f040647a67978760a3cf2a7c3e48aa0a3cb180c1038760a06b40d469351e3846a2b6a8f0c621041a1d8a751c5b91d453ef63b38f690f9a3ef27cec7610d4a0e447ce51df81d61d7a8eec75b0d4a3d828edc5290fee149a8ecc75b02f63d428e3c401077614048e351d781ba038467e51d5a13e02e405e8ec4a3a7271479e89cd13c53dfe3ae83811efd4746352875aa30b101c8c251cf9ac61fcc6f451cd8cf61fcc338511d8e4a4472759c13d1d65472e18a83089bab0f642868dd4a393189c3158cfea38f18ac1ec8f64a38b27644ed8f390a921dca798c9e91e6227144e651c38ba233946508d02a3831a0c30e913f1d4233fa8dfc20d065a3ad27acc6290d423d62748c7611a7a1f0c7484e439c861d6a8dec1ad0416410a8ddc55b235d44f630e913ca3730e3c8dbc4ad236b0dd46a251b39ca21a9461a51b1a1e6433c68151af8d160e0421051ad8d0e19ca771c4ad1dc546ae03f91aa9cef2df45bf8ee51ced46ae02e8f8ea35301cc03a8cfca31b0b4468086db2319469e1328770a34b458c5b04f978f7a3e5a8d1c3c31a0546863b1819f1f29467e7b587951ed946760de8760a33709243e182469f2b1d8c7ca878b1f31466636587f90d89465e17182aca32b3a446f18f271a9e1b028c9cd0d04b634028c8c0251d0d3a263b186831d11463e062812ca31b3434681518b8b2e3eca8c4c69d1d05461e0ba812ca30b1a2c3395183818a0ab28c0ce631d0d45fe3758d68a2fb33fc6df85970b6e3eca7c4c0a91f1133ae3b08f2f155142062eb908119d6340a83ac40920e945ee3998f74a2f31d6c05280571ea136a63b381151b5145de4c5898d01f203ec6804ecd88a23b328bac5b30d1619d2629c12d18a604c28b9c0a901561dc2822c20b036641128b8c05f1c8d39763b3830f1cb93c960178f250ec145be1708f20a2db03843ae4e1b8ece1ccc70d4f9b824e048c1564fb58ec63ed47cd514f8ec6012c8a7831d1f6b1f2c7da516b8ec608348b4c3151f69459e6888d02a23f1d8c392911ea26f458489b8fb2a2371d8c88d8faa9fe744cc85c8d75216e3c147f95027a266409a693d0b92266349a7fccfd71ff13c2678290b9226635d485b8f0916e5397e8998e5ea00b3c148024f0fa16e3c3a6c5d0b71b15)) (q (ReplayFast.packedGroup 6 0x39bc56250db9cae395486d53099b4e3bc2945cb6916e24a2a7ffcfff1ca94c1e3438615260b0ff43508678a60718543509214a603164c7144fef86420ab26c3cef51a6a361a7f8d2511a6a3bd47f84d27a4a234d477a90071a4e42dc6ba8f051fde2c228a3cef51a6a451a7f9cef51a6a49448038ff29adf494477a8d35200e3f5c78290b9226642dc6ba8ff71add3c269288ef51a6a401c7844fe7a4a23f9a80ed251203939869288e609fd3494469a8ef5200e3fa2785cd351dea3c2a7eecd351dea3f727f0cd351dea3f827f6d2511dea34d48038fec9a5334d46944fe39a6a3bd47f14d859a6a3612747cef51d1d402e77a900aa0133bd480489af1385395e6a28e569cab351472a52ffa4a22afa97ecef513594bee77a89aaa5f34944560509d8a664272799c0551ed9319e06483110559318e1588c63055a319c1584d519dea494469a8d511fce4bb479952f79d1a271297ac1490ee14bce062929c9a3f09d468f52f187aa4b6a95cceb9257148263b3861d24114bbe064929ca5db2a248f38a8a9a8b2f7439c8bde9e63274c79851e188461f7c213517182a20534680500d821240327d0c7630c2a1a1c7d24ef59342042c4d14ee7953e182455052e7856a1e8c15852df9d663d026f7cf25071e3a42917c0451e8144b689687670eca48bc1968dee9c4746945ba52db8b7616f467f4def8ece0d046f74ce98db60b84674512d8eca3374676912d25b61a2c71185b71c2144b66708cdd225a4b7c917810325ce068418e82e11dce031477a86db056a0a341478f730e821d0c7d08ec322e2457a7d0cce11f421d6c77d915e9deb3bd42e185cb2332163c3b08cdd245e338489692df25ce164490c8ee7037a353c2c591e11ee6031c17084910a1a384492690991a8a083c6264ef5a332337467692e70b161a2c1c08ef50bb13e8636786d507fa3e8496cd1230ab246ba69dc17b23ee059a8f0c10323c13b9e6708cdd225a4b7c97381a1063a0b847738761037a34ec15582ad1ee61b6c14791990b161244708924d25ba4b6462652eb84de4992773c6eb1dce0aaa974c1a11a7541660739058a5cf038c3ae52e59b32365e6cb8f0ea5c706849714fdb80be083c7ed4db79b6e3eda971c30f056933be67e8ec31b4e3f3a970c4030d1616e433a512d8eca44b428587651bce33b49708ceea373100c2de91b8a5c318743b1921922be3bec96e875aa25b038c3ae4cef8ec21bac2c785bd071e36926a2c403225635143ad8f2500c209dc1258de319de372a711c5d70baa1f84071875c99db337c67691989f4333b436a8e9322461a0434d8fa099d30c3c0d0828d0569417675d905c99df18240fb92da99c333846779198a59f09a49674d8f9b1e34d646388c91a6a020c3ad4cdd99ba33a48cc4ebf8d4a17e2671d165152d432617190c8a3c30d048df522f8922443c375922f23c24664671876702121d943b3828d068240327b0c28d20193eae6d0814722853b6e3b18edb10263eaa671cce119be33742c58d4f0a16140c708810b19c634143b2876109223d843b0876501c61d7490c80ef23ee4b743ad4f61a5b606f4170831d22ba3d5477d8043041e3e3c3ad8e6300a615ac893838d1c123d8475f8da1029a3d12671c7630c3a4b7a7a2c0c7025d363e6c78d85229623ca96dc3770b721a2c2ea4fb39eaa45728f0c491221e1bac36d922f23c21d943b0850b0a063ecc30e8de70ec6341490c92db0eba3d1477d92dd0eb53d168af87649f671d943b08fb301e2038c3ae8f4505c245747aa8ce319d233bc7118e110b7244b43ad868b1df63a127a2c76501c61d740788ced19c633a47118e110b7244b41bc875b1e8a1754756868322ba1d8c77d8f54a3c31d943b3828d19d233bc085834123c24b7c1878fbca5bf1d8c3418e84a3c31d9c14691e106223da60858f68a5bb16e489652db863a0b8c06492a31eaa0aca96ccefb0eb53ece3b28ced19c633a475d81bd1f66384434583770ba94b5e3b282e1051a457296acd2100963eaa969c6c710161b22835c56b20d54b468b081a122394b3e3b181a1229d459e12d866522cd3766680819f1bb14b36201905ca597366c4f189f6a593082c67e52c784861f2c12252c1a5823dd2962cf0123e5447688e8762a5871d8c1e392c29b37401c6cd4ff1a00e3fc2787d0071e1d36768038d9ca027401c8094d4da00e35326a8d0071aa13c2e8038f0a9e67401c79952c38ec61c9475b52c190023dca95fc3fd0d1619f28b3d1671a014af610592bb834e3ea295cc7610d4a3b7a95bc56b09220f3c89852b59a9e06b48a952b38eb601848ec52b186520cdc7bb52af9d5a0b8c67283810eb94ab66f38d0923794aae33a92a9903219e272dc6a51cb54a9e3498381083d4a963b387250c323de26e8c7670c3a3742856c75b005242b2951c0c902d64304021812ca543043c10c805d1fa14a7e06382c50565425679d8adaa1af279c7988f3d21ad3bae6de8eeb06fe425294ec31d02594a6e1498764a3ff1d7c1c591fea533038c3b25297931613ec4c6508fa11e15ac3ad5295861a3eba949c5bd071e3ec2948c2b716d14a3e3509282a51b15ac248852ea5172e145aa9036a5132df45bf86dd197d4a1e54f8aa11a6643fa942cfbf1f723c947938f7aa507449c67f85b90cf14a0678b8dd49f033edc3f08f80a4ff31ec63f907ca4fb) (ReplayFast.packedGroup 6 0x4fca9fac48321693cce7998b7ca7e7031c75753f1851a3e12863c6b3218d3dbe7b8881b1edd4fbe4f18d9ca4ef150c93b9170a76f45949db52d389124b4a9f6c37d08a610829f5c0b11a014f866c793e0a7d3433c8a8918c9e4f3c9c3b253e7955a4be29f2cac51fbd4d5646e875b11e24d548a593e39b2e3cf497b4fdda5ee3f7479e8d96a7c33fac9c45267a4ce1d7a9efc3410c3a1d9a85fd0bf0ec14f763af849119264f5629193d50a554f6e3b08a891e5e4d129ecc7330ebe124470c914d19264f5665693d4a4d74a1c687925ea237446c93553d78ec22a2c79f9390a237161c88d53d58d92443c8418d02a3bb038c3ae50afa15e47728e8c07723a14b0e34992c29b1b36348014dc98b0a37229e9c0571d0d4f461968da70611423e9158077211d42fe6de90bea6a74d4c48450938ec21a9c849523f87223ae2646cc89191a48fa992cc7926494f3e57c8d70a79b4c2c6b853cba70233fa879d0f31dfd4ae63b0875f0eb615a435292b8a79348cc54b5399a732497a85fc38b1b494efe2428533277d4c267609308a1471d846de90a3071642fa9e3c7ef0a593a964848ea5120d389e18a820d1c4d3f8e545876114fe3f8c5498a751e7e4e128e8d22b23a14cc61fe9330a78b398c70c51d1a3a219e26c4c75b00e636229e1c491221d36566ca8d82a783121c36152f18eb64bc48ee4eb7877a3ada9dfc52d0fde42129deca7d23a7474c6cd53bb89de13c43b953b99b0a3fd29dbca97276b2ab497e53b3862a012c0984e158eb60e442b58e14a7632d7c5b88b891ff63f646c6900326d63fe47188b82a75f29d47f15243a066490a6c4c05d1d0d3e360128f8c987b2ba457e4fe39e1a4e1497f8f2f151636627a3cb831e8d4bde4d88fe11b2e4bdc7f14fab9f5605148a152f598fa31dc9354f0393b2276c78192f49c7731cc6358e3aa547309460f92a29847308c6128c3ca49316dc63a9248a35b31ac8d652578ec61a3c92b5013a02636226a6cd4d1b1140568099014a03b353480a4d8d9cae36326cace571b294be697c901ca75b4be456a52fda5f22b4a69bcd3725f940ae81592fc9b3b27ec6ce52fb932e4bea677d0c319dd329e8af8764a50b3584942531f90024c7a780c5b323094176201905ca73b4e743b152af85c24aba949d2930ec144de6398c75226d4de630f9378a5234a445b4531187764c42966c5b925993f2e3488fcaa54301cc95052bd83224af28fec4a923f9487e105921ea6174c2c7804c8b9916329a77ec2cb059a36aa843c385210d49fe20e927f1df94c5e98b8b7ea75706947d44f0f80b63daa9abc05126ad3f8e7f18f0ea75301247e15373a6e62df2799c6d316fd47c63ad91f11e654e9e2b384fd0aa1429e57490a6a64b1d6c63d9324a74b3c947b553a38802100c67f4fbd861e3ef27f2c601071617e2747ce8f1fc9436e7fd8ff921b54e867fd8f46a2631cdc1ed856b092244c297fcaab25fd4e7e53e93909f3b36f47ce4e55921202c44834f479fb23fe472b8f471b1a3954801537584ee4dd28d6cc7123594e761e2866b22ad4e6e2c385fb0ba94d4e48380b326a53d0e5be8b7f0dba3bfa827d04f20ca340a648c7eb1af1327664e8c911e854e666889286a7074e0c3ad4ef396fa2dfc73682d305a23bca9cbceff1e153b3e7678d0299f333c467c842f1ae54e566c08b74a72716548a94ceb8da2448a64bcc97083d463636e918ca3cf4bfc8f38ceaa7232a4c9c2538f95de2bc412c825d0ee140368068766a71b02ec8ea538b93f23672948d29105764b9a8b3c25f22cd4e264ca92faa70f43648d8537584324dd29bcc3bf26f14e1655492fea70706146b35381879a3f4a9bfc10d021e33f29bec6831f8d46b620091aca6f72b3c57153798a0244ba9bbc66b25114dd602e8242a6e74d3c5bf53719d1e26ea6c9ce8f1b254dbe54f8aa122c618343b9536d95de2bc48729166a6d73d1c72a52e5a5ca3f9a9b4ca7f1525459e3359166a6cf2b8c9b2caa925fe2b3a9b1ca9f03fe2a82788cf1125fd438e64990e2a6c31d840d481f11bc54d7e9938d1323614d766898efea6b72b8c8fa4d9b93ee366a9acce8f137627329abc03d1f1d4d5646e875b11e2452c7ee5353816a1dc29a8c31b0ee148060d68fa8a1c7438c900534f85a20b4c6804fc19f821d7a985cad115c63a9c9858af8a6134c2467e534d9e4a348a9a5cda721a5492e1c2924aa3070c448c153499cc63d42825d04b19fd3c2e7858d511fce4d1e79f8a74a68b36647f353438b0a462a9a0c17304da3eba99fccb521f54cf627f850119fd467e8cf875aa677327420e4e3b9c2238ea693cd271fda2b6c79d9034a2f704248bd4dcd8ebe0e446e650c5a18a4b9a99cceed1a053f261bd84531f9143de2c590f69f17122c7c54f4d9e9e1d7c68183871e994cde24392d38dba4b4a99acea90cf14cce3ae84e906f63b42998c6a50cf1325e64b8422a1b73f647a390daa65f4394680932d95de096c5784f1195161d8453f8a931e214cae65a8dbca3272bbc57890e523263ac2994c3bd1c754c9e4ec917113b54c967668ecf070e1fb47b153239a1e340a865cce72196340a990c69322a94c7e282850722a94c767858fe6a6372bbc12c8af0a633324420e53178da61b643b9531588060ddc20f53138c8a3e82988c5011c754c3e36d8d02a61b185434e8678a617)))) (q (q (q (ReplayFast.packedGroup 6 0x4a4a80cc20d19fa34fca1d5017a02e40649768a96a0b71a2c20287451d423a7c82d4fb18ec21a942ca92db1f6149163759244a87309dc03081ad28713fd66c78ff499f717fc2fe8cfb1d2e336a840ccbb210147268e49486a7274e4c3b0549f93024e228f7c687080247baa4ec1c11f5133463af85651c69418e2b39062998b33146688e749c9f3b34727549b9cb623ca742c7630c2a3a12a4cc76706520a1c71c530d8d0e4c32a4bc9d113cd525672a935ea4bb121492e54938ec22a2479793909c931d9c1068e489afb1d6c2b58d7ca4f748ac30a927aa6474a5c9914ec19d82389a7cbc763041a0c547cb54918d0e0f1c214548f877644baa46c6850cfe38caa45ce6f0ec5522613a8770a3970ca48e554878d1639c2a42c69d1cb1520e7ad91f6a90315347c8547f8cea205c3395271818e49c2a3ed3c105694ae63b0875f07224ae26efc6931bbd44de3598595226d51ee19083111edd3ef67de8766a6bb0c3c6dc50eda3da43b49ae9176a41b36fc9064e058b663812a3cce551de54eae0c993aaa577064c95d4c9f80964bcc8de544d9e4e513278ace6300c21d6c2b4840d215d3ae675c8f15193e340a7c5d0991f153ed63b1832103423ed2967d2cf0ec547e68fc8cfd1b4e48060cb92009b730ca46dc4cad8a5632b42915477819603246fc4c958ebe340c87d8c951f755066839855b078e1fc4a0c53f18eca0b849f854758ebe13a41c28fbaa8e71d7c1c384e91b594f0636e93c0a8e30f4c329864a9a5f1cdc2cc86c2a64743b499191769dfb3bf48b94df79bee1d827d7c1731f5d3a6674c8d0d1a5d42468488dbca8df1cdc9ee546d8ece34fc72e546b84f63d4aa34c90923e2241aa30c10b28c14836398920d10023dd282fcf1702fe417aa32c1e328c9519e31494669c4b0f4c712864aa8cf1a2c2018e70a8cb07847b55463a3e639bc57c546185fa3dd29d4c0592751517e3d69148a8bb06d413b824ca01b1d9c14683412019516e92a931698cf45846334d879bce1d9a86ac17521a9510e18e9442a28f451c6c3875ca8b34a7c3df941699a732ec65785249c871d6c1fe86a11c85426e792839121363daa8c4d1890ec143d61a08eb49a6f34dc4c5902b1b2225944b187af1319508e7519422a3e311648f8511b8ec61a4c88d525998da4962844d0890eb93f8e7f18760a17f31e485f518b98e6462a67dccfb21e93da62818f68999333246694d339a661d82622cc450ec141a61fd9068a5874b0c3b153b1a7624e8297acc7f25e94d0e30b93429f87011c7e1512f8c6644baa13c217284d49de2a39276a18f188c863524998de4922697cd2f15dd515e0248f96a41b48343b35455985a30a48bb5453866a0912846c633211930de7be8c371ef551462c89198a89f03241748f20a89b1d943d38f849ae335c43b3544b85c245726b8ce111c353a9e7538d709edf3dbc3b35449831e4aeaa23d2290aae059a764c31d03323b22a20c2c728814e3602180ff0259493e064831d249e4bba697caf121ca34ba820c763034241028ead1d5271a02dc762544582a23d027bfc75d08fa3dfa6fac285213e37d2a21c049025d51060658df4a87f0664157543d8702157c2104d2d8d4a34b2a1dc04123553f360d98fcca0931d94170828d2091481e9038cfc9ebf1d147af5439984e30846d3832d04853e763b085b31f3950de6378c6b18da4a3a96bcf2725ad43ce7ee90f31b2d44be286912ea86b4b747268cfea0ff1a2c83f54338ece140c3998dc0a8631d6c05582711ea150be7288de4a85b3cec5635407a2a245da81cd36b274240e4a038ff89bef1a746fb542b95f647ca6fecda11bc9325e64b8dfca42b187490a542983f649926a5cdbf19fe379c7ea4f5f8c3a3d7a8bec62922f944763b1861d22394f4e3ad80a527a5308e02e8c229d93032476453a196d22d7c5b8928b17124e82775c5b31dd5506ea0d86051a95509e14e8ef09f2f1d8c7cb8f98a1af26e44e990d6a84b13b407a875ea84733fc89390569f87095402b80a51f85356e79283911ab550860d08224a4270d04909541f995232bc8ab5317a62e2df2a0ed29b051a3de2a06c03f230d43d629e8cda9fa732ac7e953db94ea4f6a7c3c7611f0e1f1c6f14f8f80863e3a8bbc98b131a45dc3ae8f570ebe43d4a0651758e660f3c29752a9a55245d28a4c16d01fa4522a0dd0ab0c0e352aa0cc69307021072a0bc0c7058a0aba622c2771ab54afe75192bea54f0ef495353f3a7e63112834c56920d1461e0649186a1ff082487f54158d063a8c7e354139cc639aaa08c75b1b5634040288e6aa4df49bc156537fa6fe33f292ccdbf24b14dfe9bf91a926ad3d8e063814d025534ce0f88d329f07398480f51ef877a47ba975d2eb1ef93eae7518672a80707c40fb9402a78f3acc100926499a7334c9e39082a807500c7d54d3383523df29b1c6150d424fda7f1d3851fc64d8c69993271b2d330e6618f829cd31c947344cb7996e3d8a68fc3331a3d4fae3928f6e988b3acc6228d00a3e31d6c8f893eaa81f0aa41538eaea81b03d4680540ba3e64d9c57c4f198b723c62a04cc550255501e7188b82a80b3ab47c25403829e052c6804f9381563e4aa00cb911ff54ffe1ed8db30b221cdc32553fda2e23aba622c04518894fee11382291ef54fe60638d00a7ef1a0c7518678a31736fc8c553f3827a) (ReplayFast.packedGroup 6 0x16412a919aaacb11b489253d794fe2a4c9eb55639e5e4c72ab0c9db0a862762aafcc3318624a1aaaecc7718f2497aaadcc7f1902497aaaccc2918564a1aaabcf2f2769554e6c99552aa2f545c8f95555a3da4e62aa9cd9727b5554694393449ecf152c7c850cb9a42432a885d10b1ecd540e54995489af735eca81554f995a340aaa6d2ff159d44d64c09134a0cb1cdc8324ed18dbe3b42774d09d1dd1552e9ed8ad09dd33ba46815549a70a4eb261dcc3b1ed539a63b186191cd1550694393849dcf4e147888ee72a81551e9e4913aaa8b29f4a8750eda6e243b48a35543a6e23a3aaa0ceff1fb9543ea6f950ea39b39448e6539fa3a64e7aa82ce511e4a17aca82553fa6d62e447fc5059a0b21d72a9ec31d284154ee762930eaa73187438d55378b0a45f2a9acb052405495692a8e6d08d64c5a89dd3b522764bf2a99c6e51f7154c674692caaa5f4f5c9d7502594fe2a2c7888a93159e4eb4574902520522bf457f952d9e762b6c5714dd9a53e37628b4c04b22d139a67348762aa57535c4d890d6a9bb29f4a6e4eab9e4a3aaa87ac20d21e954a620e8cab23b5549e23383c1083954961e991daaa4713943ae55218232457a786ca7f1e1950260759408aa3f369c6dc540982121d84a048341218e4d743b1551d9e2e546aa04c75f0ec2165435986eb1c431ccc71052c9841e4b2262ccc5928114d5e03f810726ad546e3d68166a8d70ccca35551983ae4f4c87f551795b64c2a8f4c2f122b94a1e94391e8aa2b4f9ca8692f8aa27363ca508964a0ab33f482a80c51e4154467ab93b91b253d1609e8f44a9c325dca705323a646364aa87d3b525fa54369768a92aa171d6c0308c34a7131eb49c455098eb6009c6b355079e4e45729c4d38920de1d7a9c4d38901c648143ae4f8f80be083c7c74eb78ec6189475b550583523e1aa81cea321ee33faa80cd0321f60dec64d846d1f4553fe6708cdd1f5953f6a689344a9f70e0496e8ddf9d46377c67f54f9819a0af2955c3fd0d164aaaa7bc68b260953d69c58ce2a9e704548df544b850a0bc40de944a9a6734cc6805483a9064e0a929c0eb0ebd4e263b381011ec14d4618b9350a61f0a1497353c18d864f049874d8f9b1e4e2497d92531fe953c66698d02a2ef365c8bb8d92a9df3a3c9658d9b29db3a34a724f779b22036c4b14e4b8eb623c48a58d28a26b4e2489a8d849e473c8c7258f769d5700a475554eb9e4a380a9bac329036a4dd2759c3211d0952f66d194bca85350a41028eb2a78f4e2ca535429a8524f1a7a5cf4b21f552f61958101297953a67fa8d92a3cf1d8434e91e6a9cf150c7c84f6588023d92a72c9c51b25538e15987bf055d4c869908762a56b1a9495a52b98eb6103495c4d859b0a4e2497d925327715386a6c898125f652844b293b8a7c31d744b18f5727c1336e8058cdaa5fb2abc97e53ad955e4eb297ccaaf25f1405e55693aca46748cc80b54dfa4662a628b2d165202d53768b28a989b3b27946ce4d9b93ca366a69bcd371379536e69b89bea01334dc804502ba05626f28fcd02b137d3fae8159008a28f451c4dd4d8f9b1e3faa802cd8f200936166c28feaa9833ab47938f84a99f533c3b25457a8ae1d8a7bacf750ecd48369068766a67b4cf4a604fb198ea3ec26eecddd23f148163a29204a6331ad498c4dd38952374a830c3fd20c152c6a58875e988730bc6214fb58e4a3ed2900c1bb24014d76106935ca8d70604a354f619ec21d9aa1dc20f287549662859258a17f31dc85f4e0b98de382a960d2c10ecd4ca63129328a8c34a6ca3052b9a5721d6a6e4c76325ba35ec6e48cfe99b7404466d8d4ca9b3361480254d7938a3cf4a4b54d587b61cdc94654d38aa613f420290629b3336ac0434fe79fce3f746cc4e979d2e3e12a68cfe127c53e067c0875ca99f0a148ae82b725cd4a063af86eb23fd4c66246917e991f323c98c4e659cca4a046a954cda06a40e27e0c75f0dd63f047a78d02a3070a5c8c14eaf98b23aba81ccb5516ba43e47fd8fd9207236327f9cff30ec5532e6548cb30a515326894909c9fe709448d04f099e123fcc5c253838eb600a49c14c5f98be0ab27cfc7611c023aa47cf518b986230a40b68eb3008a03f47a05245a48a1d7a705cc751c16462aa63ced101963ab415654c58ebe150c88284851e4a149473183db1d0d479e3b085b3214532c61c08cb0a7af4f5c8f39384a75304fc12a93a8a37f0d048df54c3a4821d9aa60ccff08fa3e2aa5fd15f0ec952f618a834105320c2297fd38525fe4bb46cc54bba19e45449445297a8aa4a5c9af50418ec609a482054b981e21d92a5bc56b09163c6a857c75b08120f548574d7d8eb61a846be53298a1a4ca2828c7611b7a370c375838b20a152d614c8341239552ce6df8766a39704248e54f758e6a38447ba5125a24a1092a58cfc10fee47faa57cd95068a36326e9c48b1ba552b6577866315e1472e10691caa95705ec178827f06623d4aa54c3250ee1319e1718c66a94f2a2c3b0901720364d1c8b254a5833a3402a51c1fd28514cc66f38e1a9fa343047e850618ad641827bdc761035a3dea703ce0726613dee0e28f7aa0c30e443529060a9431d7c4bb8f57293d336e86b938aa4f349e46a54e9785d60bbc3b84c67851a319a74fc68b1d3d310e6148c311885515e6e594571a014a4e3b085990dd6)) (q (ReplayFast.packedGroup 6 0x4a2c5c190351cda4a247ef90d922a2554a9e6c76501c61d7c9e692050eb94f363b280e30eca4f341a28a751512237480289b12056544c86b89ef2716338c4e28ac70ec23cbc8089015203639845aa8763137225dc3af875d12c63d5c7fa8d9329de55bc53e8acf299a2b1c4d888dd2a2626e44f7875f0eba3d5c4bb89631fea53bcab78acf138a364c3b293cd068a401481590d727164edc3b08f2f151229d480890152036398470a8b911a4a35a43af8d250ec2385456389b111ba544c4dc875d1eae25dc4b18ff529de55bc56789c51b260d14802902b21ae4e2c9db8f2f151229d4808901520363984248906b250223cca4a93db20663c4c58293a09ad32da4375849120d64a046b48d2f11e61c0ca4a93db160a367aa66cadb2ada40f47378ae320524f3ca668b690922388c8188b911a4a4914940875b11e652549ed8fdf1cbe2d7487c8b7121b63fc49454e998e661d7c24886eb16d23c5c6568e03220e4f5473687031b05533653a8a8919c655bc53e903d158e2b3c56d8ae30ec639bc9e78b552ada40a41a28e31296a46945c88ffd1b2a3ffc7fd8b8726d62d7458291f49b3f2b1c8198f1316aa1d8c9018e231cde40847838b7d21ce1b746cf53a19c622d543b192031cde52d4739d02123ea439c72b53cd8eca038c5c88a751512237480289b12056544c86b89ef2716338c3b28ac70ec23cbc8089015203639845aa8763137225dc3af875d12c63d5c7fa94ef2ade29f456793cd06822c142d991cf15b655b481e8e72a79b1d842d98ac713622374a8989b913de1d7c3ae8f5712ee258c7fa94ef2ade2b3c4e28d931722401481590d727164edc3b08f2f151229d48089015203639845aa87631a4a124492292810eb623cca4a93db20663c4c9e691cf0ec14f3656d956d1cde4f347ef90291cbe2d7480190f927422d545ae90031cde38c48d28b0529994e865b48b7120624e8486d8ff197063bcc7368e55219e3fc2acac7611e5e29d45aa8ac7151226c49018e232b2a2df47798e6d05a61b7472a90cf1d323fb48108e5f206a40a481893b0ab2b480c5aa87631cde3d1aa4ac9b11b2e5254a684ef59dea1d8aac9ce6f1e0d39ce7378ae321ce480c7395513a00a544a817d02f295d56468dc933cab1f1d9c39a958ea54b1d9c39a92a4ab1f18647b8549ba9364ee27ebcadb1cde3f5aac6d49b29b154e639285030e6654e2ac5c0411f6956267ff94ae9ce747d45ae900321f23fec7ff8e72ab0f497c9c25585a7ae55baac1d3f51a05367e8188d831ffa2df45bf8d9505a6367c7ff558194fa55b481e8d449faf407c7eb554199c62b6c89d8a7d2ada2a4c8738d831c46480c8549541207955fe30a8d6eaafb4ebc9bd557b8b661d826aac4091aa93d1e7118b871ff640848fa90e716ba36045b88f46a7ff1a8430a93fe9adf1cdc8a34f099e1235ba885c3cf2215355e6ab8fa2aaf34db485451478b321a74a384d1b9e5e405a7ebd0e71fad508618794209b3f3a6485c4e2ba83642c277ace6f204230f48148ef49a6b3ff469a4f07a04230f46a24e73a16e36327fbcae32aba4d926c1d0311b05395e5ae8d8126d643e47fe8e569faf42a477a4f059ffe365285bcfd91aeb40c48d28e3116d142e68fa8ffb16ba43e2899cb5d26d5401e54487611e5e406aa49ca7529253bd681692031ffa388c69acd8d170e40ba928d0a91a8b439c901902d1c46360e7fe8b871caf3654817cffb1ffd397e57c8e5ea06f40dc5c24d819b0240ba801cd8116ed46968d2902ea6d746945bb4f1395d22bfa811cae72045403e5738afe9fd73fac8075009a012403a805d00b201d40467f59010a3e740248084ffd978a3ff2800cbc520013ffe5e28ffe9e632f1c7fe52fb978e3ffa6b7cd6f1a6e36444c08ff525f626e4798938b19c64ed45738afd240646945ba89cd259629f45499385159e2b8c57c91f316ba2dc45c48f1326d64024808901522ca398480f90e720623f648018e5717f5400e8018d831a8a0d145c74d459a8a494469a8ef5200e44cc85c8d75216e3c147eb8ff7172639cc5d88f07174939ce7398bbc9a8b35145e48e2b17ad35166a28be11b3e2fdc68d8beaa8531d143b34f239e461d9aa8cc1d52a313d4e1778f52a1db3614876508d880242328b4d1690ec5528ea5194289f6331cc7d84f8b98e231d47c55577867a55da7b2c61f1ec93e3e07f8f8ea897512c3b2525998e24962aa3d5472aad363e6c79146a4ab39848105091959e5344788556f94ea55ba832c73720ca4242a49ca7d29262b3aa2dd45b08ca4952ab2c37d2ac955de16f831904d63eba7a9c32f1ea555d607587649a7f34fc9ae556785c23ab47754ff98eb6015c0578f50aa834394aa0530b96d22b6c9858fdf23e62d745b890f91ff63f646ca936b1ff22e0c9458b7d16fe559c81a5175a13a45d2702c68d1c094ede53a876115123cbc9db4eeb8d063baaab9c22b240d55c636f8ea8a6474c8c6cb556f94fa524a81ecadb207a5434573556d95b6408c80f8ae71cde2b14aa2550da02e54349d653bb9daa52b49dd556b921211b44834fe78dba0b4c36d8eff24d63f9a773c9c51e224e147738fdd18fa5552ab4d1f316fa2dfc57c95678dba0b4c8c952319212241c72a846d26d94eee9dd9230a2cf2bbc57895592aba459a98eca890ec23cbc98e555795121d849e49556a337) (ReplayFast.packedGroup 6 0x1d844dc89770ebe1d744b18f571fea53bcab78acf160a396c2d9875b11e62e4482d869d1c2a4dac0bd94471a4a1bac2cc8e2d1c523d3c2fd8eff29a24f6c9d055959b7e4aa270ad3cd0ec21d7c46e89c51c2a5654380928b12ee258c7fa875f0eba3d5c4d88d9313de1d848308e8311e652549ed93a0a51712448bf52a98dd638829d0cac7200a26c4815951321ae27bc9c593b7137225dc4b18ff50ebe1d747ab94ef2ade2b3c8198f1319b6401c73093a0a0b729f45aa8adb2ada40f47378ae321ce480c8fa90b6ab2b1d843ae89b12a2626e45639005205627bc66d90d72716401c730875f1eae25dc4b18ff5138a4184479875b09221bac6c994ef2ade2b3c9db8e83292a4f6c8198f1327422da4aca8d2ea79b4f348068764a79b4f340b1905b02ca4f3282dd05b0eca1d843af91b90ec64aa40d093cd063a0b849458109051a4ba48c192e3019652d410690f50e72418424886eb281236bc3ad8cff00fe020473c8db1240e34946a792f0a0b738743b2528b8ebe4f349548f57158e237480289b12056544c4f78cdb21ae4e2c8038e610ec61d844dc897725162b6c737901f20b641845b48b550ebe2c1456388dd200a26c4815951319b6435c9c590071cc21d8c737901f21ce0b847ab81a1063a26e44bb875b11e601fc0408f55289e45bc9378963018a3fd48fb8db1259253bca2494572aae395485494d12406388c8188edea0b72e443b18e6f160a0b840d0831d16aa2b1c3b088dd050a38c4823905b12c63bec7fa868b0eb653bc70395571d7642a48ae92911a894a2e3b093cd245a18a4a4352a98eca1d847978ac711ba40144d8902b2a26435c4f7938b276e29d466d90071cc24f349168b550ec62a244dc89770ebe38747ab85b30d16441c5c88b051cb64aa4479869d01c62b6c4b18e6f29e652d481190a91fea27145b49029240653bc71190312ade2b3c57191f525162d7463e8c7f219e3bfc7844e1d81c61d72883c68b0ec216cc56388dd200a26c4815951321ae27bc9c593b719b6401c730922d16aa1d8c4dc89770ebe3d5c5c88b0525521a7456d8e6f204642a48149203216e47d45718acf2ade53bc7fa80e312c542de5aa8b5d200643e47fd8fff216e52ba661c75f09ca330c7dd53cda79a40343b2516d8eba0c748b692a31ea94f363b280e327993b7e5828b5515124f5c5678ae323ea2d7487c90011b2a3ffc5c88ffaa5e352c49e04ed78b8651da830c75f09221bac1c8856b1c053c863b0875f0dd63494790875b072215ac1fe90610d4a3b5c9788ede9e431d8c77d905aa79b1d7c3ae93cd05c21d8c0d0831d0ec246e472d875b1df6416c37587330922349407880ef22be52c47aa92c91a163c8415a949d0196353c6d793c11cf233fa74cc75f09221ccc3758f171d32380c74f9107257336fc9ea505ba43a457a746c7350dd616642488dbf0d994f363b2900d0eca1d8c9e68ec923af0c7495191d6a79b4f347468765158e1d847978a8914ea237480289b120564044a8990d7202a406c7308763137225dc3af875d12c63d5c7fa8e8f27de4edc82d8b69257238743a48b9120d21d6ca4280610e920d0418e8b5501fa05740ab8c43160a39647eb91b326e538761a08ac7276e3a345aa876113de03f41a2833d067e38749658b050eb655bc0bd8acf1722546c77a816923b14ae682d8b69279a3a344d8876526d64ae43b0905b0eca4f34a42936aa5732b6c3b18e6f158e2374802902b2a26435c4bb89631fea26e43af875d1eae3a3c9f793b721521d847978a8914ea404480a901b1cc2408c5c884ab0aae1bac5aa94f3160a396472d85b3080a4ae478a91af1a8a39440bd91b31ff24dca8ecc0611cee09c48ec950b015a4dca6c1ce6d17054dae3af87610dd62da453a8a891d1a237480289b12056544c86b897712c63fd44dc875d1eae3a3c9f78ce3158e3cbc8089015203639845aa876313de4b2cab78a7d159e49e456d956d207a39bca798ae320524f3c711903126d62d7472f8fdf27b62e446c18b7d16fe1b6c36e8eff25ee23cc8308f9ca6d743e48008d951ffe2e447fd527981fa1d84375875d07021664849875b02f6511c2d9868b23721a748c48e291cfe49e46f685c51c89416e82d936a9d071d841c5869d1d053a4e2388e92a0b71d743b0875f0ace155c2d9905aa6d738c453a8a89279a3a3446e9005136240aca8990d712ee258c7fa89b90ebe1d747ab8e8f27de338c3b28ac70ec23cbc8089015203639845aa876313de4b2cab78a7d159e4dac1a08345160a16cc8e78adb2ada40f47378ae32052480c5c891f5234a2d747fe900321f240ba9b5cac712ee23744b18ff51362544c4dc875f0eba3d5c74793cd1d1a27bc965956f159e03f43b28285200a40ac86b93ef0ec23cbc5448a752022405480d8e610ec60c749b58f172a360cd47c7915f0332487c16b8e5b055a4c3c3ad81210572018409c536b94ea29f4ab78e311512338c5aa936b0ebe1d8437587310b32349407880ef297a16cc345869d1b8e38a48e78e7f0bfa1d048dc8dbf0922445c6e08d6119e638ca9b5cadb2ada40f473794f315c640a49e791a517223ff46ca8fff1ff62e1c9b58b5d160a47d2716cd250ec21bac142875d07021cc42d9868b23721a748c48e7f09aa13247168dbf1f6e3ab4a209116a5172da45aa89b123ea2d7487c8b7121b6))) (q (q (ReplayFast.packedGroup 6 0x36c40cb87032939401e3b0897713de1d7c3ae8f572ade258c3ad88f313624f346948ac527be2374a8989b91fea53bc54490052056435c9c595570dd646e42488d6f15b6565476f831101e2042414680ef27a22e445b48cdb200e39848118b5520522c149018e2320623494a5889c51b2652549eb930b0b663c8474c8acf15c6369c8698327221a558ca8d8b5d02de43e45b890db17063b947369353219e4c72a4ed2071a9e4aa276fcb6911ba4014815951321ae4e2caab8cdb200e39843b0875f0dd646e42488d6f15b6408c5aa9029160a480c71190311eae25dc5c88d4516fa2dfc16986db0dba3bfc8c994d11dbd35be6f58decaadf23cc54488dd200a26c4815951321ae27bc9c589b90ebe1d747ab897712c63fd4a7793c927be2da49e6868716aa336c8038d29158a39843b08a752ade16cc1c08d6f14fa55b45c88acf27362b6c81e8ae320522c14901949d1c462d7481890f916e24c2c86d93db17063d0ca6853df81c64f7c72d87609fab3c5c6e64ed587fa3b5496c8f2c9d1b480c5aa902123ea40a485b53df8ebe1d743b091b9279a1a1c30e93df05c21bac39984911d1a0d141a08d6d080236fc6b88fd50b2a458436682c7261d3a363b093cd1a521d749ef8b0512ee26c454489ef158a258c3af8f5711ba544c4dc8ff529de401481590d72716555c66d90071cc23a3456d959524062d5481190e7172223cc3ad94a500fe0b840778eb2a94b52945678ae32ac645b485b5563960a34a456291f528563f7c9e6875f0eba1d8437589b12ac63494a58556395e22bbc332866b11e61d6c3b0875f0eba46e47ab89630d0e27bc4bb88dd26da46c472a9563138a05ec03085b3236639fc85a54a585c20a1454489b127ae5344484890723da3954a5280b5016654eca2c83170636072c74b4eb3a2be36c40cb94ce9d1b1d7c37582e123720a143438deb1d1a36fc163930f22c2352c254850b24b247f4a5880cb1b663acca71559591e61d6c46e90a9201e2b8c567923127ad45b618881091b72085c10c915ea94b0b848f68e55294a54ea9efcb910ec24f343ae8d29158a26c446e951313721d7c7ab89ef12ee258c7fa94ef2ade2b3c53a8a7d1512401481590d727164f245aa8cdb200e398458293df1ade2b6cab6903d15c640a4901949d216e0c440848db9042e08648af549d91e61d6c46e942b23ea3f7c9ed9231a46253426b7c7612372187434e8deb1ade42d63b085b3092236fc8269051213233fc70890b4aad32d5456d903d20462b8c90190e71a8a55a485b511b9b66446a694cd290ec951ae3a087430ee534a6694946b0ec252748b6544396fa4a24151813f28855276830875b1df60c74a4e544f868235b42008e1aa2db1d748b6944ea93b1d7c8dc84910e66068417086eb1a4a03c4077915f29624b247aa949d056a353caca8e79278134a63b08d290eb641848ebc75d1d92475a694c761279a4f7c3af8761279a237480289b12056544c86b89ef271651ac53a8a8919c6336c8038f2f27ce34a4a7980e30eba2e444dc8f5712ee258c7fa94ef1a4a1bac5b4906111e652c458292792ade2d545448a7519c6416cac08ad11de6411c9ed5279a4f649e2823ce5529a134a63b093cd27be34a48238761279a51ac72d88f3160a16cc77d831d16aa26c446e9513137227144e6875f200a40ac86b89ef27162a2453a8ce319b6401c79793e7218e1a4c3758b691cde25dc7ab91b907024e6c5c88d2501c603c4077915f2962258c7aa92c9033246c47fa92cb1b2655bca4a8d1b27b6408456890e7187a480c7119031235a353c2cc904315b60b5c57182ad23ea032c5ae925921f22dc467f90db1cf2360a8d6c97711ba258c7fa87610b662714a3593cd0ebe4aa4aca8deb235a1c0caa5504781c61d72694ce5b0eb54f7e8638693068a0d049ef8d6d0802100c6b8546b8ec251ac694875b063a411c830875ca1e743cc63d9494a8d734a490e8efb22bd34a69e68d290ec2396c3ad8061066a3bec2d9861d0d2651ac916927b0cf2394496381b322bd51ae0bd80fd00c20cd477d82852a36457c0b4816f243e06cc62e82d705b24b9ca3582bf213e34c413892169a53038c4e288dd12ee1d8472d875b11e634a458285b3279a187480289b12056544c86b89ef27162a2453a8ce319b6401c79793e70d2652d44dc875f0eba258c7ab91b9070253bc6c9939b1c2e2e44ab790f327b62b4482d869d0e6a37ac9d08e0d0dd616648a38e8d20a215b42b187410dae3e7aaa5c7611cb623cc58285b311ba40144d8902b2a26435c4f7938b151229d46718cdb200e3cbc9f393cd0d2626e44bb875f0eba258c7ab838129de364c9cd8b912ade43ccaa5905aa7431d849e685b30d260e049cd8deb1bb138b62548dde9bb31cd430e875f218e451c84c8fc09a530a1418e8ff51a52258c8f68e5505c637629b5d14b1aa13fa68a88fe89a6b375467f5003a006360469a55639512558c3b04e1d88a2478270accbb23b54f363b2900d279a14243b280e31c293c8628691071c2138563af875d1c2a4f343b0850d2372384479091069c2b1d943d68e14a20f1654aca4e15a79a1d8470a91070e0e1c3478051079c2a441c70e4e1581c63854a048761279a1d7c071875d2372384270ac8dd200a26c4815951321ae27bc9c58a8914ea338c5638cdb200e39849e6810b0ec6) (ReplayFast.packedGroup 6 0x25dca97907b12c63fd4a7793290d0e0ff48298ee514ea29f454992dd1b7e2d545828adb158a40148158cdb21ae4e2ca538e612a8e408c87393c902120a34188856b17221244399861d16d234949eb947321c64c744e28e6d0dca1ba475d8f3529d240b433c87410e0e3f8c34d91c51c3e40f421f920326d6388c9854ee5837a3b92a97c8dd13624f343b28ac5293a1d8ca4a89ef17222c147a1875f0ad64184545868707fa414c802902b2a26336c86b938b294e3984a978a75200a40aca8990d72716338c5b4875f1eae2d544dc89771a4a038ca3989631cda3fd4a77954114fa56046889586aadb1104882552fa93a3d0c3b1868707fa414c83093290ebe15ac8a58b051722124439993cd0eca52544f789b111ba06f456290052056544c66d90d72716529c7308a8b15b62da43af8f570ec62d544dc89771a4a038ca3989631cda3fd4a779547279254bc81194d11a8a4b7447890a91b7e09dc9b6956f804a07dc6f24f4396aa2c147a18a7511ba40144d8902b2a26435c9e687650ec65274a4a89ef27162b1466d91651cc226e43af8f5712ee1d6cab780e312c63fd4a77956d21ce29f4a6f954502120c444798b9115b62da469293d7138a43cc9d78acf207a2b8c9018e2320624c2c72f8a8b0dd60e0453a875f09221a1c5b48f5716aa4f344d8897711ba47fc2d9939b236235448f68e551dfe4dcc9b68eed1e8e179c38192a89cbf4d14aac955d1cbd38b61c084ad1c594a9e20092a6aadf2b1446e9005136240aca898765293a52544f78cdb21ae4e2c7a18a7522ca3984479875b160a2e443af8f57137225dcab780e312c555be53a8adb16d22b143b18b5511ba3fd4a778a7d2a8a55b4a6f956f275e53448f6956b1caa49427a1d3cd0eb609dc4798b0517221d7c24887330ec61a1c30e88dd200a26c4815951321ae1d94a4e949513de4e2c66d8adb1eae2b145aa89b912ee06f41708f4306220a34071810927e24b5c692896305e60bb407880ef27ae3fd46d38ddd138a53bc88691ab26ae341c03f805d21e648cc6908a7f1cc2543c81190e7274a56543818dbf0806451477c8c8924d2546aacac31111e61d6c56d8b69158a1d8c5aa88dd221e1b0436495950eb6179c82f9464ab2b2a2c78895952406388c818930b23623c2ca2a9353269e05bc94a81d105693d0e3b282e1279a06f43ad8277160a2e443af84910e661d8c343861d11ba40144d8902b2a26435ca4e949513de4e2c66d8f57158a26e44bb8d2501c6258c7fa94ef246639847a18a8b0dd646e48ff8f2128f24a6c6df8f851a0e100473c8f6523de078c8af8d6d1cc6482c0cb87430e8211bc23892e71d2a4f0487d85e71f7551e656288dd200a26c4815951321ae4f343b28763293a52544f7938b19b626e43af8f5712ee038c4b18ff529de48cc7308d2511e61d6c5828b9115b62da45aa9479158a2374802902b2a26435c9c58cdb246639845b4875f1eae1d8c4bb956b296253445458a7f1e22551c9e49568a8f351e43af84910e661b0488791b91e42176c2f385e51b823b4c7768fbb0e3a1c843a18fcb1a0551e654595472792408caca952f1a8a51e4a6853a58ebe12442748c931f763c5c9d24f4391e61d6c56d8b69158a1d8c5aa88dd2a8e4f2481195952a5e3514a688b7d16fe47b472a934e9f973f2c719531d87021d7c2b584910d0e51cc87194c129f639f46818cdd19da1732772c75f0ad6124439992d71a4a558e9338dbf21c5397e5b48ac50ec62d544d888dd1de64d7c9b6902d279e388c5c390db17062dc45ae8e5f1fbe42e49a28f0b1a223a66aad8efea7af0a3407880ef27a15256902875e9da338cc7688772a93b1d94071875ca8ab515472a8f0aa30b04bc7a0922928ed3e6e8b08f9aa00f2a2c6714edf8a1652da85cc9b1268a557caac9287264e42e26ced3b52276557caac93272595522e8fb9508a123186488d87211516186479d88dd158a446caa3871d1e0e3a9484854e992ee53a43af536b91ba1d6c478936aa00740848fa90e7200542e68f68d509c9723747255177a70a242448391ed08ce4e62927c96302d6493a6aec75f1d624eec6ae4f5f9cde3d7c3b1532d936243949968f5f22ed44e69f395151e7e44e27fdcb5516d2480c7118d2b20623ff46ca8fff1ff643e45ae90b9291647d2879c9b111ba3fd46c990f2a7bf242448391ed08ce4e62928d37326da49427afd5612476464aab7cb6915b62d54ab753cda79a1d9c7af83410ec93d7e9e6876702123d843b255879526561aaa7cccf2a9d4f369e687611ebe4f7aa76d3ef29da3672a74c75d12c63d5ca74556fa07a2b3c57190b8ab0b56145674d6f95b640f48118d44aaaf1d7c2488d252501513e3af86eb0922380a694c3bd243539ce3af86eb22214f7e9ef8764a0072d7480150b9a1ce480c71190311a8a3ff45be8b7f1b2a0b4c36e8fff232642e272bce571e7639ca72bcadb2ada3f7c873942b1cad4f7e07193dea6ef408c5aa8ae31e263a346a28aef15e243949bb552f94fe2a4ca979569959e55a29efc7610eba41843b0875f0eba46e49ef93cd0d0e18747908d29068a513a694cd29158a237480289b12056544c86b89ef271626e43af875d1eae25dc4b18ff529de555c3b093cd27be1bac8dc84911ade2b6c479875b0c3a2a24ab795951dbe03c40778da70b66401c03f91f7230a)) (q (ReplayFast.packedGroup 6 0x395c3ad8765279a1d8ca4e94951e860a143af82f1280a07148af805d01de47dc4d888dd2a2626e490289ef1eae25dc83d89631fea53bc802902b21ae4e2c53a8a7d29be2b14aa28b9104ee2b6c66d91651cc223cc58281df1ed63c5c0bd9103138a43cc9d78acf207a2b8c9838e8c9caf2a2c5498e5715c62b3c9c28ee71ace2a7a9efca7514fa2b1446e8a931cae2b8c56793af270a4f7ca684cc391ba40144d8902b2a26435c9c58ac514ea26e43af8f5712ee258c7fa94ef2a8a29f466d91651cc20e043b18687279a16cc9cd85d10c0217842ef8cc31dfe3ac497b90a92afa3a326b3c17b03ae359a72bcac52a8a1d8c5aa88dd201e3a349018aef15e2439472b866b273248c49a25307aaae3ac2a4ad3cd1aca3d0aa38c3810d2616cc34e91b90ba2377c2ed8e7d28e2559a7a1c7631e861864a4a93070d661ad498186870d421c046949282a60f5274a4a87631e864ca4983868707fa414ca1ec75f0ad61864a1b8d250b6e3a8ca398e1123fa4c969ff8d029f931a4c829838116fa2dfc73686d909d2114c1c38fc9264a50f47d185590ae63522a4ad4950d6a511c3818f430ec637ac93e53d7a7824b9a93ed27d1b7d5256a2388f30eb63d0c39887631e762da43af949d1eae2b143b28b55279a26c446e95131372401481590d712ee52544f780e319b64e2c4b18ff529de48cc73093d7138a1244879917f14fe3c4454594df2a1e2b3c8128c3d17224b5c03f8b05214a480c53a8e23217240c469352d7a93a1d7c3b28f430eb62e443b18f3b13622374a8989b9292a27bc7ab897701c6258c7fa94ef200a40ac86b938b158a23cc9eb89c521e629fca87849122fe3c445678c3d19b648cc7308b5529be40945458b69279a4b5c53a90b920664f3c7119031160a4fa2693d03327d32b143b18b5511ba47d45ae8b7121f2436c5c1903716fa2dfc36e82d30db649ac77f93e91a4d4b5ea4e875f0eca3d0c3ad944717221d8c79d89b111ba544c4dc949513de3d5c4bb80e312c63fd4a7790052056435c9c58ac511e64f5c4e290f314fe543c248917f1e222b3c61e8cdb246639845aa94df204a2a2c14683110e622da49e681bd05c24b5c6929337221e429458292031c4640c4ab790331e1609dc02e93a5236155be5b48b5523ea2d745b890f921b62e0c3af84910eb609dc02e956f274a3bcaa5dd4bb1e154f5e3b2944702120c449eb50a5851a06f496b8ca70d82085c0cb90a4a92b5254a4e53379212241c8f68e5508ce4cdc97394e3033a4fe299bd1ed266e4634a288efea88f23cc7a187630c323cec5b4875f293a3d5c5628765279a26c446e95131372401481590d7202225dca238a750d2640548bb86b5172241ec4b18ff51d1e53b48b28e61240a37ac4f78dbf1d4653bca338a7d1516537c5498b05228a3c1c3788acf25ea3c449c2955529a153f62008dbea2ef237480289b12056544c86b9011288e29d480a88f30ec63d0c79d8b690ebe52747ab8ac50eca4f344dc8977092245fc5459205172227bc9c5916519c6398458280e312c63fd478394ef22ee2b3a783cb5511ba3fd47478d9d187a3c1c7468b7d16fe40cc36e86db05a63bfc93594fca2ef29f47888a9322ee534285cc9b111ba4d1485c955b1a2248ec9cb544791e61d6c3b18f431e762da43af949d1eae2b143b28b55279a26c446e95131372401481590d712ee06f41708491240a37ac4f78cdb2716511c94d907b1a4a36fc7c28b9112c6519c7938ff51516529ca3a94ef1cc2551c5829455160a2b1446e9005136240aca89949d0ebe48144f78cdb21ae4e2c7a187631bd6511c6df9467294e398479d8a8b13723d5c4bb93cd20f6258c7fa94ef2a8e1d940de82e11a4a124494d8f851e4e51d420180ef17221ad4479875b0c322da40bd950b159e3c4479b93f7259a53443788e511e4a446c688936128d1542e5aa81bd1a4a1d6ca858f0723ee3bcc13b81ad004a07dc7c35455938a43cc7888acf187a3c1c7468ef31cda40cc8679454a88f1d7c3b2949d1e864f343b18b0513622374a8989b9288e27144e68ac5200a40ac90289ef19b6435c9c5849122fe529c7308a8b11e61d6c3988f3b16d23d5c5aa897701c6258ca7490f31b363c44aa38acf187a2e447838e8d16fa2dfc81986db05a21b7413b8eff2ade4c9c7854e218b2e3882a23d447160a1d8ca4e8f4317221d7c248917f15162b1446e9005136240aca8990d7240a27bc9c589b91eae25dc3b2875b01c6258c7fa94ef2a8e05ec07e8cdb294e398434382e1279a06f447987311e762da45aa922d010201fc6538f55032e3e1497381551e4e493436d82d11c424b4c8528eff1fc24f8c7888acf1e0e4ddc8f18e532ade1d0c3a092df0702516c690926ca88f34945828763293a3d0c5c88ac511ba40144d8902b2a261d7c90289ef19b6435c9c5849122fe529c7308f3b151626e47ab89770eca1d6c07189631fea53bcaa3817b01fa4f340de88f30e622da45aa94472a162b3c78894d11212241c8f6956b1caa119c9b98ccd1e4e1b9437490911a2209dc699550b8eb605ec07e8b551e0e09dca85920e999b12449e186c91dfe43ec6668f80a41f511c3ad875f16fa4dcc779813f00aa483c62093a526663bbca6080cb054204baab7c1bd2add3d0ea4e8f4320c22a2c4d888dd2a2626e49e687650ec652544f7875f1eae) (ReplayFast.packedGroup 6 0x46bc9148d3b11e24bdc53f8f112a1a49c431494f707021a2c1fe8acf158e48f4994943ca35f1d94a4e91d726c60ff48d78459275203f4a4e831d279a1d948eb875f13622374a8989b912ee560476b8c4307021a2c9b18dff1a423d141fe93ed1eb21d0c3a091af28b632c431494f70e62401481590d71eae3a3ca769011202648cc72d8a8b279244e45c887d3051a4a6c5828b6916aa4a1cac9868b1bfe348418e81a10b8651dc155929d231a05ac8cc85911c9e3494665559394ea29f454993852a1a564c5678ac7254e50f29f6d3cd13622374802902b2a26435c3af8765293a475c7ab89b912ee560414782911dae3a3ca7690112026310c91993631cb62a2c9e49139271227bc5c892dd0d160a341fe914b01fa2c145b48b5515b639bc80f93ed245234ec47892f714fe3c44a86903d1ade3feca218ae320a642ea9f6c3810d1603f46ff93ed1a42493a97bc9ef12ee237497b80e312c5310e7ab94ef240a27ba938d5932886516c1e88e429daf23747fa80e312c556069b1875f279a1d94a4e91d71eae2da44d888dd2a2626e4802902b21ae25dc96e93891cb641ec4f78a8b12c6336c9c58ff5294e53bc9e491392b0218a4a7b8ebb1dae527418e80fd245249c4621928711ba40144d8902b2a26435c4f7938b13721d7c7ab8977279a41ec4b18ff529de4f245c883fd22962c145b4876516aa4864a798e6f1f0243c453a8a7d15264e14a86938d018a47dc47894d1268a2b44ac98f071f922b1a9c6c31d271a457a7c0c0ef1f013b5e9b18e5b151626c446e951313721d7c9e68765293a475c7ab938913de25dc83d89631fea53bc1c08b6925ba401481590d72716336ca5393c92272560431494f71dae29d453e8a9301fa0c743458dff1a423d141fe8f590e861d048d7945b08b232c45c88b0516aa53cc9d49287270a5434ac98acf158e4a9c6df943c9daf3b5c8b755819cb62a2c9e4907b12c62e448eb83810d160ff407e8b05063a2b6ca798e6f203e4fb49148c4324e24a1cac08a75037a43c2ac0d3c916aa29f454993852b02416c9448acf247a2b1a878d21901fa0c74170916f21e2457406280f122be0bcc17692c9008604c409d92651a62098ca9e53ed9cde237472d8a8b07021a2c1fe914b160a0c745aa93ed235e32c46ff84591cda34849d48d451e8a4a1c854913b202e2b1c78892a70c3a18d497b8dbf11e21ccc2188f790a164fda7c0c0f11f1f3e3c8de54fd880653f2a63d4c71f014d8e3ad93cd0eca527490c8efb22bd53ee83d875ca92b499c6df549d8eca52748064f4381c61d72a4ed49d06223d0c3b281091b72085c10c915ea93b1d947a18285279a0bc43af949d0ec61874343949520f615ac99483fd20a653ec9828ebb280a34941c093631cfa51cc99254fb9a4a26c446e9513137252743af920513de3d5c4bb93cd0eca1d8c7a1949520f6258c7fa94ef1aca29d453e8e5b15162a4c802902b21ae4e2ca6f8b91158a55141c08adb19b648cc730868707fa414c994856b160a53ec4d888dd2a2626e4a4e875f240a27bc7ab8977279a1d943b18f43292a41ec4b18ff529de359453a8a7d1cb62a2c5498b91200a40ac86b938b158a551456d8cdb2466398434383fd20a615ac8a5861d160a0a1417886df0dc2501475d8f3525561d0c76a90a91d1a2b8c56793af270a534492f956d11e153eea7d8e7d24be4e14567903d15c63a34a398eb0a92b2b143af949d160a1d8c7a1949514ea4f7c79d8deb172241ec4b1927b1bb238b46228765279a07143ad80ef1eba47dc16b8d66988b1d6c9e682771e8606d4a4a8a7513622374a8989b9293a1d7c90289ef1eae25dc3b18765050a4f7c6f5907b12c63fd4a778a7d24f62a2c5498dd91c5a401481590d727162b14aa28b9119b64594730838111e61a1c30e8b0505e231147be8f851e4a0b7c9668ddf1cfa43cc56793af270a3a64a6850f38a161cd43b18f3b11e61d6c5628c3d1d1a36fc92c90331ef2032c19090f30eb609dc07e94ab294604cc097922902aa348493f92b2a1e7271487990b8a4f71d7c3b1949d292a4f7c6f58dd9279a3d0c3b282850e6a41ec1c086870c3a0bc493d91b928e2378467f915d1a12330c7ae4dd9a93a2b14a4a8a75279a1d8c7a18765050a4f7c6f5907b12c62e4479d875b160a0bc47569405038a3494077915f23ee330c6b3c9b111ba544c4dc875f240a27bc7ab89771fea53bc53e8a8b152623cc3ad93cd04ee01746b38acf270a3b9c54f817b1bb1359e3ad93cd04ee06d475d88dd200a26c4815951321ae1d7c90289ef271626e47ab89771fea53bcaa28cdb22ca39844798765050a30f474690331ace534487991ed1caa2714762953b02f60cd493a91611ed603347058f251a0241746898dbf22fa38448fe8efe9acf23cc3ad93451ace42e26ecc1d71ed5359e54f8d671389330e75d83810eb61d8c34393cd273607740ef8cc30ec637ac78b8dd8998701747b553df9a4a25dc4d893cd0eca1d7ca4e8f571e8638c4582920513de2374802902b2a26435c9c5875b11e652545628cdb14ea45947308adb172241ec4b189b91fea53bc9ef8a8b1986525453a89b111ba544c4dc949d0ebe48144f78f5712ee4f347a18765050a41ec4b18ff529de29f45c88adb158a40148158cdb21ae4e2c8b28e6111e61d6c5828e3105e250140e280ef23ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0423f8d6b0ec652d46628d251f6d3ad675a947f22121d741c095130ab6418c38190770ebe374c3458e0f1d453ad63b2947f20c61bfc38187072a263ad43ae92b121421d848e3869d01d61d7c7bf95911b7a4c02850d2b12a263ad43ae8765214251fc83186ff0e061c1c8e38d2501d603bc078875f1efe374ca89868b0eba156c146947f20c61bfc38187050686369c72e84e92112375c66e8ead01960c3c8de82ad23564584690931522f9397672e8d0326ba33b2958ceb50eba0e04a89855b0eca51fc831870306864ac43b0868b1c1e03ac07780f10ebe56448dc83112a3e441a958d5131d6a1d741c0855b0eca4284a3f90630dfe1c0c38387050dea0d0c34580eb0ebe54a469280ef01e24ac43458381051a393c67294c11eba4dd467652b1a1f6475c66ec75d0702156c146911f0622531a676cced19ba42c275ac0e30ec9393e9e1935d0ec60f1c67350a1aa2651fc83187050eb64c4483d875d214251fc83187032a2641bc2dc85b7267a1d7a850d07b0eba0e04a89855b0eb6428463d8e4ea14351fc3ad951320f61d743b290630e0a4c44381868b22320f046819129286a428270ec3c11c39418e3b2947f06863d82a3fd47f20c61d842d98e9f2a263ad43ae876528124ac47268c9aa5631d94075875e993746e467f53718e124f346df4eb581c61d927bfc3d30a6a476a72ec7630d2639a2648c5030e663244880547fa01a1d92931d53724c54e0e91683fd2705418e831951328fe1d748398e5d29fa54e2a3fc0e30ec939763b283411ec1418e3b18765237e418a8bac4910ad645d2831c68b2a26418c72e947f0ec60c3c3b2828d2a26397428190631efe0d044f7868b1d3e038c69280eb01de03c43ae89771b46156c1c08eb521fa1ce4a949371080653f4726933d1bce44a438d8d0321f6375ca63851d22c2326c858547fa0f61d742ad83811c1e39347515371958e29d446e900527c247e4a95938b0eba3d5c4b18ff526e2474caa289c51e7a3fac80e91651cc23a7c281868b160a3a84339947f0df61c2456d8b9125624cf4ac88b691dc623cc81c5333887e387a72ec76506821d8c1068e5ca0c71d94075875e9eff544c27e84050aaa3dfc831907b0eb93dfeaba875e9ab30bb416e915caa530f0429a9528a80b1d741c0855b238e3494a028d591efe4ccc7518ce5213a54946814e0f8776383a9e2c4d1278a42b281ccb550ec639bc80f90e72152480c711903114ea29f44e28ac711ba2a2c5498ee7159e4b1457190391e8e40d45be8b7f1fce3f7aa31d03328c5452e7378c3ca62f39bc81050dd8a86437268ace630a4941e63ad86a120f1446e88d87629cef39dc68a931699d73b3436b8ceb1d99545656d90a89c9f1a2c727537baa8e4deaa77c2e12a754b661fe92d90ee54e4653e8acf24d64e4295fc6a10c524afaa74c0eb0ec939260758764a9f72b8cac0d55926c940464ec89db1e7246c42a48d48aa27544c0758764a0931d940de9048a93b0204a845579aaf2480a749c909120e3bfc2378e92a00745bc06291d6a6f729f48548a9324064e149bd9002aa271d943d69512a79b31b463584031e6d522e3ad817b2432522c8eb4c7198e2142c70d551391ba40144d8902b2a261d7c9e68765293a4044ac094fb1c9253a49c489ef19b6435c9c5944b14ea45944dc8f5712ee41ec4b18ff529de29f4a6f9515172203f48a5831d160a396c54593ed11e24bdc9d7905b0ebe4f343b2949d202253ecac083810d163924a7482851cb60bc431493051d7650148ae82df05ba03c407780fd05e20c740da8f8f237a056c0218d1f25d6461282dd21929e60cd48af905b0086083c5688f4523365542975d4a325d553a680893cd289626c446e951313721d7c3b2949d29f63d5c90289ef12ee53a472594ef14ea29f44e2828520f6258c9aa93af200a40ac86b938b19b648cca6f9515172223c41c0958105e22c1472d8a8b21722b446be8b0514fa537c75d81c7038a4aac3508d3f20b535f6a0280f11afa416c90c8d3e9afb15ac1fe862907b63b5c6be8e431baa38ec20d8e44a9d34f343b293ed29394bde3af8f57240a4bdaa7dc0e30eb956063ad949d0eca4f3407780f123ad40463b2900d293a1d7c80895811d023b5c7378adb1cb62a2c8a589b111ba544c4dc89c5139a2c145b4876516aa4f34802902b21ae25dca7d8f57240a27bc5c8907b19b64e2c4b194e9294e366c9e49139203e439c7888b55160a1d7c80895811d023b5c56d93cd1cb6237480289b12056544c86b8765293a53ec90289ef2716336ca5389b9138a273483d94e91b362a2c9e491391cde407c873896317223d5c90c856b07fa452c248873316d225dc7478cad1dca29d453e8a931fc640f49018e232062545c77d94beaa2f23c49aa90b92a2e2d7487c8b7121b62e0c81b8e6d251240d4aae8fe89e234fb4478935514fe3c44a86903d1ade480c85b94bb2a2d4fb690c8efb22bd310e3af856b0922380c1c393d49d1f142c38687071e6d3b5e34586291dbe3a8c98255818eca52749e692190eb63bec8af536388061004a7e8e219c4233fa8ebcefb237940465828b69293a1d945aa93cd13622374a8989b9200a40ac86b901112ee1d7c07e91d71eae4d8c8a583fd2b024a6c146828f05223b5c74794ed1886404c91993891cb62e4454593c922724fb47ac87430e82) (ReplayFast.packedGroup 6 0x1d9295fc75f01d61d92a5bceb50ece384c31494b70ec2521c75a87671c261cd428194b70ec24afc3af8f7f0d3a16cc8e386290d16100c3b280e30eba156c1c094fd0dd63a0cac88f491bf54afe0758764a96f3ad43b38e130e6a140c8e386290d1652dc7bf92bf254a1d742ad83811a3a46ec20f8e4d1d4648343a186790d2e388475a87671c264afc34591c7296e4a943ae8e4d1d463b5c2ad8381083e140c39a8d1d241a484469093150eca0a141789405038e0714077915f259246aa710ce21095a492c87e8d0319ca1b7ca6b4e218ece140c6df8e212866371437285190ee633548a64e219b7e3882906c75d0ece18a47b8920d0cfa1c7c28e84ad1b6d4a960718764a9af42ac32491daa57f3ad43b38e130e6a140ca5b8f7f20fe23cc4f78a75138a23748028f3d1fd640748e3862908061d945c892bf0eba258c98a93e11a3a3d5c8fc94d72716459424894fd29d2393495294331b8a4cf4582874322fa2b1c91080eb22c2398487d8e3712ee3fd487691d314fa551498b9123050a45fc9b18a8b0dca2a4c7528ee71fba2b3c9a29462a2470c843ae83810ab63494a635463a296518c85b52bf81c61d92a5bc75f01d61d92a74c767279a483283fc7670e6a140c8e3868b07fa41fc1ed907b29d21d743af855b070234748dd8cb1296e476c96e8dfb257e14dc36f874322453b5e75a87671c261d6c8e394e91dae1d7a709c68b1d6a1d9c709931f0ec216cc70e875b02f60184a0c88190e824e0c37590bf01c61d9285fc75d0ab60e048dc8e4d1c1e385c6a58dbf19fe431c2ca8763217e3a743b086eb0b66165485f868b0eba156c1c08e0f237248b43378f491be247346fd4e9da37632c46fd8e9d1e92171468884871ca21a646d28f251eda02c423791f11b9639040d59452a39b3c94a938d22a7071d94075875ea833384c70e875b00c24c7c3b085b30d163ad43b394190eba156c1c08e0f27061bac8dc8e4d1bce33fc6a591cd1e02165484d92b3217e3694a9385c51bf54e0e3b280eb0ebd506607187649c3b4c7c3b08eb51cb61d9a98fce131d6a1d9c98f875d1c3a50649c188190eca3924a8090730ec603bca4553839d6a384c98f87670eba3874a0c868b0ab60e0470793830eca39349208767080653f46f3873325814906839841f0ec6348490c8f37248246ac8af53838ebe4e0c89f87652432520aa80c68b0eba156c1c08e0f1c9a3a8c030827702f648b420194fd21be39ac67f8d251e4a549c685912921fa457ca808d21078e46ac10787629c9339243af541980c209dc345875d0ab60e04707876707fa50648dd8763086211643b292191eb650d42db92aa9eb705ec3af8f5b005247dc0514e1d9d6a1d9c98f875d0d16156c1c08e0f1a3a1d6c1fe907f1c3a46ec22b925310321d0c745943525ba1acc2db91291bf63b3487d8ceb0dbe121c23f948125b13a2e3b280eb0ebd494e98f875d0eb60ff48dd855b1c3a41fc75a87670d160e047078d1d24a650d496e86b30c6237ec96086df1d15494e9298764a907520c3af4f6f8d16156c1c08e0f286942de9018d2b216d4c7e0718764a27f1a2c3b38763078e1874392913f263e3dba856d0bf215a3e7a709ceb50ece384c79193151cde37443a1881924222e444f78a75138a23748028f3d1fd640749f091f929ae4e2c8b2868b0eba156c1c08e0f16aa1d9468e89630a062b6c3998e4d1d462c1465e88f320ce36fc67f94331b8a44a43928e37158e39847d3901f16d2441c5458ce3276a42a46a28e8d16fa2dfc57186dd1d262b3c6c7939ea0cf156c1c0868b2a52383c20191b9237619e48338cf10dbe42ac6b990d123b53e9e345875d0ab60e0470787671c9a3a8c28187332a522e444f788dd200a4f848fc94d727161d9468e89631e7a27146df8cff28663714894832121f638dc7d391d31b1e3bfc9668ea49f4f27bc53a88dd200a3fac80e91651cc20a143ae83810ab61d9c53e954521523a345718acf270a2a4c54591371a4a531a966c6d124b938de248955d26de42b62b19246997b1a2c2ad83811c1e3934751850307fa387c955842d23754c56345875d0ab60e0470785030ec644741e387250b0e161498a915521324cf465e90fd215937463458f230eba156c1c08e0f1c263ad43b385031ba21d848dc8e4d2661374675a8e131e4637443b3868b0eba156c1c08e0f0eca140c72693311a0a4b7498a875b1a424f3492091ab01de46f2998d3310ecd3746345875d0ab60e0470787670a061d8c88e83c70e4a37442c38585262a455484c8e37197a42b67778ee89e47038c3b252e18702156c3b387330a061a2ca1992c10e4618c43198dd32b224cf498a8ea308064b8428c91bb20ce453467886df0ada158c79153c5a78a42b49668e6309ae3862709c75f01d61d928b1c503153e2a848b1925f0c1a118c7099528a0cf44946729067213a476c6558fa71a0635dc84286ad19f1422e91683fd211550b68fa942d28c545d663f850322e93ad675a947f20c61c1437a95130eca319c3a0874301d634943af94f30d161d743b192c319ba0f1c2c384eb09ce3d2c8ab4c678eca3ad4a3f90630e0a544ca798c6725853ad6a898eb50a661d94a3f90630dfe1c0c38394b5198a1d94a3f951320c63ad429987070ab611fc6b58763243232443ad8efb22bd331683d875ca96b1d84071875d0ab6)) (q (ReplayFast.packedGroup 6 0x398457190a921ce47d49e78f05a2663c1280fcffd2406407ca575001a0464004ac44f05a5323c147188b689b8f15b46e34ea98d32140c75490ab0ac64532824d39520623ff48248d8c9ec32b8c8fa8d2b2531389e8118ffe9e0b36047825299a72a40c47fe8d9520933ffca008b5521c1407e80f8ffe9e0b3ff48118f0499331d941a08e1319321d8482481090eca0a3494c87631c4e1d7c1068e1319321d840de82e106223d849ae8d25207e1d6ca838e810ad6499c6df93d91ed2544a94cc76501d604243af86871c2632643b092010eca06f4170828d06223d8430e92991a4a1ccc24895072a260f1c2ad90eb0e4a4b442818c8f055a460ca2580f122be032c0948da71a0e3ba48d593c3292a1d6a94cd2990eb9326664c80eb0ec9326664c957520c21d6c084903f8eca0a343b18e1303420834170903f1df6544c8b79183025236c407895731f2d55d608495570eca3d84399875f23721bac70982e1051a0c44aba81a126ba4b9c1568f212a26427406590e8aaeb18743439513078e156c875911f0e4a140c67382ad01963ba264cc75d01c61d9294bd2cb252e54c284ec4912139407e7119022a3e734dc8f954e5a26a536aa98d5432a6253946cd5327aabe55649934df795b639bc6fb8f3f203d3206854914b1e763202647cc8f19323eea949c7610d3a4a4aa4ec17b2939427629a909d0b1e4f026fbc7611e5e407a8f7ca890ec24da466b4e9b9d361d7aaa6cf0d2a99480614a821724014be69d6909525f1325e3b18687078e187c7d28ce70ab60f1c2808c9708fe14cc2904c978d0e100464b91eeab0b2a24ac251e78a9a1b5c7c850ad9c622da48704eed9dda1f8c7a74cd79e5e5522883cf2f27094ffe797936499032b1c9b254edaa8653b27e6c2171f9945d663b917498f731ec64093fe98e31d9c6368c7098e731bc6399106a26b5384a6c91349fb32e247ec540197125002800cb872001408e5c39400a9bf29fca6f4f3197223cc27fecb911ff94f9e9f39022a5f34be48114e619cc2408a80fd3e7203d40869f39020a75b4be481052ffa5fe4eb26e2d2ff15a14e169c28ad09da33b443ae53bfa77e1d7a885d10b0eb5383e8af8764a11b141c84651b5880646d26a4cf391a924d7a99dc09311e5326664c933aa1d7140c29990eaab1f1d9c39285032b1d4efea58925d1a0541c61ba90709e97139c2758f4aaa0729f4a814c4b823e04741564e139c2604246254deda8ce37b2832c56320c9312e70980fd0eca312c3b085b30d161d9ca898e1302164efc375849101c61d741c0855b1a3a385c8dc8e4d1c1e36fc6f38d4b266233fc6e28cd70e8644a485653bf81d61d7a839c7610b6641cc9df80e323ce426426784cd1bed41ce3b0869d0b661bac8514c4b989604247094c4b9896544c3b3872520f61d7483993138ece53f4a19549da93a1d6a7d0cfa12626190c8ed4f2da7763cb42b18fb89897312c3b250878806421a625cc4b0212384a625cc4b01fa384a625ce1301e2312ca89957520fe1d6c8eb8762aaeb1d8caba90c32aea09dc3b18e6f15b61a2c5828767158e544c709810b14ea237480289c51e7a3fac8ef873316aa038c3ae896327c20e049028d1d0ab632f472691f92a562e444f78e0f2a5223cc75190152716459473091b7242205849709331278a53f48dc84ad12ee449454590fd210e3fd48b18e6d21da474a8dbcadb0ec639bc5638a75138a237480295131e7a3fac8ef80e327c247e4a9590150ece1d7490289ef27164594730901f07021a2c2ad8e0f1c9a3a8c65e88f3172234744b18b550e6655d413b9219160a384c08591b710321d0c8338dbf1f4e33fc6e28b69220e44a45458e3719c64ed475a90b71a8a4b1479993851d4a2a4c6c793bca36f1d741c0868b2a26156c70787671c9a3a8c65e8e1302164b8499894fd236e3c948af815902be30ea861c27724321a2c70987b50222044c86191f7222a5422abad57501fa384aabac75b0ece544caba8cbd20f61d72abad5750ebd44561fe91149d6b2b6c73790a8aa1354248de51159c261ed4a84951300c2009c051911508b24492709ce131d6a1d9c3a2840526f6544c2aa84b5274d4deeaba875ea3a7474c9bd4e13aa263ad43b38e130c5252dc95f87612116519c3b294870d161d742ad83811c1e48b41fe80eb0eb61d7c0bd91891e4a3494691952723cf1d742ad90fd0ec21a742d98dbd23ce38a43f285931bb633fc23e8eeea117384c95f8761296e3ad43b38629290e1d842d9868b211648446f452bfa96e3ad43b38e130c521a2c95f95011ede1d742ad83810eca41cc70787631c9a3a8c675874323761d9c3ae87650ab61a2c65883811c1e107c7268ea30c520a1417894f70cf21d6c728817b244212b48db90fd24963c9468192af22ba0714077915f23ee3c3a910c7670eba393439886291b7e33fc8be922122c243ec8cc8f790a1e34947db51bba3761d6c0bd86791ca255948db8f2501de486486f55658ece18a4345875d0ab60e047078e4d1d4619e4728875b19fe342c910956500fe457aab2c75b02f61d742ad8cb11a4a457c87e805b1a0655947a850dfa3ee437a8ddc68b0ab60e047078d1d25ba36fc8dd519986423494a634ceb8ece18a4a744f6f81c61d928ddc73123763dbc910859719d64662a80d2bf296e3ad43b38e130c520ff43ad907b2a02) (ReplayFast.packedGroup 6 0x20643a0874321561c9471b93b51cc2140c399941d0d06403c9018f0515de43949dd939d25123c4c88f83810ab60c4469294c69e0b2d545828a752a5a25dc79e89c52012258c6c8875f0eba3d5ca4f91f92a564054806874513de4e2c8b28adb27362b145458ce310321d043a190ab0e4a1d8471b93b51cc2439c80792030e660d1434191f51e0a1c0c6e9875b2542447ca13915ea8370ca4a0d4e2b9c9a140c34193791bf250d47518e2aa0cb2c148fa8b0514ea54b44bb8f3d138a40244b18d910ebe1d747ab949f23f254ac80a89ef2716459456d8ac519c64ed473090e72152480c78283292835507e3af875d1c9a140c4e2904f11e623c49bc933307fa4fdaa0dc10921a6086410b915e9c6f1ccc2818aa11c6e506ca0f91daa73740341a290ab0e8a20643a0874327361c0c37f952d0ebe1d74281868309224194a96875d297248646e990190eb541963b085b323a2419428191011e2e373a832cfd3214732b478b8dce9fa71d842d986832aae42ca715c5851c554e6ea96875f0eba140c855872510321a0c72694330d664e6c7e990ab2432428c683915ea1471c94a198dbf1a0a43029cdc7610b664e6a7e9d52d0ebe1d74855872528661acc726850310321a0c7e9952d0ebe42ac39294330d6653243ad943b2432457a7e9c7610b664e6e1e390eb27460e042ad91b908524e6c67f95571fa6340aa64d379286942ae3b28763215653243a294f30ecd532685594c921463322a64d45f0eb54d6e56d8e6f26b53326a968cc901c61d72664d0610ec1428e855876324323f6c8af50aba1564032849c7610dd6124439c85b323121a74120823d1efe424c69790a31e4a467c78b8cc8a1570d143a287410e8642ac38186ff299241943b18e6f256e1d8c14691caa56f038c5b48b55160a2b1c3b08f2f14ea54b44bb8f3d138a40244f7901d1512406c56d8f8321ce1d8c3af92b711e65394a70952b27164edc75a92031c4640c43ad80770dd61244281904f259643bc9b28ae323ea4384a008fd9295e54fc5c18ea91a1a4f5478b8dcea22f25dc3af875d12c63d5ca4d8d92a0cb1d842d985032a5a1d7c34e8f7f0ec21244375859920a2419488b54c9a1561bfc38187430e8220641a2952d20f61d743b192192972374c80c875aa6ff1d8c6d18b5514ea54b44bb8f3d138a402480e89631b221d7c3ae8f57293e47e4a95938b22ca2b1c82792cb2a8a3984873903121de4d94571828d061e47d487094011fb252bca9f8b83251239b41bf84e90ab64dfc0cc94c69c6f556c92f8e370dae49726e9c75f1ba6140c6488e8122ea37e462194c9286a3a8c298853728361b9426284d322521dcc68184611f45406607880ef203152e690c94b91a7d419671486d720ca3802a33d46722fd42ae3a2834526b21d8c3a18741103242ac923875b01e203bc8eb53598ec639bca96875f256e23cca7089ef12ee038c5aa8b050ec23cbc53a8f3d138a402480e8a8920362b1c95b88f329ca54ac9c593b724aa439c39985030ec61d744b18f571c9a4ee49ac92cb21de4d948a592031e0a47d45718adb25263dfc8e4840120e5413ea7089770ebe1d744b18f5727724d62923d52d20f6140c3af8df9283614dc8ba8e810ad61ccc3ae8e4d286a3a8c3599129248e532462190fb209e1f8436f84d31aad42aea96907b0ebe1d743b1921901e203bc8af8d0721561d8c90c915f1a0e03bc76180f12592349483d875d05e20a1440c9577068a54b419086f11fe653243ad8d3105ae48640778ec322be06d414295770eb609dca1d805d02b239aca188f53233e30d4a0880a91bea47540eb8c4f18a249d471794a89a6309dca1d805d1f0a0564735943105ba3d4c0548d310ee20c94a2e50aba8661acca1a91d70eb553263af8e4d1d46140c2b594351bf251cca644f138eca439c8d2552d81d61d92800c765201e4002696c077245634b43ad4c3d987a54b4789502d96d21d947368eb12059446694d9432a8cf519c6df537d8c3a4df27cec76727d6141ca0a4df98ad6453275fcdbd1d7d491e3ae87670a063a0496e856b286a12446df914d225250cc2888515248e0dfc6fc53eb8ece18749f54f37a7463a7c79b52b78e661d843758c91256e3e72a74c7670c52471ca7453318ece4b749985071a1f63e8e1bf8fa2a6633a049984ea98ec216cc6e38b7d16fe3ccc9b986d90dba343c7549050a05b42a48164c99a5ba33faa05c6831c19544e8b092e6a0034f3c800535da6ba1d84a8987652816486477d915eaa27544c64c87670ec61c94343907b262641c43ae540b8eca03aca05548fa5364572a05d51328161d6c64c87670ebe523c34592dd223236fc28f9432a00340a48d2ce23234a4002a05c75d01c61d92996d32d2646502a9aec76501d64d743b290ab2432325c77d915e992f1d6c830876501c61d72855c76319321d9c34395130e4a4c4c8559071a0e2325a9aec76526ba03ac3af5323aabe556c99393229ec3480c9b28f60a6bb544c9ae86eb19321d9c3b28e1305c2068418e80eb1a4a03c407180ef25921d742ad8e4d23723ec477d915f1eaa36c4685904520864e8c67f8d4f211a0eec8f08cab0e661244a5893c105693ec664c87671c9a46e46f386eb0eb60e447d8931119fd40b6816901ea6bb544c64c90ab2372325e3b187670e4a50cc64b8dbea1571d94071875cab13))) (q (q (ReplayFast.packedGroup 6 0x15ac3b1937929f6140c30e87250eca44041708d5528961ccc2489175283a34948ce95629aab3f34a96875f0ad61d841c8944e9f9b3f346aa875c9f9b44043b282e12a5a1d7c7e6875b00ee53ec3b1861d0e4a140c88c849127d6467469287410e8605b434383c7223e339c7d28f4b1f723c5c625951a9f9b3f3488087650eb648049eb4fcd9f9a45643b24fcd9f9a54b4a7d95390ebe140c3b087630c3a1c9472694330d6646e498993cb0d721d7c37587630c3a1c9434383c719ce34949df4fcd8eb61d9488095391f9a4f5e950915eaa731d6c3b2945f0eca54e43b194fb27ae1c94a19952d0ebe12443b086eb223a43ac8dc8e3f1b7e39e4aab8d02aa73038c3ae53d7a7ae1d74a9687650eb601dca9c9211220253ec3af85030e6612448518761051a42129ebc0e30ec954e63ad876528be4404a7d952d0ebe1d8c3ad8d550eba1d8403b861d0e4a1d9428184910e6654e49f5921321464a6c842c2e12a5a1d7c24886eb00ee0424aab92a1210a340c8af858f032e4f5a6aac0e30ec954463ae89632a214676375919d2a0d53ee806876498470464611530da7464c327c6c0a71f19403e56d8ac50ec642a480794fb26d93e3601181f71f193f360e08fcc9c7313b47dc5101a20238e4a96875f1aaa534a880d07b0eb938e63b28e390ec644043b3861d299235549f585051f3a517c3ad51018eca4404a968d551c721d8cac794c9201a0d043af949d299238e43b18d550b664df4a2f875aa93b1d84a4e93672a714406071875ca99338e43b194c91aaa1d9c28193eaaaf355e4aae93e6a99353243b24c91958a55148778ff7958a1d8c854900f1fee3ac2a64d00d0a0638e43b1861d0e4a0d046aa952d0ebe124439995390d6653242818341192244043ad8f1700ee373aa64c0e30eba53243ad8077214644c434185b32aae42ca898c7611b9e4a8407880ef1e2e457c984914d0a3640eaac7ce390ec63554ac7876501c644c471c8763068236a43ae51319c721d8c80683410d0654b43af91310eb641ec03b8e68a9d34ee4a984e399c723554a7487651f7a04548df4f59a4563d643ad4fbd9c723ef46aa952d0ebe038c3ae8e4d1efe38e4a96875f22621d6c90c90189eff1cc42818f7f0ec24a4ca0485b30d3a358c67f8d7920a13ef63b38fbd29e61d927dece390eca1d9c1a08fbc9b731a742d986830c2a19ea71ccd552a5a1d7c71c876501c6534c3ae4e399c7236e43ad945f0ec936e66dc8cc90ec936e63b28e391fb648648af533196aa38c47894e398eca038c3b287ad2a5a1d7c6aa875d29a638e4399952d0ebe1d7472685030eca35549988e390e6654b43ae85030eca2c14106830f051a04246dc8309221a2da41938d1d0eb623cc79e952d0eba38e4106830f021236e468e875b00ee1ccc2818765210a1d7471c85032a5a1d7c2488733041a0c3c0848db91a3a1d6c03b90a31fa61d9490c90189e7b2d5453a952d1e7a1d944e28077209e25dc4b18d910ebe1d747ab949f29b654ac4f7938b158e551475a92031c4655dc2488e6f15b6373c69280f101de3c5c0bc91d7195a35fc544937ea6634cc4904875b26b2486477d915ea10b54b43af908502da547268ec7330ebe124472685031a3a4b746a18de71b7e310c3748dd29c7340343b2523f8eb61a9491f52738ad649ca827c9ef209d526617881b51a79350e2b58d42a09f4b2c071904e9f7b54b43af8767051a3ef4a4c8e39041a042c84980f128d935563b28d5527361d14806539ba73644448559389201a1d0c3a088192a5a1d7c8f3921127360a349e851e7a3ce16dca6451e78ebe4b74392868323ce50ca888d45f0eb53556071875caaf34be456d93e71e265564abc51e78ebe139423f848723ce39343598dbf224e355433c8439087a1a6c88886e50d6e3d9c3b953d1822a03c4077831127a136a6a96875f1b5250dca2f875aa86f393430a8683286e498c72686150d0650dc83a95372869498e2839262aaff1a742d986832afe16643758fe5216536a63b3828d1b52086410b915ea7131d94855952d27361d7c9c480e30eba403440c943921ee517c3ad50f78ebe53243598d2521ed50e68ba9235a8be1d6aa4ec75b293a01dc0bd9235287203bc8ad808519dd43de3af94c90ad616dc87b94731a054d9e35994c8a7374e6c3b24d79994a35e2a36d21928d938d63af85631c694e6e071939aa7cf2b6caa493e71e26480c75a900f158a4d9aa0fccad071642ca9cdd52d201a4e6c8558819283e140c392875f0eba0f1c87592c3238e156c88d8fa10b0a42646eb4e698a06373c78b8d252202453473485131baf145c6eb541fa73654b480690ab1032507c86385b30ebe1d7472687250d060f1c87583810ab64e8caab9157292232e4859541f96aa29d4a968f3d0ebe1d74806874513de2b6c9cd8ac521562064a0f92cb0e821d0c715875b00ee140c3928733283a12441a286831516402471b90ef26ca2b8c832816d283650cc35e86b924ba464c758837f223e156c98994172922047c9308c9ca01354b43af875d2736403440c87410e8642ac3928e3715162b6c399874513de2b1479e89c514ea4024571936521de4b2c82788f326f24b746df8dd2a0132da45aa8b0514ea54b44bb8f3d138a40244b18d910ebe1d747ab949f23f254ac80a900d0e8a27bc9c5916515b64e6c5628a8b19c6) (ReplayFast.packedGroup 6 0xd049ae816d1eb203c40778da722023d0c3af8d252696496c86983110e661d6c74094731b9a4b746df8c2522be46f464c93091a161d8c69091612b061a0c6708edc984b12443998c25007e3f448fd8e631e56382437e912d21b93d6686990e126ba44047a1816d02121d7c9a58077245601f403d875b0ad63a046e68c9f19323484a7fc7630c3a1d7c740873325ba1a0c6df94ff2b0631d475086f51b91560e3af8e811b7e15ac24887332132384467f9473195a560a64cc311021204b48c780cb1a16426492c8c98a7bb4d743af934b27ba01dc7ac875b0e0e49cc2488f1aa7bb4d743af934b0682496c9ee84911ba94f76870834126ba373c188816d02124404146875f27ba0b7416f8c55042e0c249d990d30922519c62a8d0b21c204249ae93dd22021d7c9a586831dbe1d6c7cc93dd05be43841a0935d1b9e0a34188810918aa085c1848c6905ba316c632868326963d0c98c875f1a4a496c399917304e65314abf8c55042e04241a0935d27ba0b5c14693ab06220c2468582d51d5a4c643af934b24b63d0ca13823f22c230dc78c91711c2245327ccd40f284d519ea338760a7670c443b1804b276606647cc8c5b18c245a276fc6291dbe4a3a62ad35d18aa4f5c3ad53dda6ba0d043af8d2524b60c441468c550eb64f746d1940b0ec2423c6d193dd01de502c3b080f118aa475c3ad508fa11e1d7c9ae8f4321a61a0c1a08d252696496c146916127ae0714a838c931e9e36cc74286fd0df251ba847c2ad019649648e093d71a16071467f9507190f321c6414da3851a0c441a0810901de03c43b18da3061231543ad908f03324f5c9ae508f86224d741198f94a7bb31543ad87070e060d049ae875f1a4a4d2c92d828d0e66434c9ee86eb2a0e1d840e293d698ab1d7c9a586291dbe3a8ca7b5319a6ba03c4314828d0ebe4d2c170931926ba43840849101051a0c4462a82e106823d0c3af8d252696496c399908f2a3e1d84248919d1baa3ee42768f8d26e2324c3af84910e66344c0ce954f056a1c2c16886c8a6e3340468790e30e064dc298cc75b1dbe4c64383850d282a1d8c78e9040a6334d743af934b0682496c2488f1aa11f0d049ae875f2696423c92d8f432a3e4c646398491237234d2a8fc109068203bc07883112a3d43863a28f430ebe43842b38509080a155c2a8534b82120d0407880ef065a0a349a552db9b423a428c8d1910eb5434e07780f102120a641a083291b4e434a6e6c7610eb6373496d5187aa3603bc7614f73985e30ac0cb94eea46b10141fe92349d4f40cc7534f1f8eba258ca7483fd11e554ce87795229e971d7c3278f4b2a663c7a8c8c0a72321317e17180c918be4322996c9b126593b8e3af94e91dc623ca807ceb5201d36066c087649c2b32bc70a4fd5aa5a3f547b98321230d36066c0875f1eae038c3ae4fd9a34e074a82cc4910ad60f3c29252a3aa5a1d74764831d254641627acc0771eb1360607587649fab1d9c08587331da5500631487669d9f1a0c2d9867a9cf71ccc7088f70a91309bca445273a42249cc73d55239362548a83cd0791d9d3f167e294011faa449a7e2d22b081a3f1291cc0cb2471548e9b2932329f5513676c8dad289a548aa73d0fb1a06121ca734e7b9e2e153c6e74cc1998239ea62acc55018e538a870c4ab1e861d9262dcc5b18ca31a43b85401a4561034a8d52dba5b64e4a8c7d0c1231e33f2a74cd850ebe25dc7ab94e8a7cb1d843ad8277187245e46805407a056435ca4b9407293d47462d9861d0d064742979c10525e542ceab090cf216550aea15935b27c94cae99590b0a9db26c4a6c902b29c2435c4bb875f0eba258c7ab93b929d93d865448f60aa073cbca814f6194ea406c7b04eaf9e2e159ca8d4c5598aa3abaa7ed4fd0ecd42b678b817b2299408e81190ad280149be0cb926e9893551c97693b4a7232a2c9c8551192ee54443af4f1d9e3a31246d15395a72a43846c08fd899233ad46484e279ffa389aa16d42d26b53f668118fd9170654fc6ca4e279c4e36566ca92111b1932468778adb19213e260bc8f88a9f74da49a3d54d268e4d927b0d0ef0ec23cbc7c193b721523d826accd590ec954b63b2952d0ebe53ec880874529a64562648cc9118f2403a880d1011f9a3ae4853820d0eca09a4900952122be43d403d8041190a08c4a1050a7a2021d9475c90a71f9a53eca258d1d1f9a454c75c4d1d9a3a03c488c90029a3b54b43ae94fb1a3a1d6a88cc2692232562c7aa51538eca3f6c90c8ca69d731d8475c80770eb654b485390610eb93ae63b08eb922a63ed47608fcd2a5a429c3ae90610eb6308c3af849129f61ccc281820d0eca0d04375910103420b84146830f1a4a03c407794b1240e353c361947d19d2428c6814ec18eca3f347ed834101e23b027daceb90ec2429c3ae91011f9a09a43b294fb2a5a41843ad81a105c205b4025831d1df63ed488c926f22de03c4077915f024a4b2495d8fc31d95454e88091530eb63f343b282e1243a03c482a51538ec254b485390610eb93ae67e687652202070c0e08eb90eb64304a1dd43b22bd3ae68538eb8a7271d84352875f07224e4c8a9858f224e370a75cc7612a5a41843ae50559df64152853c0e30ec93f367e6875d01c61d9279dcac5276a1d8c97c936527ce3c4c79d90a69b871d846e18e731d713f367e6952d0ebe)) (q (ReplayFast.packedGroup 6 0x35868068d60a15b403485687669ec340347b051d1a01a47443b34f3ba01a3cea789d00d1e2540068069000a533403494c51a5a01a4692816d00d205955e68069578a7cf40349f35117a01a445a6e3d00d1b8e1d9a79bd00d1e6d4df6806937c9bf340346fc87669bdb40346f68766a66740349998766a79b40349e6876698e3403463854fda01a53f2639d00d18e53c868068f20a9374034a4d558da01a5632955d00d25553ade8068eb6a40b40349025321a01a4c82705d00d1c1539968068e650ecd4ca680693289eeb40347ba4e9fa01a3a7a89bd00d226d48568069214a8c34034a304d71a01a35c292cd00d24b144be806912e9a9740346a5517da01a45f272dd00d1cb54ab680692ad0ecd362e8068d8a9bd740346f55237a01a48da89ed00d2279470680691c09c37403470d4dd5a01a3752a61d00d298545568069154a29b40348a64cc7a01a331a750d00d1d42358477b4e1fa01a387a769d00d1da53a568068e949d0340347404e79a01a39e43b34e7fa01a39fc3b34d87a01a361a70cd00d1c3138368068e0c9c7b403471e4e11a01a3842651d00d194532968068ca4a9674034a5953dda01a4f729ebd00d27ad500680694009b7f40346df525ba01a496a7acd00d1eb1434e80690d29e8740347a14d99a01a3662713d00d1c4d31368068c4d0ecd3de68068f789c6340347185049a01a41226fbd00d10321d9aa14d00d28513dc68068f709b5f40346d75385821603f42914dc5a68a37149c28ac5248550b6967935ca5f34be4ac24dc59b8a50b2922c9b11b2a55149228c3ca6db2b6c3b18ac526da3e0aaa1c963136225dc69b90d727162b6c6ca93b92792550c6fb8ac51cc336747304e39a9423644071896299032a243b08a751e5e43bc64054f5a9ea367296dc761004a30a49ae92db1f1a3c9c71c5499a9321d82806d00d0ec947be56d87611e5e2a2453a90ef23de441c8114c3d987a452c3b152979362425c94b9532a64726c4aa4932325fd408e90191329b2b36543ae5387938a25dc3af952b292e4e1ca4f54f9850a0cd4a7c519f8eb6009c8cf4d7581d61d92899cb55226635d48118ffea65b2b6ca9890ef15c6490c99691f522ce4d12a98c9b12a6254ca870cadb265e42a297dd54925f13fde56d8eb51fed4d2ea888d96a69b3684a01922e9d373a6c7dc8fbb1e2e4d329fecc331856148c292810b27f94256730909524a950ae3b192a30ec9441e56d876127b6441c571942aa85b2b8ca164c81aa9232028f7ca8923de4da46405585958e1d8c73792549ffb25dc6c0949ea083530c820935ca5b71d840de92da9e63038c3ae4fff9ffe3cc47fe4fab8d163eaa796cf2d0ebd5136a26875ea7274e4c3ad4f379e6e1d9a8c7d52d231d46968d28764a0db41b43b2537da6fa1d9a776ceed0ebd421e2dc90869f0b4a6c7c252a3a5464d727c4c16d1f114bcea9692f29903320475a5347a68e5612a7dd4fb2b09462ea96918a9eef54b44d8902b1a6e3ddc4bb53c7a1ae336c9e34d9592c653a27ffcfff1b293e167938f84aa5b54b49ae4fff9ffe4d2c97d546ba8d61d9a73dce7b0ecd35863998766a22f445c3b34f31a6963cc2639cc730ecd3c867908766a937526c3b3558dab1a1d9a955d2ab0ecd3ade75b8766a40b48143b35321a6421d9a705ce0b0ecd4ca699487669d3f3a7c3b35137a26e1d9a90ad2150ecd5186a308766a01b4d2c8065259a4b21d9a897d12f0ecd352e6a58766a2fb45f43b350c7a18e1d9a72dce5b0ecd37ae6f58766a46f48dc3b3513da27a1d9a8e0d1c10ecd37566ea8766a2ab45543b3514da29a1d9a663ccc70ecd387e70f87669dc33b843b34e959d2a1d9a740ce810ecd3a8675087669c3338643b34e0d9c1a1d9a71ece3d0ecd38467088766994718c43b34ca58d661d9a9eec6f70ecd4f5e38e87669b7f18cc3b3525b8e421d9a7acc7010ecd434e37987669e87142c3b34d998a1a1d9a713c61d0ecd38c63a18766a0931d043b34daf9b5e1d9a9e7c6b50ecd40ce8199243187a4f3c824913316d235d47188e26a9f30bc40da8ec529f149169b290ef248a2a2aa06d35d2a5a041ca06534ba6961d928d4d1a91b314d2e075934b0e660d043af935d1e86434c2488f5924b634946df93d727ba18cc2868523195a14ac6528ca31ac24d2c3af84910e664d7487083411eb2496c9ee850d0a46398c2958d431b7e4f5c07880ef1b4e0c44880828d04ee07148c893ab207645c48fd4d618ec2440c94086eb1b8e35847e093d50b1e38fc38186f90d8635b46f98cf70d1a4b5476d948d033245aa9eed0e126ba4f746df93d713de4d2c4bb9101136234dc7a1810906823d6407189631b225284a95938b19b605b407780f10ebe349492d90d309222da456d8311160a2d544e2920121c24d746df92a127ae0d040b68f5901de03c48808f430ebe34946e7934b24b6434c04a809320c23dec3b08f2723ae32646418d21086e53fa900c8f3277253a491992b90ec22a2c13b9201038a509c0d693c914ea475c94290ef20761d8c56284e909ca548c97e900f025a3ac45718e6124060a948fa90e716fa4e5295cc75f09221ccc8dc92810dd63c8495c503b86824d7402587631b7e1a0c30e8d2127ae3d0c3af8f591a4a4d2c92d90d309221ccc13b81c5284e06b49429161207613a42728edd0df23384a784dbfa1c2) (ReplayFast.packedGroup 6 0x365c0719510a04340849d692ed21dd51169c294450a49540e9ae8a7529ba05b4aa28ac522921d8454495029e7303ac613875f0d0654cc6b08fc70b7216dc7088ed31d0252ca73dc0eb184e1d7c73d935d01c61d74692928714ea41bc4f7952d136203ac4bb8d37184e4854a95938b29ba2d548f9901d22ca1d7c3418b0501e201dca9989c511e6544479c85b31b723b3c8118eeb22f6365c0538f0d19ae3bdc80790e7240644cc8838e6f0bd617a401291931cce3b6279cc96311e64ee43ae8a7520de27bca9689b11a6e54ac9c594dd16aa47cc80e9165160a54cc6c089c50ec22a2c8d090ef158a3bdcaa4936521ce30f4901913324864cb49a28d97279a37ac4ec89db1e7215246ef8c7529663dd26efd35d0eba0e049e686831d4647046ef867b08321b8434f86971da13bae4ec89db2ac2433c79c85491dd61b84ab84c5fa40644ca73dc6832a663f1c2dc85b71c2233067408e1aa42b1d7c34195331ac25384479856b265248541fe9415087e3304750517b94ea537483789ef2a5a26c4075897723e640748b28d01265e4a1c5aa875f160a03c461395331ac227148bd85b30b7216dc3b08a8b1c2239ec8d090ef1da60c845628ef72a924a6c62f936521ce12446b890331a864bfa8bdd35d14ea537483789ef2a5a26c4075897723e640748b28c2700ee45eca998c27228a3a7c951517b8ec22a2c877917aa5ff4bfc9a251a1a6ba05b48d0517ba6ba4a1caa48ef7227a54cc341867b26e634045aa875f160a05b48a28e9f082e53f4248917b1ae23abc2c293432492175487090ff240654148ac8e030d7e36fa951d533254539be9ae8adb02da47d48838ae326ca2b148d0c04b22914a8e8638d70a83f1d7c6b0941f289d3b7e7408ede984f1d943d687650ec63bec613820b22bd309e3b18efb184e2c143b2906f13de4a8c53a952d136203ac4bb91f3203a46843458e6f158e54cc4e2942b1d763d743b08a891e5e563480d940727164edc92a91d7255a35b47068eb5240634ac76491331e3e31e28ebc7631df6457c3b2542ba8564d743b18c27160a1d9483789ef254629d4a9689b101d625dc8f9901d0ebe39bc8d08ac7138a308418e914b23ae0a3c90f8f950ec23ea45b48f2f2b1a16cc95a822f280e23cc56d938b1d9236547b0542b8ec63bec8af8764a55b342c3b0876501d61d7c95680e31c2246e43ae52ad8eca38c48248d0b158e41bc4f7952d01d625dc4d889c50ec25634a03938b276e2c143af868b2a66358472d88f309221bac9568adb0d3a16647388e7f1c5253f49d1942b213217ec2ff93f51c6a389464a52ad8ec23cbc83789ef14ea54b44d8897723e64074544901b0ec639bc3b28ac716aa3b24ac48d952925309e9ae87650ec6309c082943aa3434d743b2876304a23bec18e91a10416457a6dfcb0516d23c4a8f4c28523d14a8e967935ca5ff365ca00c8f32a2154cea99952d136225dc69b906f13de50049c590d729c223c46c0949f2b1a4bfc3b0514d82164532a00d4011c4e1d8c9518764a8034d74a00807d00f601dca99875f0eb615ac71387650ec636fc96e92ad1b99500671387632802401c75a906f13de54b44d8953312ee47cc6a690d52a66389c3b19401200e3ad483789ef2a5a26c44bb91f31a9a39bc5638adb1f06389c8204f8394ea45947c1935d1c4e1d8ca96831d160a480c69594011df6328ca99875f1b7e42640258765158e41bc4f789b102da44cc9ad8d8726ba50045828e270ec6530ca99875f240634ac899935b2a5a0c747f98c6d1b56328c6df9099158e41bc4f789b1138a122c7fe935d1c4e1d8c025876502da03c48a44ffd8ec2524cac68ffd212e49643758d9b1d3612dc88b4d879b0e3414a119149231e23cca498ec91b2943563ad90d5233e561286ace2720824d74a9689b12a6623c43af875b0ad6328c6df9099160a389c3b1804b0eca2b1ca00906f13de05b46b08a7525ba38446c3831d091614ac7b18dcd24324e446ca90d501ce43027ffc75b20de27bca9689b123e635348cfce5b294d4e469018d2b22664d6c83094b327ea4e42636d35d1c4e1d8ca96831d2a661d7c0258765158e500483789ef1bee2c144d8816d1ac2271491d8f6318a6042c63691db1b0e398c245852b1e2e1fac47994e1212e4b2c899935b292609dc8cf9148a00f389c82095331c4e2b1c83789ef2a5a26c44e28a752a8a401c9ae8e27158e29d4aa293b72a6654b43b1804b0eca41bc4f789b102da271497f90972596366c99393b519c62a2c88b80e72291401e3ad88f129c2425c9659327276a396c80352ffa6ba54cc4bb8e270ec6012c3b2816d1b02527c6c8896301ce4522a99c0eb0ec931e6a49935a98d7123c8638cfe98db31b46358ea318f231bc79b514ba6ba05b40258efb0332463aa11cc6f18d631b41c6942322b1408e728867aa32f03248cb4ff781c61d7263cd35d1a0a05b471387630eca012c95192dd0eb645248dc8760a01f403c63c8ff6a40b0c6c7d7506fa0de1d7c902876501c61d728a4d2f323ad30b674094b2986330c4616819d29dd50a69ae9211285245229ffd3ff29be312461e542f8cf23c94a174ef7aa924be26ddd00d1b7541068069040a18f40348635589a01a5622819d00d20654f3e80693cea573403495c87669dbf403476f87669fab40347ea546ba01a51aa73dd00d1cf5)))) (q (q (q (ReplayFast.packedGroup 6 0x4f3479b841508260c843ae8d7b1a164924096918f019646846c48e891e4a334c70190710d76539a6fec0a5011e02346fe50e38ebe1244a998d6121a634947d28cd321c5500e9dd944b0ec13ee67d587ad26ba358478b80eb0ebe124465690ad27760b840c081790ec206f40788c272a6654b40b68d2501c605647dc875d1e4e46743728f851eaa50747698d07007e0c849eb8f41025a4d04a01853f02a6032c1518d3d28d636bc6a78d1724921dc467f8d1909da37bc7df4fb9a6ba1d7c2488f17277654b40b68d2501c605647dc8c930eba13b487d8f8d1a2649dc9178d009f574d749dd8761037a41bc075875f01e2309c03b816d2a36042c8608d0b1a4a038c3d6875d1f560b84147819720da30fc8ae92e71ca219bc336933305e636ac7f78f511aa6398c79290571eca33fa61fd35d01e241bc03b816d2a364304685810b277606f4075875f184e0b840cb906d22ba0bcc9738fef1b564fda7d5d35d0f5a03c4837807702da546c8608d0b02164eec3b081bd01d61d7c61395331ac251847b8832105c2065c973915d05e631c49a082771f564e8c61f4daba6ba02ac6d580a91dfa4d4416591a71f5d4fdea9993a327ee3d9474094129fdf54cc6b093cf1b5e3de40658feea6933d947409348a6834d049ae4faba6ba01dca998d591dfa31c49998f511cc64e8c7d5900d1dc13306a998cc0a2fb3d0c6cc8e110b0a45f29ddd35d01e24eec860816d2a5a01dc8379215242203bc67e803f1e82341c075875f23ba34947579225138a26c407189631b22528484b90491c6227bc91c92ab1b364d74a0f8a8b14ea43bc075875f00ee309c90a91dd01e24eec860906f242203bc67e8d072a5a00fc91c89c51362038c4b18d912942425c4f789771a6e54ac9c58ce30ec250ec5628d9d04ee05b47a0805d1a4a3abc8f9901d22ca2d548248e31160a55849ae827714ea01dc6b0955f2ab24c9c9358dab265e365ca62954d1a9155869ae8b0516aa4254873906f13de1a0c53a9365187a480c8999243268a365c4ed956122a2433c7af8549197e56246df8adb1d8a34348c88c7b23614aae3af952d136235844e2951111e64aac34d8441087e36b46a385491c6548e69ae953302da54b46b085b90b6e3a8ca598e111b5e48e47bc4d4995b65622762c28522a24d7c7628d49217a544c858541fa6ba03c49dd90c100ee05b4075875f184e47746928eaf0d0616cc8818491218e46e4708941ea77754b44d880eb184e48548ee80f101c6258c4e290491c62342c1478d2527763aec0e28c5d05ae1d8488b8b0516aa41bc4f78a752a5a26c44bb91f3203a34dc6c894a12a564e2c8b287611e5e2a2467189c5212e366c87792fb21ce4b9c3af86830922555c8598d971c2e2b1418e91ef055a1a74abf85990196139436e8e2919f63e429ddd35d1a4a0a3c685906f13de29d4a9689b101d625dc8f9901d1a6e01dc613921523ba03c407189631b225284a95938b22ca271484b8b5501de4124718875f0d062c140b693bb0b663cbc88b8d9b29ba1244375955720c242cc6cb8f0d25f6439c70b8ac500964524964921f257a47bc8218ded1b56462411d8f251cc94eee9ae8b0516aa309c83789ef14ea54b44d880eb12ee47cc80e8d3700ee48548ee80f101c6258c6c894a12a564e2c8b2876123422b144e290971516338c6ce909521ce0a3c6ac81ad04ee48443af93bb1e2e15ac61c88f327ca45e499793732a2236549dc955f2756064c87792971e7630f4ac48b692406311ca9d8f53226650c416f92431e064b929ddc0eb0ebe12445828b55184e41bc4f78a752a5a26c44bb91f3203a34dc90a91dd01e2038c4b18d91294254ac9c591650ec2468456289c5212e2a2c6718d9d035a09dc6928d0b209238c49089533250a4eec27484e524d653047a18d9921a638447518ee321de4d94ac4911b15b553069ae80eb0ebe01dc613921523ba1d8413b81ad1a4a124494284e5051e48443418d611c3232b487d8d130b0e36ac6418f2729823df475e90e49c2f2c145aa906f13de29d4a9689b112ee47cc80e8d371b225284a95938b22ca3cbca6e8f0d25f6439c3af86eb092216cc341953327fe480c89983812372385c7088f2d1cde39c4abf930d29fa4fd2872c3810b99320e731875f0922320c7558e7b88763a1a90acc2701d648543af953318e239ec74094149cf741bc4f7952d136223cc0718d94a42b4d7483789ef14ea54b44d880eb12ee47cc80e8d37184e4854a95938b22ca03c4a6e8e7b21ca0114a81902126ba2c149d6935d2a5a39ec0228a7520de27bc4d880eb12ee34dc61392152a564e2ca6e80f102da3ce4aa28ac522921d846408db915b53ce69ae8f3911e639ec02b80a522a230a4075906f13de309c3418a7501e201dca9689b1138a438461e8e0d0ec22a2c13b91a11cd643bc9e98ac502f206049b2954d153e2a848f591e51b2e54640ed93512a220b8ca068fb2a75b480c078906f13de54b40758c271cf6011479c88f300ae02948a890e514ea2d543af868300ee54cc0b68d6121ce44cc638849123ea4eb49ae8a7520de27bca9689b112ee34dc90a952b27165374582816d138a0c748a591491df61d847aa8db9232e4d2c8f753ad958a4eb4a998c710b66431c79b53ad8ec239ac78b93ad1baa3a8c33d864928894eb6479952d1362271456d8ae32a9a) (ReplayFast.packedGroup 6 0x26c47dc923b201652644bb8d37292e41bc4f7938b2026529ca1f8ac51516380c47994e1212e4b2caa3909500ee1d948649211209238c45aa8c2b185e4dcc06391df09223444a99816d1ac2348401f91092a22365ca7d8c3d2052497c3b280f105c2329c7aa926ea4bf29d492f868318ee3ac49fe85631d5e042c8af8cbb07a62b6c58295889977149c2a28cbb26de3eb49a291611d4e3b1c6df53fda6ba54cca968d6127fa43348698cac98a7314c62c8f630216476c73d910929c60abc4b1951114ea45849dc8d970d064a5c61e902924be32a46578faca4bf344492f8a8b14ea4d147539133160a490a701d35d0eca432407791dd209238c4a1f952d1f72031c3b091df0922526413b95331ac215ac74093fd079e10ec70186e525ba52cc8a68d21007e3d747078d0b035a349470892851bf23de487d84e719ea495c3b9514da6ba05b4a968c531ec64532864d35d2a5a3ee4063876523be12446fe95331ac231c4864856b1d024ff421a843f1d4648da864d35d2a5a3ee43b2953302da35848649461051e314c01f915ea19341bc4f7952d1f7248ec4e289b1293223cca70909725961d948648e1b11e654b44d889c501c6544270dcd972a5a3ee41628b691bfa27144d8923b201652644bb8d37292e41bc4f7938b2026529ca1f8ac51516551c84a8b55185630bc9b994fb187a40a48d28b05240543269ae8fb90eca3fdc6fe89c52a5a26c491d900b293225dc69b949720de27bc9c59013294e50fc5628a8b29c2425c9659547212a2d54063876123be124468880772a6605b46b094e305660abc8648a751d5a45844b186831e324ee494b8c3d2052386c0858e1118a63abc69093fd1f5a32bc8ca4e1b92ee53843418f192a66386c582906f13de54b47dc923b138a26c469b94972716425c965954714ea258c9dc9297187a360490191331bd64cb29c3c2e124dd526607587649b6303ac3b24c4d8eca0bc4626829b22b9309e9ae81451f1137f6a1f87629cf7041c73d543fa6ba54b47dc816d009631640638c53020e1d9473d8765287e457a73dc0f11ea942069ae8d112a6654b40b68f63009642047d65385807e314a7dccfb90ec948169ae826d2409513e3af944f071e52ca733d35d0ebe01dc6b0915d1e4e07640ed84911cce4e147018e631cf54eee3b08d6104ee12446f2534da6ba54b40b6934c9f731eb4692935d1f720a149dd82e120de27bc5828dfd2a5a26c407589771a6e03c461380771b0227146d894991e5e563430085fb293e46c49c3909719b64fbc965923322063c5c0719225222e065c6b2915d1b2e2a24a6f936925f648745449369158a4ffc9019290a20737f49dd8fb91e6236c4a4c85c70b9203ac3af80f12a6635848818d0f1b7a042c86094cb243a38547d64d0fa6ba41bc03b816d2a3606040bc93bb1e623ee46d8828505c237f407586010c0617ec8818d031a1e50ec0cb92e729de0b0415f80231fb150ee9ae8d0f20de01dc0b6951b1f720a1407793bb05c237f42e385c901e254cc67e943b007e32d461883211d964d0413281d121894a46948900d266152666fe93bb0ec207e4a4c4db1a6ba03bc9dd816d038207340e78db1007e30c48d44fb9a6ba01dc07793bb1e6203ac3af80f102da3ee40e081bd1b6243043b08d071d5e349495c4fb996aa4d7407580f127761d7c6928dfd0b823cc424885c9184e01dc7dc86eb0bf646e47908ed3296639e473f90fb0bba3eea7dccd2501d64eec6fe85c11e621d7c24885c70b9203c461387611f7246840fc8e0b1a4a03ac3af84911bfa3eac78b8ca1158a54b44d889771a6e41bc4f78d8101c6258c6c8949f278e2a2ca95938b138a425c9dd8f31160a4b6c9b68ef326be36fc96592032a8e1d7c96d90e09c17382c8be8f432a66358479b93a3236a3d64a174dfda6ba54b4075875f277603c461380772a6605b46b086831bfa16cc7988dc71f1603ac6fe875f184e3cc48dc90c71c213e2e7bc832101de46e47698f8b05c207040cb94ce9f17430467e8d07007e04b40658f8b218e33fa769d35d1ac23b4c90895331ef2496c9eb8f3105c241bc3af8c7309221bacaab8e7527aa3c5c2b19225051e065c9738fef0da64e8c99a4dc7a6ba4eec79882e11bfa16cc613868301d61d7c07880772a6605b46e3810b1e8636647ac93dd1d5e4704a7e91b91e6e10548aa8d0b20a953f63af8f21071e513a6e3cc27277603ac6fe929b05c216cc341875f2a6635848dc90c71b8e124437593cf29fa52cc79b86792702341c69280ef20921a648af8db1250238d40cb92e7299e4f0474a85e3267137f67dc8d991e863eac78b80eb0ebe4eec61382e11bfa4a6c7ac8ca5296646748e08c8b190d37f69ae80eb0ebe12447d593bb0ec206f46b08dfd26ba4eec17080eb0ebe500c2488fb91e8636647518fab1e2e1d840de8c270d0603c4a998d611d4234840258045007e36847aa919d21c619ec7288de529d63fda750d35d1e863664751810b1e2e06f4341875f2a6605b4a968d611e823a848ee90d31a4a44b4895935d0d0605b4201841522924552895c6791ca24d741c08f431b323a8c78b875f00ee3584895875f09221a0ca9985852492353c8d0933f250944ae708912b210e46d486e8f252302351a750d35d021605b4a968f410ebe12447a18d991d461a0ca998d611d42505413b8d8b1faa)) (q (ReplayFast.packedGroup 6 0x27bc94f88f129c21d6c72d94f498874a7c3ad953318863d0c6cc8ea30d163f1a621d29f0eb61d7c96e8cc0a9eb2a2c3b0952d13624a7c47894d92056271484b952b29e930b694f875b1ac21d7c6168c42a53f2c149ae929f14ea2714a9689b11f7248ec805906f13de407403b94011eee525c9c591650eca05b4a8d817f0ebe06040bc8f17270a0c846178c2b2a6635848a28ebb0b6616e42db8761151638446718f7901c64a6c69294a1062e0c6c6ac8d7f22e61dc478682731c321af46415145a6ba01dc0b69401228a1d743b2906f2a3605fc3af8f711a4a3cbc3b1929f14ea2714a9689b11f7248ec80589ef203a3ddca4b938b22ca2b146c0897712c63644a4f90972596551484a94dd29421a0c0c081791e2e4e141908c2f18563444a998b5526e60c5c18d90e71afe4d9479d8c3d16d2480c248913324860e0461984011d6e36649c0916123863ab4a9d4c33a6ba54b49c2876520de01dc0b694012a363ee4063817f0ebe34943b18683064230cc6158d112a663584856935d2a5a4e1418d876520de01dc0b694012a3605e40c083171afe03c43ae817f1a4a412471889ef1f7248ec4e289b11b0225dc4b18d91293e425c9658ac50ec63c5c94f8a75064234447a18f59268a1d8c3af92dd1b9251cc6bd91a2a68b23cca888d97268a2a2c8268e16a15b3de485694b322e2421c86581349ee33cbc9c283212a6635847b88f431b3244f28a2c0e30ec944f69ae8763227a451420a93209e5f0c749c25401a70a0c747dc8c2b185e4e14a998321253e29d44e2952d136248ec805906f13de40743b280eb12ee34dca4b938b22ca50043b08f2f1512338c5828d812b1a527c84b92cb21de3c34aa48ef70b6634443b18ac50d06524c61e9203204e44cc92193db1b2e364c88b949b12ca4cac8b082e32a753c365b48b5526e60c7479d54a1938a54b44d8875d12c63644a509097259643bc78695571515500613b8d2526ba54b47dc923b20de27bc94f8a750eca3584a9993850642042c0758107020a4424a008f79063a1d8c4e289b1201640744bb8d37292e4e2c8b28ac50eba258c6c894a1212e4b2caa2909525363d746ac831b062e30ac617937316aa1d7c248811b00ee508c47995111b2e4d1c65293852a5a0c743b1929f14ea27144d88fb92476402c83789ef203a1d9407589771a6e525c9c59165158a44243ae89631b22528484b92cb2a8a42546158c2f26e62d540c090291ea62da2652d173194a05e47c48d53284a3c947dd86bd16d240a2652d35d270a54b4a9983211ac2042c7bc831d0ec64a7c53a89c513623ee491d900b20de27bc80e87651ee203ac4bb8d37292e4e2c8b28ac5020e0414884875d12c63644a509097259655145aa8317063635fca00936525363d746ac91730d0630ac6179373194a53743af921300ee05648af91df16d231340d782a71f522c149c7958915b6311c76f8f50a05330f481495352349508e7409423296550064e2952d13621d744b18d912942425c96590ef1e1a2a2c6cb90612801477e5828f3aa53f4d749c283210eca3ee403b95331ac24a7c3b091df01e206f4063831d062e0c6c79882e1289636c43b184911b16042c860947b24263de4a0e8d0b032e34947c293cf291e35640ac92e705e645cc1698c571cce38f46138d4f18c609cc9fb8de3269219b479291b52965362e6c5935d0eca41bc03b816d2a3606040bc8fb9253e1d848ef8eaf1b620b84798952d270a0c6c18b81bd13de48ec4d889c52422349471c90972596450c94d8f851eb2356470c91730ee209cc6415143a53e1d843b280e302f24e1418b831b0302450c7dc944b16d20c746d88c2b185e4dcc5aa81bd1e7e41bc4f78b05138a54b44d88fb92476402c4bb8d37292e4e2c80994a715164f243b291df1e764da46cb951126764eea6c5d35d0eca41bc03b816d2a3605e49c2831706364a7c3b081812286477c75784911b620b8479881bd064254cc6b08d8b1ee24a6c6528d991ab24674708909922e61dc48d38eab24ce09cc7c98e87045a378aaabd1171b2d4a7e9c2929f26ba4e14a968765063a2b14798832120de27bc7dc923b185e30ac68880772a6626c40b68d61138a349407580e30ebe25dc830955712c61bac2488d3711e63ac4a748d8529da544466d8d97160a48cca6f8c49212a3dcc68381071d5e46e4a2792b91ef253bc7a191611a953dce3b280f105c23ee46158c2f26e62d548af8f551ee6065c5b492e71e260b4c9018d2f2a294a7e18e8762a70b1d947dc9385253e457c9c38dfd0eca038ca9680eb293251647dc8ff720c223cca76906f13de26c44b194e912ee34dc6c28cdb246650fc562923b138a54446cb94df1892425468895571d621d7c6158c2f26e62d545b48a752afe553456d8ae320014a7e7dc8765270a0a3c8af54598eca0a14a4c8dfd0eca3ee468895331ac23fdca2c929f282e3ab4ab39161226e1a0c78c8e1121020ee46548cb318d6149a840cfb91bfa1d94a4c8ff728b254cca0b91370d064a7c75691611e3238442d98d112ace50fc6b090811f5a32bc8ed80eb0ebd4e169ae952d02da041c9c25499a6ba54b47dc80c7138a26c491d900b293225dc69b949720de27bc9c59013294e1d943b091df151637f4a99816d1ac22d54a1f8ac523ba380c47994e1212e4b2caa3909518a64d746fe89c52a5a) (ReplayFast.packedGroup 6 0x35d44d889ef05c6365487789770eba34dc89a90d72716338c3ad80fd158a44eca26929f25de1d943b082f105be0b746dd929f25de1d84a2f876505e248440be8d1e9b77528ca4481af26ba4a7c837816d0eca03f409b9186a89b3d046908c2b26ca5134a398eb1160a4a7c562906f2a5a26c4a2f8d7512ee34dca1488f1226a27bc97793c70eb61d7c6fb92112b122b6c3508dbb1b6a41f41e88d3921a64a328e8cfdb0ec53df6577958898574d7494f92ef0ec21d948c58c2b250d522694f814102764bbc3b094891ef94bbe9ae929f20de54b40b6876501fa4bbc8c3915f007e04dc7a052efa6ba4bbc3b191d1253e4d74a2f906f242244243ae87651a1605b46ba875f28521d6c1c880fd2a36349478b86eb1ce63f1491f8f4d0b1e4a7ca2f8d750ebe50a43ad83910b663afa977d35d253e54b407e945f285205b46ba804b25de1d74830875a9fb74a7c9ae87651fb648648af545f8eca4a7c9ae906f28be1d6c97987631d764df2979d35d253e54b402580fd02da3d0409b8765253e4d74837816d00964bcc75d80fd28be546c3ad922b00fa01ec7618f5503323ca43b08e051a5a453a75dd29f26ba41bca9680fd02da3aec71387630eca012c7a08c9f026e01f4a8d4c9fa53e4d7471387631fb61d94a9680fd02da327cabd4ebb8eca4a7c9ae8ebb0b661d8417882f50ebe41bca2f875b1e4e3584a7c849118e232346908cd9225e33faa7cd35d253e3584793952d01fa05b417a82f10ebe12446388c8d19b233fc70883d5251a050c7a04ebb8b663aea615d29f185653e275dc7651d7646f42dc85b722ba307c6108e0ea2bb1d848ae8d071ae1457694f935d20de54b4a2f8c430eb603f40b68f5522ba0b7ca518f411a4244bc6b84c43a53e0cfc0be8d1ea37b4d743b091bd035a310c03d915ea37b46f43b187611d76488c7be4c43a6ba4a7c8378761035a54b407e816d2a36457c01f81371e8146f69ae929f0ec205b40258fdb25e61d9407891bc9f671d941708fb2a53f1d94075929f0eb61d7c2b58c430ec242bc3b28dcd1e61310e6928c430eca0b843af9267233a03c414790c11c3e4a7c3ad875f0ad635846609211188635943b28f31212e418424882e1240a06f4688908309ca44146678d5f1e4a3e148ce80f11d22489c14790c104ea4d3270fc75f253e1d6c66092111886359484b8e1f1cc654b4835942d15b615ac6b087651e6251cc2488cad20c22a2c5aa8977136223c4a70906f13de5364815952b27163ffc5828d81187a391c6ca9543158a439caa3902ca4cf425c6609211188635943b28f31253e1d6c9338c2ca12f4d7466092111886359494f875b0ebe15ac3b28f3128e641845458b6916aa3cfc4bb89c52a5a26c447894e1212e41bc4f794d9205654ac9c58fff160a35840858f5921a644b48d892cf25964f247a18c6f187a54446cb93691cda4d743af84912a5a4a7c3ad856b2a6605b46b0905919a6151c6598f410096455a736ce6d22fa4f9a7a1ccc121a648446218d651ac21d7c7ac912d1e864a7c3ad856b0eca3cc4a398e81224e33fc1c691051a060f3c65b905899834d7462192cf0ebe4a7c3ad937d0b7216dc7088cc098871d9462180e30eb9310e3af929f0eb64b746218e5b0d0631d47a18d991c223d647518585249242c466f8a8b0bb62a2266fd29f18ea36643ad875f0ad637349ae906f13de2714a9689b1253e23c4a7090971886412472d868318ea3d0c6cc8ea30eb61d7c96e8e110b0a42c47ac924919be38c480892cb14ea43bca6c902b2a564e2ca6e810b02da54cc86991411e82342c5aa876512ee3ffc2b58b051b02358461e89632a224ee46cb932325f2439c248917d15b6403c9019133265a3714562955f2ab2391c8b88d1498eb31d494f90610eb531d63b08a8b14ea41bc4f7952d13624a7c47894d920565384a95938b19c631d45aa8e5b0eca25dc4e290971ffe1d7c582875b1b0241ac70f8adb1cc639843af929f0eb641ac56d92dd1d0252cc5aa8e5b188648443b28a7512ee2714a9689b111e2538483789ef29b240aca95938b1ffe15ac5828d811a16442490c8cff2132258c56293f528e64ee4a7a8eb12a625622730ce47158a53d473090e7187a258c6ca93b919224cb462f4c3d81c61d92723d35d02da012c9798ec31c8e457a63acb551cb629d44bb89c52a5a26c494f88f129c241bc4f794d9205654ac9c58fff0eb61d7c5828d8118ea4a7c3ad8c3d0eca486483d4c3da0c21d8263acac529ea42548738c752212258c6ca93b9187a4a7c830875a987b2a2ca988c3d240644cc835932c98eb4a7c3ad90610ec141ee083915f0ec9396e94f952d136223c483789ef1cb641ec6ca4e5ba53e1d6c72d8a8b07fa1d7c96e8c751c222b1ca7a876314ea15ac8779585187a3ad49b286a1198e556c83c5585a6ba4a7c3ad8e5b0ec21d7c96e8c751c221d8ca96831d12ee26c447894e120de27bca6c902b2a564e2c7ff8ac729ea56140258a750ad62c148a68e8120d642649c88cfe98eb1d8ca96897713624a7c47894e120de27bca6c902b2a564e2c7ff8ac729ea56143ad95330b6e31d4a7b8eb498eb2c14901952d0b6e31d45aa8ac714ea4a7c3ad875f0ad623c4a70897720de27bc6c089c521ce44cc830939315164d6ca9893b920f6258a9adc763160a4a7c3ad953329ee4d6aa7aca7520de))) (q (q (ReplayFast.packedGroup 5 0x365487787611fb62b1489d92f90eca4c6c07880ef1a4a1d6c3af875d25ba47a45b491d10d06462c8248e3101fa3c5ca398cfd1a160a3ca838d5d160a55e47a0813d250e49149b2929f26ba3c5ca96945f28521d6c0b68d750ebe41247188df7242203f49018d2b253247d42488e11026e2b8c6688f4115b63d2c690921b1f4a33fc1908d4124b153568c38d0b051e2c14a83856b26ba4a7c837952d136205b4a2f8d7512ee34dca1488f1226a27bc97793c721ae4e2c5458a7519c6365487787611fb62b1489d92f91a4a1d6c3af875d25ba462c8248e31242203f4a398d5d2af23d0409e8143250e49149b292031a564a648fa8ae31c22535456d5579a53e41bca96945f28521d6c6ba8d251dda51cc562868313de26c44bb8d3711e244d486b938b25de2a2c53a8ce31bee34845aa95791b663eb47cd929f26ba54b4a2f94290eb635d43af92dd0d0637dc07e8fad1f4a161c19090d31e9a35046d79127209555e69ae929f20de462ca9689b128be35d44bb8d37285223c489a89ef25de4f1c9088adb2af25624ac0937299fb4a7c9ae952d02da03f467e803f026e3d02621c0e30ec947a6977876123d21d928e8d2ef0ec23f6c3b1531ba5de1d8498d92ef0ec22d547ed929f23a22da453a92ef151641bca96945f285223c46ba89b113de1d941718d9521de25dc69b913521ae4e2c6718761158a44ec621929f26ba1a0c837918b13de54b44d8816d28be35d44bb8d37285223c489a90d727164bbc5458a7519c64f1c3b08df701fa557caac955d27324dcc96f93f318fa34841908db5160a55e2621d29f20de54b44d8945f1aea50a447889ef25de1d941718d9515161d84562913b26ca0b5494f935d20de54b44d8945f1aea25dc69b942911e244d44f792ef278e42543b287d305be0b748c5876101fa310ca568e7715b6383c0d692eb281e3bc48148235186e4dca707d35d253e1d9407792ef0ec2310ca96816d01fa383c761803f1f9e3d0411b94a3291139de94f945f20de54b44d88d7512ee34dca1488f1226a27bc97793c724222c14ac4531b9fb61d8a975d29f25de1d843b28c4325d552b6a2f876505be412471894ad263639dc81451d1a53e4d7453a92ef151641bca96945f285223c40b68d75136227bc3b282e31b2a43bc16f89771a6e44d486b938b19c64f1c3b0875b0ebe484407e82f116aa47447928d5b25de3f6c3b04d5b958a44ec6ad8c431d22528c6158b051e82503c9b2803f22be444c9fd91e31ef94746977876123a24a7ca2f94291aea1d6c3af856b25de1d847ed929f26ba1a0c977876128be1d945aa92110fa6349453a8a8b20de54b4a1488f102da) (ReplayFast.packedGroup 3 0x1d7c4d889ef11e225dc621856b28e63cfc5458d37226a435c9c58d9527923f6c56293b50ec631f463f8eb1215241e456d4f4d9e9a40b463d8ada9e4f4d7494f906f2a5a05b46ba92ef0ec21d9498d81bd05c203c43af80fd1e4e46747d9828f007e461c09b8f409fb74bbc7ed8760a0f34a7c9ae945f28521d6c35087651aea1d7c91a9078a6374c6c94f935d20de05b407e876525de1d840e291872a5a04dc7a0803f22bd4c6e94f935d20de05b4a2f8d7528521d943ad875f01fa4c6c8e891e916d2310ca6a935d253e41bca9689b102da517c6ba89771a6e50a4478913513de4bbc9e390d727162a2c53a8ce31886)) (q (ReplayFast.packedGroup 2 0x35847ed8763231641247188b7d16fe3ccc9b992890db207dc91a93292242442c792838d1ca252cc6f24c438ebe26c44f788f112ee310c2b594731fb61d8c69b9135278e2b1479f8a8b21ae4e2c6ca93c9276a42545b48b5521ce46949018f4d253e517c3b2931b1a4a41bc6ba952d28521d6c97787611e62) (ReplayFast.packedGroup 1 0x2c1494f931b28be4bbc3b0906f289654b4a14875b1aea1d946928f311e4e3bb4621929f26ba517c6ba875f26364bbc3b094290eca06f4248875b0ad6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008002000008000002000000000000020048000000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008002000008000002000000000000020048000000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008002000008000002000000000000020048000000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 87, 90, 101, 157, 183, 205, 219, 228, 231, 234] 0x49008002000008000002000000000000020048000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

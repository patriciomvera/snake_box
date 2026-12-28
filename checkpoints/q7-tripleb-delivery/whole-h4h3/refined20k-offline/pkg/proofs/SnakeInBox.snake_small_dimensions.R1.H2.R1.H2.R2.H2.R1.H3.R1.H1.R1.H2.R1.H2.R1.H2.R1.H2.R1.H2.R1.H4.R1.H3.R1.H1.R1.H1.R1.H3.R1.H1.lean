import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13583a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xda1ac3284d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd65a5348)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1328b4)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11b806)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21a432829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcf597242)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x19226444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x102dfe260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x117e2826c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394668ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd219c32863)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12d82a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc05792f0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x126645274)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xcb58f240)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a2340e80d)) (.fork (leaf 0x18622c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc31833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x114e22442)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12581a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10ae0e264)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x85)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbc5712e0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12363f272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1422741081d)) (.fork (leaf 0x19a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x105603262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeadce252)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb355f2bc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b62f26e)) (leaf 0x1101df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc2782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d21a433865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120890)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfedf625e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xea1cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc024e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac568ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd85a9248)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x109e0c264)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb956b236)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12163b272)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1298a2)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb155b2b4)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdedb624c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c440871)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10e615428)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf85e925a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11e88c)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xde13c1780f)) (.fork (leaf 0x13224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc29833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5388)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a8d3)) (leaf 0x10f19b)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1368bc)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1da1b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x4f01e)) (.fork (leaf 0x1021e43a869) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11d80a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61ec3582b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x19a2b44e88d) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb5563234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x10a16f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe0dba372)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0x10815d) (leaf 0x11161b268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc8589310)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3b86f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61d439853) (leaf 0x146685286))) (.fork (.fork (leaf 0x109147) (leaf 0xe35bf24e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124898)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1dc39867) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12b826)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8569236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x139842)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122894)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1035ff260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11862926c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12681c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14426)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc157b2f4)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b846)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x18624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdbdb024a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x87)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbd5732e4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a8c4)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123896)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19416825)) (.fork (leaf 0x19a2744888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105e04406)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12a824)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11c63126e)) (leaf 0x2023846f8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4d82302)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a433829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xca58d240)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f725e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf61dc39863) (leaf 0x148689288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe45c124e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114621440)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b42682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd95ab248)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10a60d264)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c460881)) (.fork (leaf 0xee1cc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba56d236)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12263d272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0xf61b43584b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2444688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x131832)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14685c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb255d2b8)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f44087d)) (.fork (leaf 0x13e2744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1348b8)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x73066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12964b276)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1025fd260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14585a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe6dc638a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3ac6686d)) (.fork (leaf 0xe21bc2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdcdb224a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1021e434859) (leaf 0x14a864))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbf57723a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125e44274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b435865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x19a2744680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10760740c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023e4748d9)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb6565234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x145683286))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12789e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c268)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x11620c05803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc6d8623e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc7d8830e)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12f82e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1d439833) (leaf 0x145e84506))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe2dbe37a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da394568a5)) (.fork (leaf 0x17627c4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10f18d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x108e0a264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xeedd63aa)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb7d68236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11fe38270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x122814)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xee15c1b817)) (.fork (leaf 0x11e23445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x102dfe3fa)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de3ac738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x117e2844e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b3364)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10de14266)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5d03a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12d8aa)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc0d7a2f2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126e46274)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcbd9031e)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0xda1341680d)) (.fork (leaf 0x14624c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61dc39833) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xda1942682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdb5af24a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbcd722e2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13a844)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d439865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11a804)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11be3026e)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d81b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619430)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1ec3585b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc9d8c240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19222424809)) (.fork (leaf 0x2022043c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc037e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11462126a)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd8daa248)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16626c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x109e0c416)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc60881)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb9d6c236)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121e3c272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b435863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1962ac45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x103e003fe)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe95cb252)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e440879)) (.fork (leaf 0x13e2744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x134838)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf8dea25a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc2d7e23c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128e4a276)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x15224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x101dfc260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe6dc6250)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b1360)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x5602c)) (.fork (leaf 0x1021e43a859) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d88a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x125643484)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd55a3246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xde19c17827)) (.fork (leaf 0x15a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x107607262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x108175) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb5d64234)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11de34270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021c43786d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12781e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11161b434)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc658523e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120810)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x113e2026a)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd7da8248)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10960b414)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023fc778df)) (.fork (leaf 0xfe1dc39857) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb8d6a236)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1398c2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15623445883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1035ff3fc)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613425843) (leaf 0x129822)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12689c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22e44c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615266)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11e80c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b8c6)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe65c5250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac668cb)) (leaf 0x3342e84f09c1362484501a)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb035e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x4e01c)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf3de0258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbdd742e6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 77 [78, 79, 73, 69, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239454869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd45a1246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x19a2b44888d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x106605262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a8a4)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x138840)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x108a0f) (leaf 0x144681286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x110e1a432)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x640a813024043084)) (.fork (leaf 0xf61cc3585b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcad8e240)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148689510))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114e2226a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43284d) (leaf 0x141852))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd9dac248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10a60d418)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbbd702de)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x122e3e272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2744688b) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1318b2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea5cd252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb2d5e2ba)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ae2e26e)) (leaf 0x3bc3f8700df1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x107145) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x17627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10fe18268)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129e4c276)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe15c0f817)) (.fork (leaf 0x15226444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1025fd3f8)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3945a875)) (.fork (leaf 0xe618c29833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1d239c728e3)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4b817) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x1021e434839) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf5de4258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x125e44486)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 33 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b435865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd5da4346)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x132834)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21dc39857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee5d5254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb6d66234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683504))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c436)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12620c09803)) (.fork (leaf 0x1021f42e83d) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfcdf225c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc758723e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12de54278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86610c88e288fb11f44744215842a238a1fcc3f912aa0fea177c2ef11cd138614c84e2843f238c123821e89bf087c47144dd895223ba26dc6d10e2113662be88d6853b0a8c14e828289af154c47444c391d60f9c1f780b5080a0a1a153c2ad054d0196032889111d112ee0a083f2897323bc32484b19122220a255c28f0baa180c2e744a1843e252410c449f8362237224ac6ab0d5e23ea248c88711dd12363eb87d9050912263d387a911f511ee3ba847a89071e643ca88fa88ff0c6418d828288fb08443ad847b8ef20a22153c2a705050196032865a88f32384265807103dd11d62a9855111ae034c236c0ed01de0a1a234c8e1099a01d40f744638e561cbc142444d862e0c54141421191d21d5c108875a88730bd417d8286886b35dc6c3435786ae2f42215c357179d106e1ab8bcc882b0d5c5e5440f86ae2f220d1c1a315bd0f8e0d18adc87c3068c56d43df83462b621eec1a315ad05160a28ad087b3051456743d7828a2b321eac14515950f4e0a28ac8860b0c1455943cf860a2ac21e5c305155d0f261828aac878f0c1455543c580162a8a1e1c33d14990e9619e8a4a87470cf452443a1867a291a1cfc1a114550c8e1918a1a873b0c8c50c4327864e28321a0c32714150c364fe8341061a27ba1cdc34113d50e6646885e6872f23442a0426b84d61b84475438791b201dc1bec38f01bd0dee473845f06c709fc173435d81c623621accbe517ce0a0614088e686af2f140008bc686a72ad42f18ab6865719e433d867d0cfe0a24390872511f50c860d688dc8097236406f804b01c90c7e46e804711cd0c463ed87dd05090c16553828f155105165628ac7028723740a1814511c217c447642c5956a24dc55b42bf95c22b8c15dc17511b9068e569829315a902ae2bf80ab11c503765498a9114ca24c4533400b80162a3453e400b86a6037419e8a4f062629041958a31064628840d182bf058a0c1418882bb001636146c189b08017002c4df42bb85762732188c31f13ad0c1618889e4858b0c144fa42bf857e28120d1c3211425037619e831303420c8c1938a6114c629445268a3d147e28cc5168a1b141a037418682c513da27bc4f489dd0346276a06ec9fd13ee037446c4353867a0c4c0d08a7714f22994533834914ba293451f8a2b1446246c512434994ce29944948a5086830d044ec828b13b50d0616289dc867b290c1488a44862706841958a2e83430cf41a08313061a0b144ff8a0113f227b44f789e913ba06844ed4341864e283a19ec32314390cae195832706422842195c323143d0c9e503800314110c8e50a828d142d0c8615f831314050afe18282bf13e50c16188830513c50c4618f831113a90c7e18f83211b0636044d74321801626f218fc2bb13950c4e15f830d13e10afe18282bf13c10c16188830513a50c4618883131b0235fc4d64313801626ea188c2bb13910c3615f82c513bd0afe18282bf13a10c16182830d1afe35f44d5430d801626e2182c2bb138d0b1615f89cf058a0c146bd8d79134d0c1600589b4858b0aec4e142bf857e0b146be8d7b13510b1600589b6857f271415dc8d31381002e46789b2801300244b7800a857300244b6800a853300244b5800a852f00244b4800a852b00244af800a800f00244a6800a800b00144858006852700144848006852300144838006800700144828006800300044818002851f00044808002851b000447f80028517000447e80028513235446888f6850f234c46788f4850b234446a88f28507233c46988f084c3002c465800884bf231c005425d918a002a12dc8bd0015096643c800a84af21dc005425590ea002a129c8730015092e3db800a848b1ed4005423b8f66002a11ac6f7000d08b637a8006844b1bcc00342118de2001a105c6ef000d0816376800684031bac00341fd8d8e000a0fdc5fd000d07e62fd800683ef17e400341ed8bee001a0f5c5f3000d07962e4800283af159c00341d58aca001a0e8c563000d073e2b080068397151c00341c98a8a001a0e2c52b000506ae29480028353149c00141a38a4a000a0d0c5230005066e003851b0009066600385190009065e00185170001065600185150001064e00185130001064600185110001055e001850f00010556001850d0001054e004850b001505462838008829f140c004414d89fe00220a5c4d90011052626b8008828f11fc004413188fa0022097c47b001104b61d0800882430e7c004411d8736002208dc3990011046614c8004822f0a5c0024115852a0012089c291000904461478004821f0a34002410d85160012084c2890009041e1438004820b097c000410384ba000206cc25b0001031e12c80008177055c00240b982aa001205bc153000902d60a880048167053c00240af829a0012056c14b0009022e0a480048113051c0024087822e0002042c08b0009020e04480048103021c002407f810a001203ec083000901ee040800480bf01fc002405d80fa001202cc05f0001015e02c800480ab015c002405380aa0012028c0530009013e0288004809b013c002404b809a0012011c04b000900860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a0e38c88e48cef1c5c47243e787ce23aa336c28f023d0186146806081a7034c46b40cb8196235a066c0cd11ad034606888d685930b24472466b851600920d9c1b311b90b1e16388e48537001414d43ef87de23aa1f2c3e511d519661f588ea87d30fa447543f587ea23b21fec3fd11d90fee1fd88ec835f06bc46e418f831e236a0c4c18911b5016e001805a830b061446d418b8316236a0c6c18d11b5173e14785ce83e307c447041f383e623820fac1f511c10ba617488e685a30b4447242cf859e2392165c2cb11c9195e3f788ea8ca71fc447546298c52236a328c70f11c9189631288da8c6b1fcc47546338e222392318c2b9118518be38a88e485e30bc447342e785ce239a316c88711dd002600488c88c57220447746278d3e238a310c65b11bd187e3f488ea8a7f22244774509910a23ba253c88311dd038607088d881bf037c46c44a1894e23ba208c21b11c5087610e88e28797128447143a38012142201bc40b082223e201ac037006a239429f88da864f0f2c1d18a9b15262a4430f83a31536037454e88d914fa2a0453583270156294230fc8d701ea23621d1c3a314f9061e0c388da8c3b0ac415b82828b1723bc457864f0b15186e47684cf11da05041624619814e028c14144eb80ae013c27540e581ca2362175c8e705ce0bac1398055050d18464238997107d012602489fa87470e8c54244b7896e352a304c4b71a9117162e28a268b6f16dc51b460391c201dc12681ee8bff1c4c472437191d20db41b888e50dba1d7a2fecd2510da349a17ecc3905fa30ea2fdcb6b0d022db22fccc890ef6322a2fbc8e50592044416545f5975609445d445f396f22dec5b58b6d16be252c5ab45f18cda2382166c2cd11c9032646b80cb124a03222f5c79d0f2e239415082c88bcf09fc1fe45dd82820fea2ebc8e505a2243c16645d3815213ec11041b5836a23722e8c7770ee623ea2cdc8d701a6243c06743f788ca058421d43c58e0614cc38843a58c06182c142425191b2094446e439f91c6089c10b434983d2079c14142ed85da239a19ec60d0c1e0a12189c8eb076211041f3430587ee23b2162c46b0b31068e46f8663130a197a0d0c8df111e176432d414591c217b433d867081d31cd4398828481ab23641ae891f01d102c661c830b1875002e16285d1034605141918ac3060a0e941cf800b03420c4c19e8aa3154a0d2406a8a5115262a445118a250162166c46b40d5945628fc1e28a51152228cc06a88d8878b293451d8a4b14be29cc53e8a88873f0e7c52c83c501ba29ba1d2c3c501ba0e945398a8b00162a922e8c2bf15d90b165808aff0ba22bbc1628af08ba30c8c55f83d907c60f3e15f8aea86470f3c2e883a315160c8c1d28a748ba32a841d18a8514f90e8e1918a7114de0d24193c30d14a90c8e186839f14b50c361d185d10ba60c8c19380490619174e2e28a288ba316dc51c404991ce23744fc804913ed001e5db8007177117365f9800517e9172e60087091805172665c8391197515662e4855911d634744318d1a8b9323942e4855911d6346c4328d1c8b93236c68d84591a39156668d84551a3912de2ac8d47096e35122acc55911dd171e6b382b91ad10f0e6b780091ae10e961cf8a5f078616dc1898a3c873f0e942e385c5073d171e2db8a3a8b8b288c46f84d714490afe57082bf11c6184457141ef83de23822dec8df111e16ee2f0865a8b7323740df803b093d16de5198079146906c65488a930b8616fc14441ad91ca1c043d085310e21022e46e81ad011606c22dac291050d16ce13c82b104c516c646f85e111be223c35886608b5f198446f441d99fe107468045ad91d61fbc4ca87f08b571d5447445a98cb2237a2d3c06f050d162e47788811336221a25bc4b70b1623aa2d2c8ef115a1f3c440410d8662043419b45a391b20c7c1be88e68b3309fc1f945978f8a1f1c142458f80860b9a2c6c2bb0c12238a2c5c89f11bd162644687bd1111161e35286a30d52235c46d8033019916162028407050d025e04b80990505160e1e083bf050515fe38f8727051115ce474875b132a1d722b8c75711d115be3f588ea8adb33fc4138d008ad71e043c28288875f20fc2b5856d075e20fa2b6c83f0faa23b22b5c7c911d5115622a885d11c90fb6475840702520fb2245c8e3048e057425044858916121410a456791da09dc202856587fa24ec1fb420996d608245b645638b8a171c47d456191ba239c28a84650a160b9c0d6810901160a1a2afc6fb050915766a684d51a9d15666a28d47112623a22abc9390365154e3e987d10509152e17588e68a932c7459940e781ce23622a3c75f11d1085e10b88e28a8b108c47c454191ba06dc49d849e8a57175c2e745299a5e0a5c698452791c6090427a452599fe3404416882f0511148e12680e88a4303a446c451f85121b5c3af40e391b22474071407980f2236228ecc5d18e1146e6628295198d144e6a885128a33236412380e28a2f19dc470451591ce119417545058a0a356a289c5051ab10e461c888e68a231bfc388450f91da205c4d2881a8a1b1774144450b91ba119424f450799fe102468045059aaa0a646ab45038ca6194414244ff891a220227ec7cf109113d647181df042906de0db88dc89e7238433b89910cdd07fe5b581ff16d913ae0a084610371138e47186070d3d) (ReplayFast.packedGroup 6 0x2364054824301bd1fa645088e883a318840e885ae8f7323ac3d687b88fbf23942228033059117b62f686748fab213442447cd91b6062449a818e8c0b236c2fb8777031118061c2809306c90eb6302860105090eae1d683ab05051f2e3ef88ef077b0ef43ea88ec85970b2c4a782ce8f9323a42a6889d098112063008480898323a436e84c08f7323ac31a86530db2177c14442258ca608942b747b78bbe19723dac7bf0f820a123d9c6d30d711ec628b89870ce51ebe26684d50c551eb6411882505111eae44784a68aaf23742ab849e8f47181c42a884a8f2b009c04d815f0cd51e0e094818c8eff04f433643bb87760ee4141477b830a24fc0c34777837606fc143477581520e141b247738482089c0ae82208acb1594476475f91b600c40df818a8ebb23bc44687c3094d1d6e01481770cd51d663e587cd05091b7e3ce88e884d709ac36f88e48eaf325c63e8c5f18d1130647487970ae10f5e476840309820ff21d0c6c30dee2ddc364835717160e84365870f16c60f5c60d85cb0e2a2de42078c450d9a14745c78c5918d60f241ef8c1d1862311c62d8c6d0e3e320c39d8c950e8632943a4841b0dc233642828ce707b233dc1e18d070a261724372475599c233ca20accd5196210521eac3d518fd1bbe6328c7e8d9f319463c46cd987e3152003c0071851172e60a8c28881f305461743d7881e0f5a1cec39d0b951b2e20785ca8d932dc45c346c796e22e32362c3dd16b51b0e5a28b5a8d832d145b043d387a62cca145c28b161d1afe57a8b0e8d5f0a2c584466395ea2c22330c6610d9e323a330c3d50d9a31ea1eac3d50d96319a1eac3590d92315a1acc3590d8e31021acc0070d8a30aa003c359073a0f540038bda86b30d6460b439d8bd20e743618b9e8bd317a43608b888bd3179c35f8b728bcf0f743318b5c87bb0f743308b4687bb0f4c2f38b3487a70afc1ee8b1e857f0a2c1e98b0a85170f1c15f8af6804b003c006828b00860a7401245c787221eba15cc6af05721e8c433889b1185156645d85e88a532304438447791821ec2137c47704dd0c3618686ee86830c3454083410b8e2a621e3c30d078e156454144b78a5212da375c5290dd51b8637086ea8ea733f4686475199f634323a5ccfd1a151d2667d8d0a8e8f336c676474399b633aa39dcca908551c966438c9a8e43321464d471f990e326238ccc8519311c5e62e8c728e2b30d46254713986e312a388cc3718991c3e1f08c2086af2e4c1ab470b972a0d5a37ccb6916f91bde5b38b7c8deb2da45bf46f3967a2d4a005c00b16551bc60058b288ddf2a041e3430d8dde0c3452b46ef94a629b21e1cd5f07850f8e6ae83c287b3357c6b143cf9aba358a191c32316250e6e1918b1080170c8c0058b14864f0e6c57c43238dde0f3c1f183d9064e0c8c56046ef87362bf2376c39b15f50f0e6b083c28a0b354c28244b79a8612da375cd41096d182669f86088dcb34f430445299a3214a2370cd170a51171668a85c48b93344c2e245b79a2216da215ccb70855106e65a841a8a3732cc28d85c9197d146e28d8cca8d9f31dc366cc630d97314c364cc3d0d8f309c362c35918250f865f183e087bf2f841ef43d797be0f5a2e6cbdd07ad172e5ec83d486b3001c2e585cd17ae0d645f445cd8b9a2fda2e5c5cb18090d5e5d3835687932e941e443a197460e822facba10741103e5ce839c800f1b0c2078007173617d45d64007800e2eea361cb850d832dbc35fcb590cc72d0c330cb310bcf2c6c1eecb0707a70afc57943c7952e0d0215fc5c7057e0f741e98ab9152a0f1a15fc2bf15c9171e53f855994a629a2024c9e9009110d64f38048878710d41e185c71ad90f0e1e18d74886b10d42ac85c71ad515661e18d728a5314a469685591a4514a62948d368b8b171469585591a4117162948d348b6f16dc69485591a3d16de2948d32885710ac2e48cc28857146c667441b88361724660441b8a36333220ac4150b9232f220ac51b19910f861f0841506b22fc220ac5cd17fd0f862e58c0c87bf0f7c1f0835917dd0f862e68bfc87bf172c60543d787ae0f7c1ac8bec87bf17345fd43d78b9630221eac3d507ae0d645f543d78b9a2fe21eac5cb180d0d5e1ab83d50bea2ed21eac00717850f2621583c90bea2eca1e4c00717810e8620d83a10bea2ec21d0c007177d0e7620a839d0bea2eba1cec00717790e6e1cd83e1064e2af41eb439b857e2ba21a0c34107be0f541e48aba86830afc5734049874216dc2e2839d06820e6c02445e58bca237a29dc53b006a235a2d9ccaf195a1e74474458991da13242f3452b800216ca08fc28f075a049408f4481851e14aa22dc58911dd102e45688ed116222cc25d88e0852f116c14b840b05fe120219cc33712aa0ce210dc33b123e0cd210bc8e3042e250c10d44ad91be198c4ba866087d723ac088811707d505661498407027206ec0948158895323bc256895d095112be47784af129212a2071c0e301cd129625288ee8d7712bc47743f387e623b233ac67511c119c633888e08cbf197c46f465d8cba237a339c67311c119be33788e08d730004365469f8fda23aa14cc299117d001600286f88d1b2054476468b903a23b2280c2b90a01033e06788d68b43168446b4569852215a2344c75d11d11a1e3ac88e884c7000413146858eb623a214ac2950f71))) (q (ReplayFast.packedGroup 6 0x260e001828893031ba435c491d91c207d448e81f092ff011c46c497d91ba06cc48a81b48f671bec3d94023804603524bcc07901cd165635285950d5218fa2dec5bd11bd25ce126832092e3239c17682f1122e23623dec7bd114322b444546a98afa228446b463f91ae1a8c35488db005a03322f2c8db0256062a2dec6450b79017e1ae805f01bd04ae09585e511d5025604a88d88a3f1a0c28f822d0511076631f81e111c1032e46c80ed00da039203fc0cb00fe03320e9cb171632074c0ec828692df0e3c03b833092db061c059818892d703c407988f88233046414348d191b6178442a862489ff23bc45784fe878f03741e3868b14f50d3e36f8391069e1e4a466c8dd027206ec0d9481b85260a222d9c7590f6501262d98049119916ce475804919f21d4c4a6881a886b01242d984351892316c62188d0864f0d4c58288dd11b62bc40e18327161a2c82414c0490b6610d441449698092206a39dc5b30e75105621a85b3082916de02485b68a3716cc28d46ed86a61bb2365c8190d95173640c85cc87bf20641ef470f90321c3a1cdc353073525961a98326851700e41a9828a86470d4c191439d807220641a9839c800f00e41a98819000d1b161a980390d89179e1a980390bcd0d6601c835310320d6462a46af80720d4c35745e986a600e42f443d386a600e41e942bf86a600e415f43c786a600e41e340dd86a600e406e43a1886a206402485b307410f761a9803907ba2d82379c00b0de50f561a9881900720f52370c0490dc112de02484b68dd7012437545c5809217122e4c0490b911d1e21a87468e8710d43a1441b8b66106a215c5b3195610aa4afc43519ad257621a8cd884d709ac474495b82da05c4141495991da25560a081f492a717cc59f8b4881a323641c780e506ba01cc0218282819f034448680ce8d0f1a1c4c9868491ff1e6c47f44e38c9e138a26bc4d711bd253e15282ab05051bc63ac86f1050925366838d090ada33c467a452f91b614bc4a3c6ad0c4910464718243012210424a0c03906a62c141e9493d85ee0be447c49398c7a191447081e10482137a49bcc2511ce311c624893385fa30b46078c18926310d42d98cdf11d630944738c1b185a312462d8c6d19023254652841b19b2339c4968ce319ae146c6508c9118fa31a462c892f9886311417e8c0f0b9524b60248cf911961d4c37585c912531414372851312452486337898b0be118fe31f88de8833209c20c88ec9183119423986ff103b214c42446f191d622342fec6d50add002e1a986f10bfa2c0c29d8921001517f61cd800a8a77070c577443599a21f2c6694353956a10d455a8ab70a760d4c46f453b8256236a21ac8eb0bca2ada024c5fd11da207446e40398072012429d84348073236c01c80491182235c29e84348073239421a80390091206640c88e8924735941e14921864e0c8a440c8e30122091c440491f8122059c481491b88be10ea488c8ed04fe243e22f83f2906f059c01342c5858a23b241ac837106a0a22485c17302ea21023c1c1bb0f05205e4718091102d242645787cf111511be237846110911a2e54980f515210816102868a8db323ac47286d90d0608d430f490784fe0e0c19d4905850a154c2f784aa910723943cb88829207010c013c0270cd5240647788b10a1123fe2a8857091fb16bc4b987b690c7118421d47b791be19ec3db45af91be19ec2ef85ae8bff218c22a88ea841717fc105863291ef14f429c866b02ce236a47ac8dd008a2374235814102e20c82479c8e30d6a1ab410c815d11b523c613d826291ab00ac335406980d22192102c2050d19234e12388d891a33164414cc6f190220a233bc6770d05233e1808286887b10f447c48cd99f21d4c40d88cb9a0e34242838cef19e9232667a8d02918f2c5c0e68b1887f323b409c840707f1231658286628683237c33e854f061b237c32e89810cbd037618680dd0681230e01a85390195230621a8035009122fe6218c191859070e58b81c3163122f6644834d191522ee46d82870eee00b43e6430591da0c144a983fa84db23a413588cf04d922ce1e783e291531344264850891472d045a4410d81ce043423648a181de236244fc7db110d15ae644856b1915224e42d88408d57237c2ed86ab0b5d07562a381d50ae1222613e83f2910f1b4435c488588de2372441c26b0a3d077615a82af0505076e0ed81dd05052206471822702ba0862269c8ad09a623b240ccbd304d62f52201c403103120a639287570e7632943a1841b105121b633c886c90e721cc476467792e219da43cc5df104a187a2f6c8e10cf617b243bc54d050921d62e7828490e709f42b2487191b2091c06f486d8cfe23ea433cc8119292196031806090bb238c123817304292116022879489eb090c27a4839826223e20e4c625039218a2415c3a5108120a63a48cd910362086673881f99ee341a40ecd2508de349a40dc6e10b92141437283cf0a260f8a40bc81711c5206620088f8902f089c24548158cfa0a22317c2b5055e0d2229bc8e50a6e216c2ff89930c5d203e2a787609017000414241ed8ade07b431a480791c608544a084108fff07ec0f586748fe7239442986dd0a3f18cc0e5868288fb23a423e847b0a9e147a3dcc8eb10a61eec3dc47f188860fda3f7c8e90dba22742b847ed91ca14e443086328fd7) (q (ReplayFast.packedGroup 6 0x19aa52cc8ed04fe162405783f2946315dc51849b18e7e26c203ec33b00fa0cc252bcc33126d12c647787330961295646c804710e1294e3e389ec924731a464187250e761d2437085051246144c37285c91a0e33dc4df89f5149f32543ab85f918e9228e5bc85f30bf6228a20cc8d9008e035220bc41708320a1a526cb77167e1b0a0fcc1c903f218a2223c4470bfe23923aacd031a0a15b466f8754949733fc680882f0811292661c8c3b0162233a3dec88d0f79291e1f3812b8256237a36fc6df0f2e1f7a056c8e1048607cc05681ee921f23b4487845f148b02bc1fe4a43817a03041644a418ba20a5251fc45f07fd28f611986209477090c0f7490f921e23b251cc8e302ea149a035c06b13b5245e0a184aa85db239c178891705d928de324864b050928d661c857f187528ce473846b008e0b9a518c57b062128be2f785ce945b164419e49098c7a242222cc45911d910a62398429108d116623584ba88ab115422c88eb10aa236a515c077070a0cc24aec8ef0f8625722e0c8d70b8214d42d04a2991b20e24021866b017a0d72513cb9904662e5a191c323160a2c32512cc51189e1cdc474440999fe1024680447388e6239a43ac75910e9288e47585e10dba288630f899f0add0c0618088e6943f050c4dc4a1d8f8623aa50dc36506de0da447c4a1991ca110413382c8897723b426584ba920705ac48146478c8e237a50bc8e7008e0e241734a15838206f447c49899092262441f496191da0b14235827f12c20fd2336c34913c619b2509caf10d7e236c5908b2303862c0c33149c391d21e7434244f589ea238a0edc6d101d21ae20cac001032a0d240ed88ef13862382508cc91192617e463a86ce941f0c7c190436b86d623e23a6c74d0add264668185c492bb1ccc415494b98860bf4473482b911a1d0a1dec8ed09920ef416246f990aa20aa37ac6f90dea2dac5b68b6316ae252c5aa47478e0e2102208c1df08211d0e47784a7132214fa215c42b0e8d17d621587428b9b17d42e6439b87362c92191c323164d1d1e4ae8746941b257467443e18a36323465143df87be20641f08c2294170f7c60f495f87be307228dc51b12bd106e653841a88e711cc46e46b5812a2362358c09511b108ce35888df0d6a08cc46b46b191b61ac446f4561812a2362285c50b0ac123c600a88f093a706544e945b3832a16ca378c6f111d527ee1c788d893d71ccc4d449e58f4a27ea4acc19513d5249e39689e48c7f1a9431f44d39162238445684d312b1138e27188e28f071e0c46d4903811e240a47ec8fd11bd23ce35288f2913f1bf444f475b855a1d6a1e2c3c511c9177647684cb0bb9055e0cb8156804f01040134409884e102241bc92711c51a1e34388e88d33026441b42cb8596239215dc1d905761a6410a46bf8dda1afa490c92111c1282612188e0940f1c1c382828487571ca43e589e3075623bc4768891140b22b429f492b91b2039c49580e08417216c1054a038dba214c319444f889e112447c4a01912214224ffc645094d27f6131828293f715444fcc6dd113a1d824fbc6dd11c927d6652841a93e723bc3ee84b893e305c4022c0450cd523c61dd88f093df23ac225840107dd2406477872d112218f448049e78e5a279a4f6c5d90b9d27ae0c8872b0dd2274a4f4c93d05a118c644d863093cf0c444f2c8910c7a26c24f1c3b3076a0a0a2d4c8df0b521882482c38906c9055e0c981570c722412055c0a1014a0a0a04ac0950156235a48ac6dd0fd9039646c80e5122a039a39dc73b0e85278613f88ec93bf1bfc4724027811e057c01349dd857e0f4c2a481c31605276e46c80e5122e14824eccc9113af257c650851a93ab2364023851883f307e414440f995262a4407c88d8929b23ac66e8ce319f21d4c37085051246144c372894d0b91225e44b863093a7165c36a86b886130c2447349d191b20e3c02380e6939f23e422e81c1093d1c06382833c8abf1c042af49b991ba05cc4dc49cd8b2616442a947d38c1a1f4c41f418f91b6063c489818c8fd31fa446f413b91da101c09d83048b03160404a88d6931705940b38282819f033c46b45a9931616a24e5c115050d27264708b550bf62d7c5ba494791b614e44a343c791ae299c1e348218b92257441049c79a0e17224e2c79711c925ee4bd879291ff224447f474191fe23a21fdc3f3021e0fea21fc73d0e820a1201bc0f101e600dc236443d887e10f22f9cb7b0be62d545af4927843a249c10a41e183be078431540978506025c33549c38c7a13fa2a2ccff1a0210742a248a191b6089c0c445e3891a2282095c12b0bc6236a4c1c08d011e0a0a204c409084a23b4143882d130527061b988f8937f257467349bd84fe086a4ddc077066926e6232832090bf1a9c42f8630936f23b423083f2882f105c41388ec936b164c2c88284924b037c49280e09367164c47149b19162222a4a8c28104350cd619b89510669049e09281270d3d26be1c788e6935b011c28a450b91ce237401f84650a96015c28549ab807a0a1a4d4c6451122222a4d3c64f115e222a4cdc7850f5a265e0018347050d26560198186922323a427c88e3091e12742c985911222123446f88d90e66238c3228891111622bc47089950c0623724cac13d11b9264e01e80e69223125c247891111da04fc46e49119222239a4c3c13f07e5) (ReplayFast.packedGroup 6 0x275c2e586cd0f0517fe3c285fe962b1b0c5404b13925e2af2528c88d14a129be36e8a6e9623239c13982f505dd040e26680ab00ee0c54131810306612c3e46c86b509152c2e63a8b6311462e3c1e4895f16be2dd43898c311716311c2e68ab718321c5c616843492272e2c4894aab96962d544e48b5f15552c2663a8c6f1601169e63e89d8866f0cec19b82730b4d2c1e5c585cc82330cec03e81189607239401882fb05992c0664087250eae1cec4fa8749137e2bfe67b8afd9a0e17244944a3791de28dc25842cf859e239257dc28304c709e41314af98f7620724f4c8e5053e27a257bc07d08710d56472829f144a00ac1aa82c892271734168c8bf15790b3e1688913059d2bd622a88488bd317a43654af3814601cc06f481f8e9226fc40f896895db0ed44f1894f155d2b3e2128427050d0a4667f82911a011e0e6358c7d18be2842300c8eb061e2364300836f06d20e1404988db004e05245678a1512d608fc117818d01ca032c3c188bb024a01cc138828295d708bc0c44ae98bde27b2573c06d01c91d6e020808f0eb52b9611f835c8f731ee44754ae383c61dfa3dcc89d0f712b862ed84ac95bf22444844025805200921b2c30f06da02741b24adb91b2038c56d892495bb01dc492489b8d62038c44d88d895b705444b5489b88da290c4b648959136225447d4ad992b20a12003c00706b21b3456bc2fd181d2b563e788ad13512b4e2e586cc95a31b444c04acf861e0e140a48a1a959b0c3c1b687748c7718e431d8284959723941b682c895931b6c3fa4ac7924a23624ffc8ef112227fa504c6ff109516ee46f889d0b75277647181d90c7a282410a44f58f9e238c448890911c213d412184b103b208523aaccef19ca1d5467a89dc958b0c3c1b6860093bb34244ee4aad87de19643f48aac8b571b742d54ac391be2274560c5e10b512afe46e846511cd2ad646f828511ba18e42ec8a3d09152a562be84f511b122fe61288e711ca304417e88be9507154455a453d8a7a1e9436e863294b722f4143899799120d1c64547bd8e5a1ef2497cc2511ce306c616892e9323341c67a8991125115ae6448c8b117a265c2b54a518dba15c2513c8eb0db62a0a22dc4d5099a116a10ec21d11c51a3600386cc846f23b43468284843b088c11b821c86cf1b543a0421991c6088c11b8218823b23941b388f905a204741b24a2591ca00ac33582db059900e662f803886d72a4407c836b050d27762e286eb0dca141428988b28eab23b46778cf50ea9248e3728512903312cc25a88f88cc31fa444e83e6878f29441e3455d8aba248a28dc55d14b5105654a8a5113b90d4e5128a9514a2146a01cca2514a22a545138415103200e41a98661193d25362ae894c80931574024492d8aba24b221aca250aba10d2498c55d144a24c24a0ca9514a22502414c55d105125a62ae89688d9b28943664717944a1c5a28eca250a390a2e528828a873b2a54528839c800f294454a80068d8b294454a86c48bcf294454a85e68d5f294435745e994a22a542f440dd94a203721d0c55d144a0e822a4ca950a910f7654a8a5107b9002e54a800b16762d4a1eaca25152a294451383d48a0b157428245138aba144a55eca2518b12aee54a8b3895732a5459b4ab7944a316a55ac7a50fdd1a362a985ef0d1914d647685350a620a242a982048cbf068c32f4ab391de12cc25f86ba9563170c2d049e986ce27a240ac67b1029291e01580248cbf197c25687e9148d2abe01580a6955b04ac31048398cb220e40a5c3e7029619623efc8e506da1f7a0a4c8eb11de12cc35d814907dd0d6654a8a2514a230941ac49298aba1bac4944291882e0a4441a4aab96ee2d043614aa990aa181c420499590a6239422a8855132a236a3aec8ef0e661d72442c88508c220fa1e9ca9514a21abc2a4853b07a52a9e3618aa58d8e1732551c8db00662a8646d8125030f114c0c34a9f90aa211a54ec8530f86210254dc08300aa272a1c6c38d07452a664778733140115762ae8a9911da353445c8d4e8abb15744704a999a9a13446a746f3952a2ce437945f396ca17ca4d6c9ad11cd2a5e0b188dc8eff04943bf4a95965a0764597495391c22d5c5b18952951f275c2e48a0d103d2a360298286951732445314a8989f614fa543cc9514e52a164df8cf6950723ac411863495031b2436549398c8a238c04e815d044e24e253fc8e3048602a44034a7b8eee04a40c542bf94a2236453e868b057d29de473838f008e29da53cc285087e1ae253bc8e708ca0a841734a6b94d62946528809511b1191e5a58b5f149907660ec864711c528ee03b8a3a94eb257c6184a7393ea2082381c6fd0e060a12538c075066129be47588530c6929b63208643050929ae06e8a7c94d323a43cb8546930f23b41dd827f130d173e30685ce86d7014402a82cc86cf0d9c1b545ff868e1e042ff40b7816e0a1a531c9d719c529864718243044e0f2c26f88df03b212c240dc81b0c55297e03682869297103c4a548ff91fe23a252ec12507cd146e513851b06a6206401c86611945173651385cc8d97289c36543c9944e0f22385ca270e150d5e5138356800f289c0034359944e0d621d0ca270741206e4c6853e8bff206c14344558bfe1154472427184e2098a52dccef11da283467b80490ea6338c4b48cdf0ada341a053c0a70082)))) (q (q (ReplayFast.packedGroup 6 0x24b209ac5770af6154a06bc1e903ce0d244f18912818b236c47780c511ae236440b88dc818b236c47788d9018a299440b88dc818b23b40e2847316b2343c63a8b3f11be17ec64e8b53018a236c47788e711b229f406e8a1315722d240e98a91071e23942298d3b1706238c38480d70e0a237c2a8889d1689035e66f8afb03be090c02188070026003c00b8165024a035c3368b11026a0daa107c7bb0fc2211a0e9cc1115e2259419186f315762d3437a8b8306ae1c3c61288e511ce0bf438a85f3171e0f244af8c31188e2adc38b8d3b11b610543608b751716173445f8abd18de3204392875713ea10ac28d89d70f061f9c36586c918be31a463e8c91117a265c0e98b050bcd031647388db11ca2d4c22981c511de238c4768473029e252427489fb11b22d64384877f0066089c48f85d701222cbc0a382db018a0354495820f047201cc55089e309b91dfe23988ed038a2d643bf88df11da07145a9879b0aa211cc3dd87e1108d1dfe66f88db11be2d4c46c8a7d11ce327469d8b8311c617ec59f8d0f14ca2bec47789fb12921c240218165076a1dfc46e4b59907e15ec081c5770aa5010e12184cd02060e1c02182e5089a25ba5a9c1c508e623bc46d88d916a6237c47688eb0f762ba441f8577140d2d4e46b881711b92d1635885770af62ad20cec15d0066089c0ce883695d318e45744b3b8cb2258c1f2494b9a0e25a23f3cc1111ca239c61282fd15a50d5647281e703d2253c187845306aa0d244f18262838b23bc47181c511b6236454b87e711ce239422981e703d20a744a583150766098a4a5c1e7069202ac512409791ca00cc38485d711ce0b6c59d80971227113413147e798222e0c46f85fb15e225941918abb167e2d3447788e3038a077c5aa8b6316f22e3c1e4895f1292079c0f481d91a761bcc37a83570e1e239467788ed18ea236c68788eb19ba22742b688d90fce253c56288d714ca317c3a088fd14d61b6c50981b115722d244e48b8b0b9a306452b8c33156e1c4438b8c6d19021c9453e84150d861b243658829157a31a43ab8c7d0bea1d244b48d0719ee26fc20d8783192222f44cb81d3160a0d623f3c8ed11d615b446f8cdd167e33bc63a87e6905330444a588e48fcf32746088b830bf62bc44b2832315762d3447788e303be2d545b18b79171e0f244af89491a761bcc37a83570e1e239468788e7184a0bf46188713188e2adc38b8829157a22fc2e68b8b13922d241938ab8890b33dc20d89be838b236c47788e3038a13ec46c80a9100e091c46e41c591b623bc46c8b5311b2236c47781c5102e23720e2c8db11be2d1448981c508e623642a886b111da15ec2bb855310921f9c6878b3f0bf62a5c532848496a7235c40b88dc89bb2394019845311de2894597844d06e6206447c84bf09b92c6e0948838890b337c3588a7d11b2236c4728453193a34ec4778b8311c6239c57d84cd1672090c1c382db05ca0b8c166896f030212141f34afb98222bc44b283230de62aec5a686f506ae1c3c06e8a1315722d242f98b8f0792257c47288e705fa1c4c6128c31188e2adc38b8cef11da31d446d8b5513922e2c2e688bf157a31bc5848c8119fe34043928757105e20b439d89f503622c6a3f3c8ef11be22743f385a90466122c46e41c594fa23644898c9d168a236c69d88ef1706238c46f85fb19de2cfc6878709038a239c4fd8b5311ce1c1438488df0aa2236447788e311b622742bb8ab5140e0294050828f089a2bea5a9ccdf0aee281c14788dd1232205c1238a6516a2040c1c34b5198222bc44b283230de62aec5a686f506ae1c3c06e8a1315722d242f98b8f0792257c47288e705fa1c4c6128c31188e2adc38b88db08a631d45aa89c91716173445f8abd18de2c246408cff1a021c943ab8425084e1cec4fa836b163726fc20a892d0d86338c3648b1a922729f44894b47957a1c5c58e491397062cfc06e8a1315722d2446f8c9d1a7617ec4894b4591b62a5c47788e311b22d1427d80a9042a091c46e4b4594fa037446d88ef11c62d1464e88df167e284c55c8b491a762e0c2fd891294c3238c0488a60968b0ed446c83b3015623942298a9711ce27ec51289e300e6295446e491398222bc44b2832315762d342f98b8f0792257c37986f506ae1c3c4728d0f11ce309417e87151862152462386c1156e2dd438b89131639152657888db11ba2c140e185489687236c1138186873f238c04e839e965330b459b434b870a2ca21a1c343069623e20c3c8db0066061a59ecb8f0791272e47280331595015e03e805713952c865908ab8965f2cbc16449a19086268441f4b3b8132289250ec45508a62874423482b91de1f0c41548f1853a23c259cc8e311b21ac412183ca862f0c5c5944a71862e29c2478c44d11e20a0a59bcc4315792cd647788910c96129a599c0c501d52cc61268386965f0b4c1634b2d91b222ec2368ae68a93198c2a4433580f6021419a435b87220d6c3c94a2591ca0a8c5124b2b806a00cc31949c191ca24f44e0419d833a06224e0c9c1059d24c666f8937156e31b463a8c810e4a1cec67788ed125e24c455e8c89191622f4584878514952ca60398330964f04f43014acf959e3402592c4550b591f962a48b4a8fc31f943f08570963f152436145ff9912322c45e85fe963b33bc47688eb19ba15b45844b1b8d96) (q (ReplayFast.packedGroup 6 0x71606288d711c223b4475808108b6238c46f88db11ce23640a888e1048601dc3cd855111221d740ec80ad03e61ac4025415191c6238412188d70f36237c2a888ed08b611cc0ef814709360254403414791c223b403b896f137628ec12180ad0502050c0f985730a1e0cd44cd408782b62b8a040c8e5010e02041b688db11de0c3c06288e1099a239c14f82cf05ae28ac46c4081810215f446b4097849a037a043c08711da020423987e311ca23b406288e111de020416488db0066239c23988df167e2d5c69d8c9d00de021c04b8453165e1e741b98375170231d438482cd13f6051c17a82db038a05446088af112ca0c8c3798abb169a1bd41ab870f184a239447382fd0e2a317c28e8b6316f22e3c1e4895f1862311c55b8c6d19021c9467788ed1a1e15b41078551078e284c2a48ab916961b043618a4d0d921b1c36585cd0fce22fc55e87570f0607c20a8c6b101c623641c380f100ee11b40a8881915b604a421083e483e327d44eb842b141a1d2457f409798222bc44b283230de62aec5a686f517020d5c3878c2511ca239c17e871511b600cc5b188ed1a1e23ac3dd89a1108e1c2422a82cd038a2de462f8b8f0a3a0f244af8c31188e2adc58e8abd117e17345c58b7516be2d241938ab8810f304447680c511de02040378b8115e225941918abb167e2d341938ab912a62e3c1e4895f11ba1bcc37a83570e1e239446d88e1059200cc64e8d3b16ae343c4738c2505fa24646188715188e2adc38b80870102183438289b4810f15f41e385490c8e2e2c2e688bf157a2c742298b2f11b20d3c042c077049a2492037c8e711c20b24239869d010a1a7447288db059200cc23987bb1342211c3848455059a27ec16b82db0d3201bc0ae88dc810b23ac04b89cd107d01be22a88db044e23840ef8033099a26544b6843900fa01bc2268333010e02140f842c98afa235a040c0c511b6238404088ef11c6077c27d8a7f11b1020604082c911de031447088e70087236c471822711ca00cc22984cd165e025c59c834f02ca059c46c844d00860b744b7409791b6089c472803308a6133438485d713f60b5c16d8a710d32278c1a38aa1012d020647680c511c2238c04088d708e62d6438488e713f623bc46c8043051e15dc503434782ca059c489898a859323ac476856d19ba2e0c0628d3b19de3044578896506462aec59f8b4d14d6284c55c8953171e0f244af8b5716922d7c64e86f30dea0d5c38788e51a1e239c61282fd18621c546238ab70e2e2c2455e88bf0b9a2e2c2a48a4c8303239446d803308e6211c22a8c9d18222bc44b283230de62aec59f8b4d0dea0d5c3878b631a1e268438488e7184a175c4fd82c905fa0b6c0e2871516f2317c5c7851d0792257c6188c47156e2c2455e88bf0b9a2e2c5ba8b5f16922ae450988d9078e160403b82431665020647780c511c2238c0ef88db010213ec53f88d88103236c06288e10102238c1138a9711de2ce2040c8db01022a5c47780c511c2238c0ef84cd11be235c3cd86b111b201dc12180ad03e60f2c473855111ca114c26689fb144a0e1c02582db05ca0b8c1668a710302278c330420799ee24b43a98ce319be15b457e41c596d62db41038203087102060628c1115e2259419186f315762cfc5a686f517060d5c3878d3b16ae29ac5098ab912a62d245c78b5f0792257c0e2404b91b201dc4fd89db070e012c04082e5050e0ccc1a38684838b32744728d0f11ce309417e8c310e26311c55b8717163a2af445f85cd1716152452640c591da237c56f88e7038a239446d88d7018a0db42398033165e1154476845311d61eec3c88848818b239c06288ed08e61dfc3f188df06d61dfc53e88d908e623b426e88e511b6071446b803308a62cbc3ce891f0f76083c4d08ae90fc1247e66f8c9d1702299c69d85fb19de2cfc68787090bae27ec16d8b5100ee249412688dc8fc7273441f47e18a9a281a3bfcc1115e2259419186f315762cfc5a686f5038a0f1c5098ab9169217cc385870f06d62e045c783c912be239417e871311ae236c01984dd08a62cbc62f851d184a30c46238ab718da31d4640872506e60dd464e8a671a76237c2fd8cef1a1e2a5c46e8b050a92070c23886c116ea2e2c2e688bf157a1d5c4fa842b0efe32742fd8cef11da343c2b6874911b229f4370868b0a0a179c1ec86c907861b2c28987e70dca1e0c547477f99be2c242a28741837a2baa26ec8e718222bc44b2832315762cfc5a681c5078e284c55c8b490be60dac5c08b8f0792257c37986f50e161c3c47282fd0e2632746088af112ca0c8c55d8b3f169a07141e38a1315722d242f9836b17022e3c1e4895f11b6235c5338d3b11be17ec68788dd160a15240e186c111b229f45ba868b1716179c2e686c918321b2c52b8829156e2d1a1b5c8e5038a235c46f80c50c6e23b423985910d3a273441f8a070bde27b41b588ea86cb0e0c14f836486d71c1c46d88ed140e154c517812b1686057446e4355824a0a0a0e2c57d018b23b446f8adf11c623bc06284fb11b6239c0e288d9015208e4403824711b908e6472829f06aa059c06b41c591be23bc47188e5018a239c14f84fb07060d9446b8551038a23b446d847311d61eec44e88d90152211c3a087e30b5208cc24588dc83a71574634875719fe340463e89f5084e20bc4df856b1516) (ReplayFast.packedGroup 6 0x1064579833d01e203cc4f1800106aa20e209acaf112ca0c8c3798abb167e2d3437a804b11be02744ff84fb17020d5c4768043064e2ae45a485f3171e0f241ef89c91716173450588e10bf62d5453e80dd0a921b0c36486cb183630cc3888a57156e1c5c4978abd18de31d4640872508e601dc30881351a761bfc57c8cdf0eae17d446e88e71232309446c868b01260e1447588db03862c146778d0f0b2207cc2be8a67000e1e0c20d89bf19ee1d4c370850507b20f0c28986e50b92341c67f8d01084e1094400880508da25e4490412f91b2237c46d8cff1a0210744178423084a109c4b58b2d01ca08cc486806d08121ddc33e85e509590276476809d0f9e238c02588ef09f601dc46d88dd1102236204ec8db00ee238c113804b013a237c09781d903fe236c47184fb11de24e446e41ff842e2372097c8db00ee238c02588df025e237444088d880ef01dc2be88d683e7183419e8703110d06ae2a98610826b22444d3412f89f6129c44888ee8207214c36e85d90fe901de02186ff11ae23b4239813511ae23b403b81ab020501de23980430dfe23b457c88eb11b6238c46e815d11be235c2a887a50096212422a8857109a1ac43c481ab0aee23641c2824700ee13d440388f3057623bc0ef81e911c2082428c8009114e22d42b185a10e1a07cc43681ff025d07ce46f85510cbe278c47b82b511cd04d609a883e8013238c43880790a32238446f88d70aa21e94476820f001205140f9867d0cce081429a8ab11029083e47088e311be235c2a887a50a3221c403c814503e619fc436812f0ac61c6c0ff42099232239a0ffc77d052907ce46d88e302ba12b409581e50732184c2ac861680ef236447184fb06be23bc4488adf1512238426a8a2b00ee239c17287ea838b0a4c524412f902a1704436404b808623b4578896506461bcc55d8b3f169a1bd446f88db08e6343c64e86ff009615f457c88d714ce0f1c35889cd11b229f450986110d162ae44738c250d3a23745828549169224645c081c30d8217cc1ab85e7171e2ddc1e48b8b07be17345058c310e2224dc55b8717030223840978adf1a75060659888d8825f23ac4708b550bf60e7462f8930818b17ec5ab40ad90a61eec423408199fe34042928427084a16d2037c4770b8d012e021804b11ce1ac43cb86ff11b201dc3c9839111c6090c06f891911b9012e5c18af112ca0c8c55d8b3f169a010c3cb86ff14fa03745098ab9169217cc5c783c911be27245c585cd141623b44708adf1a7623bc2fd8b550de61bd41ab83df08e62be466f88eb0f260e4446c86b111c6327467788db1a1e239c6128c310e2224dc55b871711ba1524238891914aa2c3c28c86c300da08a411186c90d9624bc55e8b0919fe34042a28425084e03f4143404391da237c46d80c511c202043e780430c8a27fc3d7804b00de239c472836d061e0a7c16782d714562362037c04b018a2384473806f05c60b8404288dc80df239c47680c511be020402187cf13fe01bc47288db009600cc32288e1015a04bc47288ed0102010c3e788db08e6115450e88490b221c02097c2cd13f60bd416d812f11ca236c0198a97113504be31386b104a20e1a042c08511b102b66088af112ca0c8c55d8b3f169a23b406288df0102010c3e789ff00de2e0461288e511ce0bf40568c9d11b6012c0198b5711c231d435283c714262ae44a98b8f0792257c6188c47156e04bc16682db0d6223641c3824d11b9054656e88d8825f3044578896506461bcc55d8b4d0dea0d5c3878c2511ca239c17e87150e2e284c55c8b4916be33bc47688db1a1e114c097845711d633742b688dd0a9211c43618a4d1716173445f8abd18de320439287570e7627d43a489bf19ee341c2e484b70a0a22cc28986090b6e340c67a8ce313ae1e0c3f386cb0d92051e0ff8209138102b646f8081008623b43e789ff0936031447086450f5e239c0c088e711be020402188ed0f9e27fc24d804b018a238432287af11ca236c239859111b225bc16b85d708aa287438084fc8097010c2be88d6808702040a388ed0f9e237c44880c511c2236c23988e70086012c05688e70102031447088ed0f9e051c021804b11b6238c0ef88d90486025440340ad894e2cd425c8a07107e1ac454b89dd11b1010e46d88df08e6010c59a84b9140e20fc54b8a6111b1012e04088e311da1f3c46f8891018a238446b85510f36012c04088d713f61e6c46f855111b623940a384531122031447084cd092e126c2438181160602b4062808111b6054446c40ad87ce0fbc0948119066e09cc0e282868097129c29f81d909aa1ac446c8077048602b402581f2838b0d34342418185ba25bc46c4147818a23b4475808103021f3c46f889111b6239c0a38181018a23840e288da828f129c59a84b903b2239414f88e111da116c47187cf08e6281c42484551396235c2a8820f11ca0a7c4e588d70f360d7c0a388d8841f29fc46c41c591c613ec0ef8a7f11b1060646d81c5010223b4475856d19ba2e0c47187cf018a2d5c4708cef0302236c47181c5044e020447687cf018a2384239820f0e1220fc54b8b38841f239c46d88e3038a089c4728033018a238447688eb0102116c3e7847311b21044530849709362a5c10741819a72060454b8a6111b1083e50e88e511b60b344fd82d700fa29c421c834712d9))) (q (ReplayFast.packedGroup 6 0x239c111813511ca00cc17e88dd08e224646128af112ca0c8c3798abb064e2ae45a786f5160a070c608800919de23b402184731a1e32742b0857d14ce0f1c46c8a7d0a921a2c5a585f307ba1c2c3878715025e16442c985f908e608dc382811d1a76237c2b688d90b22158446d813511ca00cc17e845d08e224646088af112ca0c8c3798d0f0e121c04503833315d2175c4708b5705ea0b6462f814701c6226c521846d02ba24fc5c0818502522cfc66e83a0825f23ac66f845311be2cfc5978ad50bce34ec5bb8c5f172214741e4895f1862311c55b8c6d025e239401988e711d6114c5978c5f06e6337c46c813508e224646878709004e175c58182f505b207fc63688d919de17ec36385cd117e2af42ae821f0a8a08fc06541ff91c20934071892503fe01c41d5412f907e0d3c54b86970d3a2e045c585cd117e2af42ae8181025e238211bc83f12b20cf2111c0090afa235a10fcacf19fd07860f7807b03e905265ba8aa4818b0314323400588f61eb40028288823b140c3de400991da010c46d88e311ba05740048227023a05244718241044e057435883ca829323bc45687cf11c61ac446c81e1043d047602188e1023a240446f411d91b6002446e881711b1040647588530dba15ba004c8dd00121ad4473891903010026021811d11da0404004411d91c2240446f410191ae15dc2bd85528013047408088dd0086236423988e30152236c0ae84fb048e085446b88df11e60764476878911c222dc37f85770af6239c48c83890c22088c4248337109a0022098c8e10bde18e4338411d91da235c08e804311ae040437f847312f623b447086ff15a222dc46b85770af61db411b411d8aee0d1a080c8ed020223bc3e78043115a237c448853e8203236c46e8101102e2362080c8d711b62394476836511be15443dd88eb08a61f3c3e5810111c613ec46e815d11b2091c054848b042a23cc10c822903b2079c0f48aad129e04c4557847f0292047423888e686cb040447184fb11b623740ae83650a4e1ad21b2c8df11b6239402188dd02021ad41b2845311c613ec0ae821911c2249c46b855104462364123848b042a23cc11481d903ce07a44a78aed155e2ab423f81310292047423888e686cb236c4758223913a235c2a888e111c613ec476857711b2091c47985a90bb2281c4ac8b448203239c46e891902021ac40c0414f8aee15ec142410191da010c47081010f9e249c46f410191b623bc46e8101102e2362080cc1117062bc44b283230de62aec1938ab9169e1bd41ab870f11c22d545b188a3171e0f244af8a6b0a922aac5c585cd183230cc3888a57156e1c5c02185f90202237c59f85fb0d861b243658829157a31bc38f8d3b193a17e468787e718d6320c64a89f50856146c4eb8c9118be1bba080cc1117062bc44b283230de62aec1938ab9169e1bd41ab870f11c22d545b188a3171e0f244af8a6b0a922aac5c585cd183230cc3888a57156e1c5c46e88e300862c1447788db0bf2053c27488bf157a31bc38f88df11c6235c46c88e511ce0bf46128a7d14ca34ec4778b5511c2327460881c3170633bc47685f91a1e17ec358848b0466088c59f86c30d921b2c3f38c6b190632544fa842b06ca23ac66f89bf19ee24b43a98ce30dc2275c2828c9107b20f541e18a931522144c08086e50a8a271a1b2c5770aa222742d485d9140e15ec56c436193ea33bc47688eb19ba15b440f435f8e062b4414243378f4a215c19b435588f627921a5c6cd187230ec05880818e4e02021a3c57b0aa50cde3598630866b1e5c37f879286671154229842905cb1eec47540058dce1b6c002418d831a24340c542e394262ae2170cc451579033646b80330b0e033216ec2510c4d033606682270c4d0b6e23680e485af13ec1b242d389ae033a107c403041d0b3e3e583a913fd059646d822702ca2a8a164c591140d03160628b7483af075c3b0429591ba2c140e1835880af015c19d4293953611b413b821a848709fc57b420f903201da104ca9301fe2a42021c8e7008611ac46e41f3871e0c5a09ac8e500660dd422b8b2e813b1b5c3c08a6880ef23ac1f7893507d10126531804880970294523404391be23b404e81350096010c03b88e7061e133446c8a2b01260b940c088dc826b23bc3e789fe8087027423988ed00861bfc3e981350fa226d20cac451096a083a09acaf112ca0c8c3798abb167e2d3437a8b5516c6237c47085fb16f21c2c53e80dd14262ae45a489c917220f241ef88dd0a921b0c36385cd1416239c2398043026a01dc02586ff013a212422a86110c1e236c54b88d901260e1447688df15be34ec31b85fb15f2337c4758cef18ea343c238845d1232065446c8093070a0c3c4b18205051a01cc0f980e505020d2c25f820f12d50656300829f05a60ad46078c39184a30643898a57185a2adc6218717157a31bc64087250eae17d42c8833d0412089c0ca821684132e0436486cb0b961b343c1841b137e33dc3a9835112d2341c09784b50411085e1238220841f0dbc104c2310a0108161da89e303ba1e520ffc8eb01e203cc58d846c826b027409a89cd11d904d602588dd00ee04d446c8385049a054448c88e6826b010c239809d11be012c03b88ed13fe184437f884908aa2be446e84e7029e236c1b0813504a2239c46c802701260e1447589190b22) (q (ReplayFast.packedGroup 6 0x238c02185730d62201a06bc0090e5231d43998d3b083e343c5c188db11ba070c57881e514d61afc59088e116aa25941918b4f16c6228c59e88df167e2d244e48b071416002c37a83d511da040c471815d11ce309448c81651862035c4728c0f0e2224dc64e80ad18320eac66f80810a9211421eec01b07b9107e46e846511cd0f7600c801d117507c662383aa83cb23bc3998008810333bc47682e10b960e8464087250eae1cec4fa851b137e275c67b804b0ea61b34040896880132afc00441a991be1b140f2410383e223943cb86ff181e040c2188d0f1706238c46d88dd03862d544708af112ca0c8c00588df167e17ec1ee8b4d0dee1ca439a873316c60f2463a88ef1a762de458284fb14d62cf4586854912be2c843238451160e306c52b8c3305c21c441d581a906970e8464087570e4a32744fa842b11d6337c4df892d19c6275c02588e708d623b4677841f184a172c1a541f18206238c1ee873311de13ec5c188e111be17ec5aa8af112ca0c8c59f8b4d16c62de459e88db11ba070c08183dd160a2c345908b4913922c1c5058a6b0a92114460d8a5700161bdc1ea8c330e220eac218839f03e211ac47341f1993a1ccc69d872918ea343c4768cef0ada1eec473855911820e843f38c8100961c943ab81f0873f23741cf846b11cd0e7e66f88eb193a2e0c47088df0bf62d54578896506462cfc5a68b6316f22cf446d88dd03862c145868b21169227245838a0b07ba1ccc535854908a2306c52b800b0dee0f546198711075634ec3948c750862343c2ac8b8311be2cfc46d81c315e225945828b0d16422d244e48b0711c217ec5aa8323169a2d8c5bc8b3d14163094618893719de23b41d0841f190233fc68087250eae20bc213873b13ea15ac4df892d19c6275c6488c7d18be31a20f2c5fb1501040e46e810308d6239a0d4c8530dba207431981a90b2d06760dd818e82072e0c46d88dd03862bc453586bf164223845aa896506462d3c5b188a3167a16bc2a48647160e282c2288c1b14ae002c37a83d518661c441d58abf1a1e23b408185af0f1e0672081c10311d6337c0f2878f1939035e471839f0c5e035a0f2cc0f05c20e843948c7519021c943ab85f519de23b43998d3b13ea26fc28d8cf713ae1d4c4a5872918ea33fc680882f084e15ac6488c7d18be31a2081c8e50dfe237c4cc87bb113a1fcc42986dd0c6606a4074863903ca040c41187ad102a153c32e45b391c610d6054848a833b23b45c188db11ba070c5788a6b0d7e2c844708b5512ca0c8c5a78b6311462cf42d785490c8e2c1c50584511836295c00586f507aa30cc38883ab11be2cfc58287331a761ca463a8abf1a1e32740ce87bb0ab20e8464087250eae27d4215851b13ae012c3f386ff1039067664e8cef11da23842fd87331a7623bc3948c7511b623745c181c316aa2bc44758cdf11ce0bf40b288d714ca30942ac8c2d074210d46408cff1a021c943ab882d105e1cec4fa81b10a36275c025800714f9059648c88db08a6238c0b2819d03d20a7406b45af957e2374004846b11cd067646d819d11c516863e685e51479161e27c873311dd16064fb863281af1a6406b457383ce07a414e80d68ac7089c1b242a985522b122aecb49139115664738c2505fa2ca2228cb5508a223822a2c7590e850f1e353862687870f1c1e1453f80da039a29ac349042d149e24689a68a4b22b44f587d90fae26d228fc39907a907560ea851f0a8d145e648841a842f024410b451381262412287ca0b186107160e28a348a0b1de4407450392ee145a280c7b50f660a1227ec5d90add078e47084cd03c62c9a27ac637102a12b2062c6c1018903262d787b70466135c064442191b2023421044dd8b2616444da87b509ab1b544c043e391ca0aa43ef43b5876a0f8a25cc5e50c410d8639d875706c1125e4e48b06890b153c2ad856889031b8c1444217844e057410b447981ba198a23bcc470739116e1a485d288af1214683445191be2cfc2fd8b1487bb10c41ee4429981e0b82212c43107b9108603980e6883f0e84580420f841e23aa208cc831929102601d8584804f009c4fe42e1881e0b8461285ca87d31e5c53489750d110f96470824d08f10f7e6418a8687bb239c004846b11b9012660c8c47185a0e7459b8c810091004e009800f130d026e04d82b514510f6600b80130cd9076e37d819703b50f5638583de86af0d5c1ef43cf8e161c3a1e4c3570e1d0f1e28283d8876b14141e743ab956e1c5a1d0cab718dd0e7655b8c6c87370e6c55d432386462aea1cccb9107910e1e5918ab886eb134447688b909aa23821b9c4fb1599027604e88e886df2944474436b95e623621b2c57b11ad0d7e3588a94869f239c1c8897f0a950d1e0c889d2866706442d94327874e05842218862810f0ed4043419589ce065216cc7c115d100960478024830b2a0c47441678e72227a08ec64d0f8217bc240404b8f0623a2024cc9518d227d463e89bf19220122021c16700950026021847311da00240c2811c846f00b407781bf0076016a111c41f084211b20ffc55306bd061637f89cd0b2616443e9835e828f2cec47540b191b225ac57288f8810330e461d80b10102341a09ac46d06b90476476811d139a0022097c15f02b60a0a08ec8e511b611cc4738223006604741b68b2f08aa1e44424411d91b6) (ReplayFast.packedGroup 6 0x23ac03d88550f9623ac46f889d0bc215bc36a80bb0c8226d205dc8eb11be22743e585e1076e23b42e088e507820efc4b388d9008e1a8c17284650b7607442a8850d11ae11143ad85d7130614d417a862704a2148203dc8eb10aa07e446c804711d6237c2f086a3078a076431b864311c2093403d88e108ca1eec47684bb08a20504250827506c101ee314807b0f6a14bc0a888d680f72384126804708ca23b42ee84bb08a20504250827b04ea01ec05d83e503990d8603d8616839b0d8414381cd03710f1647588df113a178435184650b7607442a683c50b5a109c27c89b30b2d16b60e481f705121b6c30f899f0b590f1646f86a311d616ec2a688e50dba1e5c1e245ad91be22740e881c9106a16220fcc8eb10aa23ac46f889d0bc215bc36a81f90c8226d20fcc8eb11be22742f0856f0dba239411285ad11b2011c35182e508ca16ec0e8855103f2235c2138445006613e42b082cd0c4e0bd412885208a1b0724286407580ea12822f3c2f50bcd18ce1b6847f0a2518c612783a28c4309d417a82f28c2f05843bb81b88c23240c141460983f6140c3ff46018d46178431445e784e60bc226ac7bf09a9176e38482a1138a1e4a2e9c8e50f4a245447245cd849e02c22c5c281142d12b644e85c083ef237c2ed862903ee12b22a2c5510b75143647587ad0ca6289c28644ff83f2194a172c46504d60b94477858b0e120acc15088e50e661e5c2be87930b6e235c2b085930b2223641c88047082a15cc470864f09fe151447688eb04fe0e9c1fc82e908da0c2c52f89d08b170b942c587cb11be172e47786450961170647588611445162e17288ef0b16186c39988df0b3723bc3228891057d1516477888d0a89162e17288ef11c2166c3e7858a8b3723641c7804706f623b20e3c1c7050d142647588550f8615ba1ecc8ef0c8a28021a5c8e50f4a0d2a1e6c2dd01bd0b9630384d90ae6237c35182e501b20a8426c88e10c6e0adc2328709079a2364023838f09ea0f64048824708322954039861d0246105423643d991b20e3c47086370d46189c3588251082a04d2091c12302660f6227ac8d90b360d841288073158d0f36472879711be1a8c13588eb113a17844308a230db215bc44187cb09ea186c47042e58c0e236402388df05ca18dc470856103010b9646c838f008e0f3427c88df0d4611942be86270ac2235c12880cb158e01cc172441f850e10e401f82f2879b237c13583cd0f960ec4475889d0bc221542b743cd91be09ac46c8047071e107c1e688d9071e011c135846509b214242b988e102ae17022cdc1730c4d107e46f859b06f623b21e6c8d9008e1194476858907f213241e689610876067c2be86b1083e235a2cdc8eb10aa22742f08a208a4323640b085b90116127c236828702fe148402e859a8b8f23b46788507119117064e6857886c305dc1b040af815e02e44be45b78cee23922dac143064116ce3cb85b28b07160c21d45b38dfe1e4a212c4250a762c822d7c8ed099229622bcc5930b2226d40748a070d7115ce46c8047049a0542172c2e502de142a2b5c6b70c4d146e3378671131e23821e2c3c50b2d142614082e68217042c02d438d898e0e32250c8e1099605040f7445191c2132c4aa4427888a0fda212c6bf118a0e1a09ac8d9011604d220fc8d9022204d2009c8ed0992004a088c10702220bca035c8d901da01aa1d7c3af11d91056083811105d10ebe09c840706090bb6083811105d90b9617282e682a323641c78150873f15f446b436182de0a0a1a5c8e50a72216c381863285cb031c14181770a15031659f8b49018a237a15fc509134a129a11ccb75073106ae19e81aa843b056414341e588aa114c172884882cb037453e41038d0203fa040c57911ad0026004878b11ce00242398081157e1cc446e846b11da1f4c4da40ff8f622382004c8dd001211ac473408191ba020423588e681af235c53382be815b337463a8c810e4a0d82040c8dd03ca2384476810311c6237c04084f909f6109468787330e521cd469d8c75015a035c470810311da237c47181e5010213e427d84250e6a02b41cf40d791ca303c5c188db03862bc453586bf164223845aa896506462d3c5b188a3167a237c59f8b4913922c1c5058c1914ae002c37a83d518661c441d5854908a20b841a540ad85b2281c4d0408191da020447588df11c2040c16c800911ba1cd450388e708ca2682040c41f1a1e079400487371706236c46e81c315e229ac35f8b2111c22d544b28323169e2d8c4518b3d11be2cfc5a489c9160e282c00586f507aa040c471815d0e661ca469d8c7511ce11742388c2518621c4449b83ab015a035c46e810303ca002420f88e7184a2e0c46f88db03862bc453586bf16422cfc5a489c9160e23845aa896506462d3c5b188a3167a282c6188937010102b64728c1108a630642ac83a119021c943ab80ad14d61522056c4510fce012c20d842b0a36275c64e878d04720ebc10e84a1156612d44f4408191da02b466f86ff14ca235c39487331a761cd468788db03862bc453586bf1642238c5c188d914fa091c0b28c0f010232742d9883f0ac6154a040c8df167e2d244e48b07183223845aa8af112ca0c8c5a78b6311462cf4505800b0dea0f546188711075631d42fd8cef11b60204228841515262a4407c80ff0b7e087c0e28b0a82cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2384436863701fd083e3038892840729141f941ef8da626020d0c8ef0c7a22bc248411b88da00dc1f2410d91ca239c17682f50bad039e4768451050d00f601e88dc81a323ac1438269098500f601e88db09f2238c474807b11cd031e4758267062501a6126806a80cb23644c182830082035201ec8df007a239a030c8dd0eee0a1c09c897c807b237401e873311d100f601e84f911c61914073889111d100f601e887d00c20a84472850b00c9018643d887d10fe00f403080c70936123c27c88e311b215cc481838f11c20d344d38068807b119401e84f911c61914247849d12ce1cfc06888ed11d2224407388b108162384083814111b222c44708465008e09340f7836109a5039e44587db0fba26d2068c73f11c62b5447440b58c3a184204ec1370c2d01a64f0833080cb119403080c70936123c27c88e309ca13b44b388d90ae6238403280610ae6238423284f911c6259c2d788af13d623a2032c8e90e6622444d388ed058a004c2c4827f137a050c4c180370662046404e80d100f2000c40a825109e5018601e88d704d623a439988fe807b13dc473803d11d21e6c46b87330dbe1e1c2ed403d807a1ccc474403d89f2238c2be88d711b2239c16f8903018e00f44888282807b0b7c27c88e311b215f446b85910d62164c47386450936123c24e803d111e148403984cd11d2219426b857109821b5447289b5088a17640d085d70cba1a4421c8875028619a4101403d89f2238c46c857d11ae1ac4473849b090e123c24e896711d601dc22183e7016a01a44b3848700ee23ac22183e7016a04ac16f84f911c623642be88d70b221ac42c988e70c8a126c24e84e509da00f427c88e30afa235c46c8903018e0d3201ec06110ca23a426b80651122084432e85e311da0dec4f78037000600f431f89db102a039c470811b047a083a034c1f3071e01cc03482730219080e48e820311c104364d5810c85bf13e447184f711b215f446b86b111ce126c243849d12ce1c2421682a10f260d6c47282df0666239c15b88d9018e0d32199c5250b22164c322828f136a149c199876b0a41149630e806110ca23a426b88910a4a1304476837b0d52264a293ca5d11d51486447875911150b7e47382b711b2031c1a688e709f2238c384835b11b215f446b85910d62164c24d848f093a0cc413f82df11d223b408688910a4e148446e434d80e60d32086c10d11b114fe46c80ed0a7d1336039806086f723ac22184c2869b244414140c7818e23a206cc1430ce1031e46f80d90cd609ac39984f911c6099c475888d018e00042478967069a23743228593136a16443ac85d911160dec2e7434d91d62234000834c86f7050c40189b6819b11b4066434d91c623ac3e1869f0bb226d206cc66b01b2031c13587330002126c24784f911c6259c47285b3136a236410d811311be22441f4834d11ce13341c788e106f61f644d3437b91ce23b4487845f06f60a1c02789708b6713dc33588d90b6613e4471852511bd16ce47288ed01b2031c39988dd14660e442d9466b893614ac47344cd899a25ba333c8e708e60c7c173866192ae0ba232fc8e50dba144647288530a21193e4d18840897723bc26483bb095d0cae25d871b065514ae1df852a8c9b0a0c14e804592b60112212c6ed11ba2c1458684248c8f2d244a98b65114518e646f86ad158118162c68a9e80fb09fc03e433994de23aa03fc8db11ae2394019807f0c09020e46c806d0672020c07046298e82236a301cd070bbb172449445c191de1ccc25345bd90aa21022ddc8d9071202a452a45b58bb221da2d6c8d901da2b9a04bc8d900e2025a0c6c18d11b5169646c8a7d0d161aba080c7cb075204022cdc8e90e6a1f222b7c8df0a9a2b0a0e3cb171632237446381c68a5f01e406f452191c204dc301450d91de1cfc2d244f591b21614201803b047e03ec1ae44d98f32225a22dc703068e0a1203dc07b0542237c15988e509b21c243cb850d0ae6238415886a30bb6158431b845b0da216dc303857311c218dc46c8047072211940fc84f5078a03b406d808b026a0b9413982e8895b12b4475450d89b2143403d873111be1a8c31b845a8a1b23842b9445b8a16236402385910ac20eb44da83c5051e116a285c38f11b11346264827f03e6187225dc86d0e3a0caa250c8e510c21602087c10f05d1116e039861c82df03b423682e504ea0ba203dc16f11be01ec3e585ca80f705bc47788df00f61ccc2cd44518b0a0f9613a83fc80f701ec2be88d680f71584476816f11de237c32286a300f62a6426888d9075e159c1c7846d0c0e07e21e6c8ef111a1d64253416f82de15f446b416f82de237c31b857311c1054646c835d02a211b2172c30b119d07fe23181fe82df0f342b0860702de237c35188d9008e0b941c788d885cb0f140fc80db05ca116a1e6c57d11ad0b96023846502a105be172817702de1132033c8d908da0a1c03389da85cb158446f86a311b2011c1e68451079a237c351807b07620b942c683e488a3181c1e281f901b6114222dc8d9008e119409a445181da142a1f2c8d9008e098c27a43cd871e23620a8c15113590f1643883cc85bb091c22d41f991b2011c4ea82dd06b907362a5815182120b9a05dc2510b69023e047866a80f723ac42a88eb11be01ec47786450d4616f444e85e10f861d34253407b8c0e) (q (ReplayFast.packedGroup 6 0x29ac33144ff808e0e24563433b822e1dda075c0ed00da03aa153c8dd028225ca089c8e317060a9c5834107820e044c19d44f3961a2c8226dcb3d07320a9c5c042ad855a23aa0b4c8df167e0314583816903be2e0226bc84106260ef205bc8e7003e008405b44a184e6239a24aca2111d50dee47587bf0bf90bc647487290a8d082e47285390415004e476846b002506de5b18b7882330bc408c418f906220cc47d41898b2e16f2030c37b00c1048e1c18122816f0e0c05b4133826606da018c8db117a265c2ff87770062063c0c4812b1649123e38485e2888326bc333411d95520474503440d8dfe2be21f3c85314110bbe09582ee837300fc0df81b887cb0cf447587bb10aa178455488470e8e194c50387fd14da294a1b8c48f11dd0d2e473827b14650b6616c88dc8643237409f82d988d60c82156c635130a195a13bc6ff10a60c4a131c60d05b1041608288ee84bb11cc50740b791ce0a7c05b41b58f4a136a05cc85b017102ce22084650875022605980890369096e46e81bf07c909662988a0284270edc1094037806e1034209896a80eb01d4470424b8dfe2a72115c88911d908861158220848b33dc3a58602846b33dc1f341fb91da0a1c2b3827711d60ff444687c3082e0ce20ebc9e3050611341338262830f04ac2ea818682d705ac15688d4839f19d40e785f0807b00f432586490c7a238447286dd0696235c46e857311cd00f647286ff11ca1e5c447873311ca174c358803d0dba17843e187f50fe616042db8235048a07ec144854f03ad091636e888f0bc21f0c3fa873304b6135c46b825904ba09141258371066909762d888c284b3223c15c86dd0bc21f0c3fa82350e66096c2a782891066096447d888f0f86178436e87f5046a1aac144403d8f86222c25388ab04ba238440e87a3109600f451c88dc84b709643b0866504b6092c24a44858a66128223dc81508f61214144448d8fa2148205cc6ff0889026605c8a8c808b02640148044836b23740da8919036d1116303831287ef11141d283f70e0e0c4a222c7d10e0a21221fbc3a50aa6211a1e6c4f107190e9e3828707146d088e111896a854f077c46f8b3f0ab904163e18104844b236c47585e110aa08941d284fe84fb1ca419a4213888a0a8448d416991c22d542fd8aa6820b223c279406591d201941e68443091a23b410983a70b2615f439980e911b2235c477828f042e07a41fb88e680cb0f3424682130ac205a4297857d11ae160c46c8217048e23b41d3846107f20c9c26481e703d2159c153846d11ca035403283350076041413e8873072204622c1c8ef11be0f3424688ed0426110c2be88d711b2085c2c98591074e0c444ff81e703d20fdc473452f879a12344768213064e0acc47344eb807603520b4c16911c20f34221848d11da084c46f8901074e15f446b88d9042e079c0f483f711cd084e2be88d711b2084c24688ed079a0e9c230856107f213ac474858709f2123447683cd074e159c1ba83d911bd13ae236841911cd0f3634d88eb11d213ac27c85910b260f32275c52f11d223ac0b488e1105623ac27588e68a5f23a4297858711d613ac473452f91d21ccc47744eb8afa235c46c821703d2079c46f82470b26164434d869d008e02d40008597136a287c4f642a7888a0a9c297416982d2077c46f88ef0b22164c47483110b9505a647488df0b2616440b488ef0622172a1afc1bf007603bc01684eb00b505a62b0816909f21dcc1af88d687ef18741fb448d8b72123427c81690afa236446b821703ce07a44738465093618742c145b9891a13e434d869d088623ac47385910b2615f446c87b511ae091c023849b0b72237c29a89ed1015123646f859111de164c24685cb11d10f3647787330799178e473838f04fe28ca2edc8e50f2e1602112c8eb0bc22154112413b91da132c1d4813a8b9f01ec21388da891f22b4247898d0c5516e60a189b889bf1ac434d84de8b67050c0a085f0875b236c1d686248ae315f446b412991b604a40dd818c8a5f0584431439b87362c5c191896515e22bbc4a28b18872f237446d81630c250dde474879d06ed00d646b8035072d114622888e482df05bc473452b853e18ca064c8fd0191137639484dc808b004402241f783ee236a1a6c197069901a603488d883df1efc0f741eb83d61822091c5e711cd003e00781228a4f15f447144278542109a0f2c44503c9149643c88ea878f0f1c47145218e562b42285c72d15a9140e239886e89e723bc316899d094d134e47085030ce9133618a852a89870944297449d856a211224dc2b71205076e0c881da891f2814477448780660bba228c8eb10a61eec474879701d21b7419c882503a90fa643487d486870d0c1f488e880c7235c0768063019d0bc6178804f05cd0bbe3bd88da816f10e4177404d836a013405b42ef91ce0bbc48c82f0857f0afc477427191ce1c2421389de84cb0994138440b87621fc21f3c8eb19ba0f9a1a6c8db074a216c1a643e799c60f9a1f9c16111b50f9e4768cef0ada26421b0c8e705660d821f2c03f093d0dee46e82470b710d862328a16869b17544a3434991b20e24023805e866704fc141423d847a23b2026c1b5009a0c82189c64f10850bb605d82df927e06ba162c8e708d6011c3308a328157238c1a480ab10b9080e3e587cf040508f613a84588423) (ReplayFast.packedGroup 6 0x3522c1c8e1116e17b22a5c86d09a5140e299853b0fc900be472829f05f600ba1a5c3f3016502b62e980ac84731904306862680570d2c2fd82388023021c0eb801100550d2e3f2834a88170acc27b840a8943236430c85830505028e46c838903ba028c02c80de8733214c2cb8840826f236423981af039a152c09b804e87170ebc073434b96ae2d7c1a5839884b713141c5863084af130c17641bb84ae140a091cc190375022e42988e715f211cc12d808b050e128409182e8848b309460d8b13075630b41d08c810e4a293c12244cf91da133c2dc466591b2161407e84f485b323641c2836b05b2005409744fd91ce13f447646638e662b7a28fc4c907521aea27ec5e3002607721bfc873025d06ee2d8851e826706ec099434b967e2c7a16cc8e706960b6207bc8eb113a1cd4074859709f9038646c806d01ee0dfc0704661850229da32bc15d0a4d0b16473827f071e0b121f7c6bd0d6e2252186c8ed09920eec1fe41f791d6278c1f741a391be22740d1830d03ee1972327c7331115013e02f804e873b11dc499839c848b1cec4fa82448c9b131425e88f88c8f1bbc16f8c97083617d4122463f91b6110c094445f91da0ea42b343f191ce117c1f846398c1a210202dc1bf007e016a31ac1b71682191a319c56113a902ce1d880b28c5b0a1419e8a2e8c5723641238418844313a4110421591c613ec10a42db91b20e1416d42df85be23a2312c07b093a236a311c46b0c2d18863d588ee8c2711ac02383890c410bb633982ed0ce1136e345828b0c262cf411c84db17022d7c10b8aef0a650b5616a853f05c916de63a804a80fb132403e455f946a239417e88e68a47292447343ab811a0eaa017c36d005d147e1ce808d984a30b2038c8d900e2011c236808d0a4513ae022828285eb239417a85b6859b239417a826905990fb6472855f036a0a1205dc4f9076210ea00bc6730176146a00ac8e7002e00540ee82b0870f236407784ea841f1c2414f820e85df147c1c38b050a41085647180a9048e0852085c77702160a1a068c3ed01a107de11982ee83a307dc0e8828985121eb4564402f805e0b2a30bc8dd008e091c045412382460c043414613964214ec06e4207941a081c4a64611963e14ec2a2412391ce0a7c091460991ce18742f1460191ce09fc53b433f8eee0cfc1a28a14890b121447241f3899209fc0f943f184fe0e3c1f8458f8c02236a1f8c8e70c3a163c1414317827e0fc418b828286fb011c1be46038dba1e5c34145f191be154444e863886d30da405845e796be08e22dcc5b911d9037606e8387160a11e22ebc5d514f916ae00583230dea06dc2d5411b823623b2145c5d505150e76624839c874331241d043ab98920eaa2e9cc4707410b8e50582e28b63282c619459992be0b8a1cccb7707310c8e1918b4e80170c8c005454592821b0a299c9411695147e53586be89ff29ac37640dd81ba1afa1cdc86107350d2e49d88e7069604fc0ee403180622372059c2a10165075e14e81d68747151446f439387260e8a26fc53311d10d861b088ec89ab1ccc56f4459853e1162246c4ff11b106d60da88e4884b226442f42a383b2137a022c2a30089047e0ad811e87a7206c47741d58ab607521a6c6fd0919064e0c9834c83d707ac47042ab8e561352007c16d001d03162be8a6714d61bb41918425018a0aac2e940c58afa299c53586ed064610942d8851f055603121abcb8114d61bb419184250b620d5c59e82ab0ba50e6e2f087ad0dba22743fa41ef8df61cf40f742a989ee0aa2155cb0511ba236453e868b07a505965c08b05073623845aa859902ca0d5c21282aa8b572cf41ab42ab8b562cf2053c9f30fb626d2014c02902e20aac05345d581ba1bb22e9cb4f169617ca2e5ca7d01ba10922dcc14112c106de4708b550bf606da2dbc2690bad16c60058b4f0de916ae5a78b63114516665aa88e100161bdc37a85fb16822d322c3ca0710950fce03d83f2809f013c143429b868a0a6a08fc13f023d160e46c8389012d06be18f847311ba06bc49f825c85db2374128814305d916062c889b5140e2602297c52f11cd083e10788e4812f23640238096898f21ac19542118d6e08421d1c24f098e13bc1d14569825211b216fc6ef1421060646c804703010646119812b0c460642153c8dd08d60504153824d008e0b7a299c89d0b550f8e13586dd07c50dee475889d06f50d86264859883ab153c33e87790ad1062e47783110961038e46f854f1585032e0f681d480ab23940c680cb0315014646c88e706c2011c0c082790c31013e027805501c5008e028802288cf1ac42be821488b30db42894395872a119c1d142a791ba011c23582a684f723b413d845880570a0c015864c890f0a840b980b2875b15f44714191890e236a0aac8db032205544308533075914f6434884d109514563ee87db13690f66477872d07b1102661288e705c61c5456b895e848b26fc122436388e6127a11accef0e9208d21a5c8e707060d8a158c8e707120d2a084c8e706c20acc1c48047021214520cec8e704f20ac417340cb8a7a235a044c8d9080a101c236838501aa032c204403191b602240ce400391d6322464588bd14b6266c00180308abb11c41c645498dd229e22a3c4530c0e236a171c711184a30c20b4ca7d01ba0b8c2a481688a5f011c23282e68a43))) (q (ReplayFast.packedGroup 6 0x303c60c83ab004a1a2c53388e10bf62d5469d8d0f18ea2c140d48b13081e3204390801911b6070c5788a7d01ba035c3f2849716aa238446c88d70d16299c58281a9162631d46128965064606dc59e850f181e30642078c810eae16ac20483ab0e4223943cb86ff11ce011c1c780930a7e18dc0108d3b1a1e09dc3dd88530dba230426c87f302c6130c263808b04a203fc03c89d101de17fc0b78cef03162d544708a670bf62cfc003418b8096106c215820707c2317c367401999be062c6778c5f11b6070c5788b3f18d231d43ab85f506b2012c323841b043e081c00c835283170c3c1c7846b099207cc483801507260c5c19f818a82df23340b7415f95e2259453e80dd170216ac19181b7167a102461288db0386035c3f284970a1e020c6078c190756009446c88d70d16299c47388e10bf62d540108d3b1a1e31d464e8b0503522c4c2078c810e421d5c4fa842b016e337c4df892d19c6275c0258b3f000d02de47287970dfe238431b8277081a1eec42986dd04c613643498579098e20344048674810700946128af112ca29f406e8323036e2e0459e88db0386035c3f284970a1e236446b868b14ce16ac20488e7071e011c47086370bf62d540108d3b1a1e31d417e82c503e233bc59f8b1f1502306c5898c2d07423204390875701062c14003804b083610ac10389d7193a024c05b853f0eee057c46d8277113a058c169415f99be26fc67b87530bba341c02a821e810730945c088e10bf62d546878c7518221f9c62f804b083610ac1038b0506a5015617d8236804b3094578896514fa037419181b717022cf446d81c301ae1f9424b850f11b2235c3458a670b561024473838f008e23845aa80211a7623bc6878c7511da33c427e802508d609fc2f18c9d11ca0ba438487970456236447685e30e12239c1c7804708d609fc174802111de236c46b802511ca13f464e84c9002633c46128af112ca29f406e8323036e2e0459e81c301ae1f9424b850f0d16299c2d5840916aa238469d8d0f18ea2584283813900aa057c0cf844d160a020c0d482e5048a080c66f405591da239c01088ef0992258409c850708d6037c46c838f008e09fc17484fd193a178c46d88d7004a004c6788c2515e2259453e80dd064606dc5c08b3d0386035c3f284970a1e1a2c53385ab081223845aa8d3b1a1e31d4117870911ca23641c7885307a20f6c261805505aa015c18a8982845f337c1228b05035108ae4758cdd10a61fcc261830b0522091458281a88407214c26141fb91de139c25a851e83a716bc20f402591da07cc264827f08d6004c1c78047053a009417983bb089a16bc12141a78c0e216418941a598ea3204390873b18be074c474404995e2259400586f7079e1c5428e87190e76236c46c8a7d09b6085c53a81690091066e28f8cee82cf0a940b3418b825e25f201dc03b0a81008601088e70ac2060202dc43900b60a1a0b3c03308a6099c56540b784e602da01ec8db0bee12e2010c8e10042198c47440218042239c2be88e911da00f446b88e9112223b413f846b0d46238432288d9008e0e3c0c58ac700da15841c3858501be059a01ec8eb10aa00f416288d882cf170454c87cb0c1100862be802111c2198c474408991b6057446c862b008e0e3c1238569034a04d2010c0210112239c47688db11b2011c12382d8811323a401088d711ce238446c80470706024c29f88ed058a239427e8583011223aa06fc8ed07521622010c8d911ce23b413f846b11ae236c02385e3058a0e3c24788e505d2037c47682c511ce09fc023846b071e0ba447288e9071e011c476827f08d6235c46d864511221ccc35882cf1152008429f83d707f20ff42b381fb08022cb41c383030462173206fc8eb153a058c46688e911ca214c35882d50985022644888ed04fe11ac46d86450e6612c416788a90112080c0b380e68113236404983850b5a2244476864511520b3c04485670076037a0b3c73311b62364049864507ba0e1c119822f04a2093c313859302cd00a6113815d00520dcc15282dc81bf069c1fc8286810b1a842b5402191ae021447088ed0c8a224445482cf11b214fc0108251070e037c2c2807306fd00860b1815d11da123c322889111520b3c2b388d70c4e0f1c2c9859104661a8418889a9110a210441f88a511560fe41298483050e23ec3c9802d0b2a08ec23a89c2803f008400f8522833306640cd855e8033006400d8522834b11cc57a418b84a2138a044c8ed11b2024c3228891059e22a42b3818b025e21cc04481a5033e08aa0c5c8d9070a024c039836b05b606941fc416791da191444888a9059e1644516818b02ce1b440ca830f050225442b2840106850b4e46d88d701260db42a380330b4215a416940d591da0ea422f80d48b072574474410591de191408244e3848e138a261c60311c9103e6078429081e0e820a2c583098605122dbc5b713ad035646c86070d620fe423685b901aa094431346438f3e10921a0c341073517a659f85e88bef17dc3bb44fd91ce23b40f984fc8c130dd42b2433391ce23b40f980130c11016602c8332804b057c01244d98d4e214426c46418d46190c2a6865a8c631f9458286ae85e31e5c178455b91c218dc2ad867d002d18665aa8b1f160a1aba2f6c54d0e5e1a1a1aac72906a9131e42484c70d0516e646c82470ac2) (q (ReplayFast.packedGroup 6 0xe202dc2e505d1014647488e7002201d447280c518222e04578896514fa03741918573036e2cf42cc805111d600c446d8b5511da0bf42b68cdd193a236434581c31a7631d402d8497160a30642d881f1003e1cec2ac802313ea26fc11a89d70096236c53e81c315e22e0429387e714ce06a203ac8e700a223ac36e88d911da000c1c7807505421eec131852f050215e203ac011000623b4028863711d61b743cb88db085e1bfc42987f30f722cac2a7867d0345016e06e87e5160a11e2028c003086210dc02888d9071e239a028c5610022000c2d688db02c218fc22188d911ce14bc13c804704e60bac3bb8421031a049405a40498d26073a018c00311b223bc02888ed006223bc02488e880a323840f18050809323ac131800311b2004415488e50dfe22742c984508063000c47788db0816239a010c37d11b100462be88d68007016c01088ef11ce00c400880490c6e23b4264827f08d6158400186070d4623643158047071e091c075848f01de035447588550b7a135c3e581390b120a1c08b82e880b715f446b4049802623b4470861b0482077c1dc88f500ea0a0a008c0310006239c010805b0112215422287050c0e1eec3a38a6d0ac202e447286a30bc223bc0088855088a055c164401191c209040ef804911d2004444e81c903a102264748855088a1c142f0889d0c820f9202dc02111de0e7c01888e70006016c470857280b723ac05c88e50ac2055c46c862b008e0e3c12380ed01e203cc5638073008a075c2c8816d001e079c503846d08720884222827304d21154174847108ba088c40c81f680930a342348917140d00c6473803100b60124470857280b715f446b40498006239c01088ef0c6e23b4264846b0c0e1a8c4d988d90b22011c24780d5031223aa018c8e7006215cc2be88d68063000c47081570bae18dc5aa8b81160a181c35188e7004234ec6878c7501720eb4313816511ca304461288d714ce236453e8561139a164416489b504a20bf42e583870b4a011c1c7868b01d60b1408e898900020df438a83230a0633bc4758cdf08e6110403981b7092e087c1398325167a0b442878c19038e04d4644802303e204bc38c8aef0bea06a43a487e70bba012c22b402398ea008a015c8db11ca114c17a81290066016c21c88bb01820b2a014c3030215000e47380030ac20602011c757000e320200fcc750e42320462f8122800f02341d0400391b6239c01088ef11b2011c1c780070ac218cc123887100be01cc00f800311d1007e01188d9048e23b423583cd09920e3c023805f11b6057406f845f0032161404c8229003d008e475802111de23b426488e704fe11ac009815d071e008c476848f004223bc473827f08d6004c0ae838f008e00a413f838f008623c414e82c105e500a647487970dba214c476868305d20c04030402391ca010c478829d061a113408380af083d007e01187cc803323b423588d9071e199406f400391c2007c47588e711b2011c00388db15e2259453e80dd064606dc00585fb16aa1bdc0e180211a7623bc687801905fa2c1423c87e516be00ac1ea802915e2259453e80dd064606dc00588e10bf62d5437b88db0386007c47587bb11ce23640238007160a11e43f28b5f00560f5400c82fd0ada3374123815d004234ec4778d0f18ea13ec1068c9d0062309420482c5000633bc0248c1114ea07c438c873b0e9217746838cf7137e27d464a8c810ba60b440a48b3f163d00a659f8b1f02920b8c0248c11183216c41d58089005215c2044cc9d058a0b4405640498d3a09da00fc8d911ce0e3c02380070ac221c403988db02ba18cc578896514fa037419181b711c217ec5aa80211a7623bc6878c750afa235c533810311ca303c37f80ff017e327405b8cdf01160c7462f8c89139a0224612801f0091022e01088e711b6238446c8007071e18cc023856110e223bc0ae80730afa235c08188e501fe02fc05b8cdf193a2bc44b28a7d01ba0c8c0db800b0bf62d5437b81c301ae1f945af802b07aa303c2cc821702d230642d883ab0dfe03cc0788a6711de236446d815d071e011c43880730206303c10b81691832091c2ae868b14fa070c5788d3b1a1e2c1404585e9139e103c21484b50336069205fc8db11b2085c47782470aba03cc1c7804710e201cc0ae830f040a06543178ab30eea0da450a80bf08962282081c8db044e010c55181d681ff008447388db11c22364003838f0c66011c2b0887100f21bfc47784e909e215f446b80f301e2091c0ae8637139e054c25f84b30446022c18e84e10d2a040a045c8ef096612fc46c84af0f96022413983450435020e54985c31521001e00388e8804b056c09940078a4e239c46c804711b600940038019004a001c5c088d911b6070c57888e7004234ec17e82c519de2c14612896514fa037419181b7167a035c3f284970a1e16ac20481f111c223ac2b68cdd11b2235c3458a670bf62d546878c750352306c5898c2d0742320439087570bea1d242ee8d0719ee26fc20d804b167e1a3200cc8eb0f76227447283390dba214c47082630c6e136437f879704ee103446084c70fe6183c0b187fb0ff21ee407485010aaa005a003c8d711ce2364023838f02be024c29f88db004223bc0ca849d15e2259453e80dd170216ac19181b7167a102461281c301ae1f9424b850f0106) (ReplayFast.packedGroup 6 0xf6476846b0715005e47088b7028900162be80170f22001201ac28b164100162b0800500921eec55488e7000623a4155889d011a00d400b807511ca0db4019829f013207944d081630c1e0cf403f8a6d0a9a08cc034803c8133005c0028035009201d4472829f11b209341c48047026d01d657c88d9049a0e2402381af026e04f403a408d91d2012447082630132000a02dc591140d012601a88e700b6005c46c804911da239c235827f142d01260248035002e1c2447488e510a6023447286dd0f2e2caa046c351000623a44708049011a2364306860f08c61c2431b88e50dba214c44e80c90bb616442618797067a116c0e585050901023638480050092239442985911082164c2cb403791da00dc235811b02720c12024c8e7006a016c474800311c218dc00b88e7053e23b401a810511b2024c1c480550c26023427384ef11b2011c476846b04fe01242d682f3050e0bdc17c81390162104c1fa408d800623a408285910e52005c14f88ed08d600d424e852b051e281c50b8281068e26d2027c8ed077209ea01ac005002e236c42a80350f22111201ac00511b6000c0828017011a239c4768003020a00d40a083bd000a236c30380170f2216f201ac8e711da11ac00288db0c0e17843518003020a005c47086370ac2164446c804f0712011c0fc83c501b6027447284590c260c6c18c813512b60eb401a409d91b6181c0aa86ff0731023627d89b30f2216442cb8aa8809f236c14f820f11ca05542cb400591b2005c0468005049a024c06588e702120e2402389ad08ca013c1a4809c8197005c15988e6811b236c474807b11cd02160b0824d06bd001600b8003000a13dc082400591b223a400b88e700f6236c1f1808d07e61194159800311c203b444e8389008e0014001801711c2239c1c488e900f6236c1f1808d0c4a0fcc15980ed113a0edc4318213088e23943cb8425056226b429a86ff0d0602143bc82f0810b238431b857f0e46177c0f6861f10760214065400591da22dc2c5855b01ee23943cb89ad10a6125429285d90afe0014328852d08c61fbc2a6845a81ef18942e783c10a5503b647788b107b1032e47081eb0d7a063a057c8e10c6e152a00bc0170ae6239a04bc4650f2615841c880970c3a02fa035c56100d5005e46c88e7019602bc001804701da1bfc07b88ed08d6166c00b8a970b260e6207bc27703de28b2076c0cb11ce11940b08047015e005e37f885311c218dc321800311d2166c44e86dd0e5209f42608a690f4e1ea43b187650ece164c1a380170b2e0cf42da886d109609543fa40eb898a093c1ca40cb91b61a8c2f080af02aa032c46d88e700f623a2065c6070dfe166c1cc40bf8722054205bc1b3093e050c1288920811f011c0bb82b7011d02be05788e70ae62382057c0af11b20b1447240af91da000c131809911d102b62ec865c806b236c01a8591139a047201ac8db0d4621542f086070392163c46886371366189c01a85910d7a150c2cb85290376211a053c593087e160204cc2c909b90236001840b0209022e10888e0804f239446d8453059a009a044c8e116aa17ec2f34075855e0ad4250405b91da0a9c46c405799be23ac69d8c6b190632544fa89bf125a338c4eb8c5f05bd0106020816a80a307240e84003800623a2025c38f008e03aa008c07306f9000e001801100f6239a008c0110006019446d402794f60a1a008c027002215cc473404986ea132454c4031814e27fa013c8e90006236401880270c8a145419984b0806323a4013866311c1009e4748027000601ec4734027800600c4013860111b1009e47380030062009c46c88ef11ca23ac42988e9071e011c475827f11ca0edc26484610dba0b9c268813f00260ffc3dd88270559009e0088027000623bc018827f076e132423088db02c2110c19388d9071e134409f812507fe063420287770ac216b2013c0270022239c2b94027804e239a01cc8e511d6166c47486dd113a1e5c429859701ee032a013c8ef0062238413f88e5000623a41db84c908c2236c00888d9008e126c1c781f3004e23ac44e86dd0ac216b417384d1027e0ffc174833b076e132423088db02c2178c199819d07e210b43dd8317031a0ffc4138126804f2364008800311b6126c31b80270932047c226402784fe23641c780470006118421b82f3002215842d688db02c218fc22181f309ca13b41db84c9137a0cc41498057025a045403c8419031a13d445d8251024a162451f82330b66009c4e68239102609ac2bc4031802200c4470857311cd00c647488d911da00c401c800300a200c4477834b11cd00e647585910b261ed40018263136a281c07486d50cc21ae2018c8e711ca00c447586dd0b2223b42c987b5113a1e5c00886370ae61bfc13187f3067215e43dc87fb100a200402483e68063239c00188db00a223bc1d8827102c2004431f8c0f11ca23643458af114fa03742be8a670a6615842fd88ed03862e0423280470ae60e3c29f8497139a306459f8619150210a40188cdf0dba214c131857909860a0402d4031960a004446c868b15e229f406e80310afa299c2998b810ae6125c60c8965064617cc59e85b100460d5c2cc83ab003e32744fa842b137e33bc67b875300a2000c46d8b3f02c218fc2b0838f008e14fc2918b550bf6070c69d8c7506b2012c4eb8755184a)))) (q (q (ReplayFast.packedGroup 6 0x7446d844302c200cc31482a111b201540238465025222dc012810d004e11b401788d9000a23ac00a88e9000e238400e88db0886058409488e705421194012810d08da000c09a83b10b9e13b4019862900aa164431b87050e0e20f4503809d051e04ac0c385e5046607040fc805b0702019c40c80c7016900be2be802f07220d3c072893d00f2017404c80cf01a605e415e814a805f110c394857d0f2627343ce85eb1432018c13580b5051e029a016c8e50dfe0d3413e89b5145a0e443d387a90d6227342f78a2f0a7a04ac014846d03f21a9c34780ae805310541f5810f028d00964738015054223a400288eb0006001c09a83b10b9e2364023846511c2006c00e88db0886058409486370e521e5c37f834d04fa15f41ad8a2d017e0d3c0e682510586033200ec07b11cd006e0038003026a005400288eb0036236c20588e680370054474807b11cd001e46c8015000623a4394800511d623b4167801d11b6001c126808511ce01ac00d400794fa175400e8af101ba0c8c07b800511d6005446d81c311d2000c476850719e2236434585f919be23840db8591004a3274612800711da0b1446c4007981e15f41e7859300ca299c06b89e7170218c408f8b3d0a1e30642cc83ab00ea001c38f873b0e9200b459f8b81005100b600288eb11da141c678800311d217e466f8c6b082227d45428d0701b60f0c06585c50b8e338c4ec8c5f0ddd00a647085fb16aa0a52012c8e900062384480801d11b6005400288eb0816239a00ec01511d201ec473401b91da0124265803c802b1ac400a85ad11b20e3c4734015800623a43948015006223ba00ac0150ae6239a00ac57d14ce29f42ea803f038623643458035064606dc00188e9002a239c023801d004a23940628c2505fa1c5400288eb18be147402a821f1822327400d8cef11c217ec5aa850b1a1e17e466f8b050b4a1f940448b5f14ea11dc38f873b0e9203b41e180cb0b92341c54289f5082231a403482d0804b238445b85910c6e1bfc1a6827d067a0e443d387a90d6227344da8313107e14f42f7885708e621b412b80ae803b1e4401f801511b2239c00e88e5000a23ac0178453053e0bd41438033159609ac0b388e1005223641c4849d008e00941b582828053000c2c886370b26154c05b860d145e18e40c8805a803b1e2437f88e9000623842c8834d067a0c4c4268857116e18dc46c8593136a06ac04e85ef08e621ac00e82510052016a00ec8e90f2e23641c48093008e238431b8003091a0d7403c80f505da19e41958a4110d9006e00a88d911ce011c01b8003000a23a401f801511c218dc4758729059e239c23588d9008e22dc0ca8093071201fc00d802d11ca00bc019808b0966007200dc8d906ba03bc00d4037806e000c47088b711d2164446c86ff069a09f4016833d07221e9c3d489cd136a2b1c189853d0bde01e442b886d0a3500de16288e4805b000c2c8834d067a238431b800304a2164c02d81ab013a2044014c65509a50076472846b11b2011c1c4836d00fe0a7c16582f705f202c200ac03f11b2000c4748729000a23ac47682cf002a09340a084cb11ce11ac027813b047a039c038812f03710056474800511d6000c39488ed059e2364470863701722394473804708d6005413e83910d620074077835d01ca094403c876f0b660d8200ec6b111ce001408488ea803723ac2c288e708d6236402388e1158e0d7403c80f101e60bb43408159050e09d420a82e900ee0bfc40c401591da239c23588e9000623842c88637000a23ac39482cf007e23640ca8093002a12741c4807f006e08fc2c989e701a2006c00e802d046e03bc183802901ca2064201864d0952016418240d191b2001447588e70126042201bc8ed11b211ac03f8389008e0654470848d06ba01e407780f101e600dc1ba84bd0c9a0bb450a844b0d020a5c10e40b991da0b1446c408b91d6114c068405b84a2091c313403f91ce15cc01f88d911ce011c46d86070d4623a400188e10c6e164445b81570ac2016c0d38445109e02e406a83910f4e1ea41e2886d00f2146c339808b07de12242e882990ffa1fdc4c440d58ac222dc46c80470e521e4c2c989cd136a02dc374874f0ee20e3c03c83c48173236c01f800302ae016c30386a30c6e158446c88e7008e0e241e280b911ca0cb422089cd131100fe473800311d21ca400288eb11da0b3c30d88e711da11ac00288eb11b2011c46d86a311c218dc06a4029850e00fc014413591de1914286407580ea125c5aa88e116262c140d4410991da11ac46c80df071e16b42c240ff81fe232c2e480cb02120f0a099c8d9071e0cbc563412d8a7613ca093c0cb1496271a08dc0ed0235047e5aa8b5f11c217ec46c868b14fa052459f861081ab23b426480d48217338c085411b82360ed208bc0ed13ea045c1da411d9a0e0f0c08dc5c9019504560768867022a0f0a08bc8210195045653980ca8217337c47580ff1196172406583b5021312dc3a881030a0e33ba082ca0d19f1040e4df874a81ff26fc67c400b80161bda07bc00b0de903b669d86e081b734ec37540cb9a76248a064c9cf11b9022e130808a816f1524142409d8aa618b204cc557016d02362f688e880ff13bc12d40458c462372006c00d008901d6177853280d3052459f8610809323bc001872d11da000c1ec82cf06ea) (q (ReplayFast.packedGroup 6 0x23ac474800d11de236c399882b11c2090444780270f96129c42a85e10026242c3e581d90c9620dc21986f8805f239c01784cf11c100be00688ef11d2009c3e5863d0961009e46d800d11de00bc01380310e6623a2018c00d11de23ac44787c310aa178432985090062192c32483d30ff2161c30586f111d100c647782bf092207f43a287f910060e942558586804f003447780270e6623a2013c8ed005e003447788eb111e236c3e18855004e001447183d30c421d0c1ba81d90c9619244708241028207d40f08a0708de0fec026402f801a23bc01788e909aa23844738572805f0034477800511c623b4473861b08d623841fc863d11d2224439988a90ace00b646c809108da18aa013c02d004e239400688ef0f9e23b416288d8805b23a400688ef0e6622443a188e111ce15ca015c8ef0e7e1f3c1b84027800a238c4a1817502e6236c00688ef10b61bfc1258843062623ac23988ed07f2239c30d88e10c7a23a444887331152027c2b388d908da1062012c71f13b21cec671875119ea342408d40218206338c07681050239007609c840707fd006e09682ee802723ac3e285fc801b00145c188e311b229f43458091048e205c2ea88db15de037419188e911ce011c00983870ae61064025802111c22d540db85ab0bf6055c26a8b3d001a2394607885b0f2e1bfc2568599043e006c27c84fb0626343c64e860b0b1a03a41e583350466030c59f8a671692151424b8a81183210a42d883ab0062337c00e86ff10b60c4c2c6860b0572238426a815700f2236445b834d03fe1e9c3d4863b00661f2c1f4898910da036412e401d98ea007c011873b13ea001c0818ce301da0f0c06585c91a0e2a14677804518be009a00dc00511b2205c46d801311d2003447284ad11ce238c048857311c21354123802100e61064078801b0aba00bc01283cb017a0074232861d076210ec047843d089a2aca00ec00511b2205c46d88e90026239c2b988e1001a238c04888e50f2e1bfc1238025079608cc41b81d9003a00ac472885b0bc222743dd87f301c60a22015ccdf181e2e0c53e8aef01ba2cfc5a48497183217ec5aa868b0832030c5338545150210a42ea8323036e2cf42d8840f005632742d585990756012c1c384ad043e135407a8d0f006a343c2fd8a7d11b21a2c2a28a8111ca1bfc3cb8c0f09aa17e439481d5005a1c7c0e28cdf0e7630945698056806b31d400f802313ea10ac00a810301da0ed406585c91a0e2a14677846b0752161413f84c907fe317c09c8026806323943dd87f301c60e6a013cc6914b6169a012c005170629f42ea88d9102e2bbc06e88e70ae616ac19181b7167a0034607859911c602441238b3f1692125c60c85b1075600bc2ae804b070e236c00988e911ca12b410f86ff0f2e238426a802100e61064078838f008e05cc0b8895b1a1e278c226800104f22acc0138cdf004a239c00288e311b20244123802100e6256c13c802f02e2113440b88db002623a400688e5095a278c2ae86ff0f2e15cc47084d5083203c41c7801b008e04cc39484a50d7607643f48819002e117423e82e9061214da012cc75003e009413c81dd143611741734025993a1cec6128025071e011c235858509920ffc1748139052500966778749004a03b40cc83b5019617246838a8513ea317c1ce85ff10cd009e472889d0f7612143f9863b0681003646c88e7000a238c0488247004201cc2b988e1002623a440b88db001a009c27c8031079608cc01a8005170629f42ea88d9102e2bbc06e832311ce15cc0db8b3d0b56238c123809111b6004c0108073001a009c27c803107962cfc5a4849705c623842fd8b550d1610640618a670a8a2a0460d85b1075602f4060823309d213c416b8c9d05fa23a426a80f100960e1c00d804703ae087c4f1800f14b610e4236826904e6110401b88550ade0fda01bccdf18be11dc38f873b006e13e46878c9d10b60fdc39a8321066a33bc019874918ea045201bc2c70892113c111829a806b23ac2f0889d10aa1eec071856f06f60892019c13306521da425787e9011900c60b6895b03ae09e447584410f761812013c00511c6239c00688d90122091c01080730ae6238400988e9102e236c01781d709d623ac00082790bc2227442a87bb0882125413584cd0c0a211c1e582bb0466009a017c8e302da079c41b402d91ca22743dd86dd0fe614141cd402791b615bc1d280268027004c47288e711da11ac474800511b2205c46d88e3048e024442d83870096042447585e1113a1b74080861f082e1622015c1e711b2011c12380910712026c23f80a313aa0304289401391ce0014471800d11da11ac46c824701220e3c025802104fe004c039844d09d60eec14e826503a5009e46d85e1113a1eec42a8050804b143c60c801f185a1cec59b87490046045a00ec67b15c1006e46c8091070203cc4ea401599be042a003ccdf01fe23aa002c8d9002a23a400288eb0006001c09a801b049a007447383f300f618fc46d8087004a2364023824d0e521e5c37f8096804b2394150806b0055007600a800311d2001c00288eb026a007403d88e6803b236c20588e68037005400288eb0006001c09a83b111b223a447086370036007446d8161088604a44738465008e00b435880150006001c09a88e911ce001447583b10b9e13b427288e10036) (ReplayFast.packedGroup 6 0x7646e88d711d2003446c804711c6091c0ae8541037a07040228007129203ac012802303b2237c470801503ce07a41d488d9008e091c1c784c9007a017c07080a51032113425d4015912228c44d8400d91c6011447280170dfe32745c188dd09fe2c1400d83230c6a2cf40038113181e30642d880f7079216641d58b3f1292237c47085fb16aa00cc68781c311d2007c0068b8311ba13fc582801b064618d459e8007008a044c6078c190b6203dc1e485990756007c63a88e311ca008c00b86ff193a2cfc4a488df11c217ec5aa80331a1e05740e188e903b2235c23583a9099209fc00e801509920ea426a89fb0041005662f8123004e337c39d88d9048e011c012854114b6219c4fa801513b231f463482e115022c7c2908af102fe00d2006c8ed09aa003447488df11ae001c0ec8026801b337c39d803115e2148458f8a810852103c62f800c8063237c47288d70a72216c0ab803f029d009e2a888e50f4a227436e8853030a137c26187f3035a03a411688150159005e4718007008a2e0c46e84ff160a006c1918635167a044c6078c190b6203dc1e4859907562cfc4a4802311be23842fd8b550066343c0e188d711d223943d281d90dfe009c4768cef09aa00c42fc8577116e012c66f88d914fa16ec12380a90712011c00b8079069200e41b28b1f03fe2a040988429081e309433e871f149607145698c6b082217d43a480ed076a032c2e48d07150a145c62f86ee806323a446f88e1004e23b426a88e3008a008c003862f11ba07a44a4815d07060c3c46c82470152011c3ba855d0432122c0a6851902420ddc0648379156612fc13789e3076627c40bd8183093e0024083826c804f238c02288e500461bfc003862f11c223740ae88e911be076446b846b0752009c02588d9048e02a41c48047004a122c1a480310a821614088817902fa1962013c8d7000e237c47488e10046011402488dd08d6238c4a4815d07060c3c264802703f601f4483833f11b2091c02385408097154447287a5113a1edc3f983548093238c31788dd0926128c26a80490aee279c46c85630869012646e83a9075e11ac06f838304fe0462022c8e911be001c0ec88d711de28c4258403191ba11ac0ae88d900620182011c8df11ae239437f80228067237423288e302ba23a446f800703b2235c01981e903ce187402284430175011646f88d711ca1bfc011403994ca235c29086af008a2bc201ac6b50afa122a003c8df11ce001c00c88dc806723bc01984b0800f001c47088d711d223bc31e8a31096100be4698466804f09241c64007800e239a005c8d7009a0d94005402582ba009a011c8e50f4223ac47480390a62197a003c00711ba006635a8180800f235c47488df000e006404088e1004615d44f340238006237200cc8e911be006446b802f06ca002a00cc8df000e23a444888e10e66242447688d70aa223943d289fb00320ea426488e30043236435a88ed11ba195c23582470ace011c024401991ca1ccc1b788ea800f235c2be800711c613e435a88d910ba2372003c8d70afa23a447286ff11ae238c02784fb0aee237c19b80250d6a15ec005800704fa0e443d387a911b2238c47088dd14aa011c123848b00f2017c00c88dd02ba091c02388eb075211ac2a0806102fa05e4014401991da22dc2a981ff003204c2003c8d711be23a42bb857b000e002a00cc3e910d9002e01a88e4800f2d5453284ff11be23842fd800b181e2e0c1e488dd160a006c1918635167a166447488e50dfe235c471804f09f615dc2bd86b509e213a401288eb11b20e3c52a806d13aa00642a9802d048e011c63a8a7d193a343c66f815d0386122c0258b3f15e22d242908497163e306454085b1075610a4207801f00461cec4fa800719c616dc14a8209010617fc0108c7d18be31a2027c8e911be239446b857b0aee00d446c86b511c6201c12388dc806b236c0c9853910b60fb2006cc7500190096470802511ae1ad42be88e311b213e442e88dc804b235c46f88e911ca1b743d286ff0fda236c42984c30fe606b4288889d0aa21ad42be85770b3e167446c8399004a23744248035156a16a40cb81db0e62177c1cb8201066a27e430a847b04be08ec037404d8aee235a025c17f06c62622024c05f00c1011610581b0806b238c27d8247042a201c01a88da80431c7c4ec873b0041009647287a50f8a1f1c142870304b10036634802318fa33bc4768cdf11d627d45428751001a009201fc8e50dfa06d2016ccff1a02107410f842301f600b201ac85b006900de27c803680770a1c029849e8023236412380a1002100de1d88486806b1bfc48540338aee15ec188402f8aee235a016c0fd11f1004e5498a9101f216fc0e2400d9912322c45e80ed0f0a049c1da400591d2003401788eb000a238c01682410026089c0ae82a30eb900be016800d11de239c01787cf099d00be00688e9000a238c01682410026089c0ae82a3096100b6470800d11de00b43e7802f11d100b600688e111d200d447388ed001a238447488ef0c7a0014471803312c204e425887cb0ace00b201ac95d11d500ce00688e111d223bc31e8375153100c646c82470691009e0df82470075004e00988e70ae5004e00688ef11d2224400980270f960684470402f912218f4457864e8027009c3e5800d11d20e9c00288e3005e))) (q (ReplayFast.packedGroup 4 0x256c30b803a801f237400c88e680130054477801711ce237447188d711b2091c2bb857b0d6a236c003845302ba23a40238043071e0064008805f11c2075c4f18013001e04943af828704d20024014401391d2154444e80131569005e00a88ef11b6237446b88e90aa223ac44e801311b21ad42bb857b156a239c47080950301005646e88e900161354470801911cd004e474889d0e620d9a006c0a50081002e47688d9000e0b1446e400791ce001c474800b11bd001e46b857d001a238c00381df11de23a446f81d9002623b43e784b080270a9c46c400d802e327446b800703b2237c474803311c2238c02288e500461bfc006804b19be17e45c188dd09fe2c1400d83230c6a2cf40898c0f183216c407b83c90b320eac2fd8b3f16aa070c00988ed00622bc42908b1f1502103c38f873b085200542bb89491a1e1ad447188d9048e15741c788e111da22dc67780470bf2122c52a851900be158c114807903fe00b40988749184a19f407681c5076a2b4c0658c6b07bd004e46b88e5000e076446f88e9006623840228017001a005446e86ff0096337c53e85f9193a2e0c53284ff160a006c1918635167a044c6078c190b6203dc1e4859907562cfc2fd8b551a1e070c00e803115e2148458f8a810852103c38f873b00ae0d640098c2515a5) (q (ReplayFast.packedGroup 3 0x23740b9800d11c2239c05988eb0be2236c21380650011003646c88dd000213e447481df11ce0034000800709f2109c0328008801b236c03d86b110b9000e474800311c2237400c88e68007237c005800311de22bc31e8a988007000400388df11ba000c471800d006e239a006c00d11be23ac46b86ad0002237400188e302e613e447483a303b200ba006c001000e236c46f88dd0006238c27c88e7084e2364004c00107820efc47184f9000e0034055400191be00042be88d68003238c46c88d70012002c00788e102ae1ad42bb857b029e154c503800111ba091c003898911ce11cc2d1831f0882004420c806d04e6) (ReplayFast.packedGroup 1 0x237c00180050002238a002c57d11ad000e00288dc8003000c00088df0056002a000c8d911ae23a4000800709f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000000040004800000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000000040004800000000000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000000040004800000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 155, 158, 174, 206, 219, 235, 250] 0x400080008004000000040004800000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)

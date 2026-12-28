import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xeb5cf252)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x157ea8290)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11de34270)) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x106605262)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1857032aa)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a66d4d8)) (leaf 0x116a2b)) (.fork (leaf 0x19a2444688b) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xfb5ef25c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1696cb29a)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12d653278)) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc39837) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11161b268)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x148689288)) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 47 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 24 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 39 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12c828)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1616bb296)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x125643484)) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x10c611266)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2bd)) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x141e7c284)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x130830)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1776e72a2)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1346614c0)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1368bc)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x1468dc)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(start h 6 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xeedd63aa)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15d6b3294)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121e3c272)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x109e0c264)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x18bf102ae)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x1418d2)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224446889) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xfe5f525e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1706d929e)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e84c)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x113e2043e)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x14be9028a)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 49 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 44 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12d8aa)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x164ec2298)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12964b276)) (leaf 0x1be3646b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e615428)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xee19c2b847))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0x145683286)) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1035ff3fc)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17e6f52a6)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1376674cc)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1378be)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x15369f28e)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62ec5588b) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xed5d3254)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a6ad292)) (leaf 0x1e638c698b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11fe38270)) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1328b4)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1887092ac)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x13b66f4dc)) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xfc5f13e0)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x16c6d129c)) (leaf 0x2023f4768bd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12fe5827a)) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13583a)) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x14968b514)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 53 6 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xf4de2258)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1626bd296)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13b846)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x10d613424)) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1a432825) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x142e7e284)) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4d88b) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1025fd3f8)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x17aeee2a4)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13666527e)) (leaf 0x1ba3546685d)) (.fork (leaf 0x14624c41803) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x117e2826c)) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x150e9a28c)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762bc5588b) (leaf 0xe65c5388))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 23 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 57 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xf0dda256)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a844)) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x2b5)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13f677282)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xff5f73ec)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x173ee02a0)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x114e22442)) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x14ce92522)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d62bc568ab) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(start h 2 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 22 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xf8dea25a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x165ec4586)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13c8c8)) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x110619268)) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x146685286)) (leaf 0x1d239c728c9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1318b2)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x181efc2a8)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1386694d0)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x11be3026e)) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1488e0)) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2ac4782f) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12a8a4)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1498e2)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11ee36270)) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x107607262)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xce19431823) (leaf 0x15687c)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x13ae6e4da)) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e2444788b) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xfbdf025c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14e86c)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13d8ca)) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x111e1c268)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x148e8a512)) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 39 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 21 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xf3de0258)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x161ebc296)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x126645274)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10ce12422)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x63e)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x14267d284)) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17627c4d893) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x101dfc260)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1528f4)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x134e624c2)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11762726c)) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac578ab))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x14fe9828c)) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1762bc558a3) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(finish h)⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 45 5 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x12b8a6)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15deb4566)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x122e3e272)) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc29833) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10a60d264)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x18ff1862e)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13e675282)) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xfedf63ea)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1508f0)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x132e5e27c)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x114621440)) (leaf 0x1da3446684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14c691520)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 22 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xf7de825a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1656c3584)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12a64d276)) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1348b8)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1d432845) (leaf 0xda1ac2684b))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0x145e84286)) (leaf 0x1ee39c53867)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x103e003fe)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1548f8)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x137e684ce)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x1546a128e)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1da2c45688d) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15b6af292)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1398c2)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x10960b264)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x15787e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x13be704de)) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xfcdf23e2)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x14f8ee)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x130e5a27a)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43a869) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11361f26a)) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x149e8c516)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf5de4258)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14c868)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x128649276)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10de14426)) (leaf 0x1ca31461845)) (.fork (leaf 0xd219422825) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1438d6)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x102dfe3fa)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1538f6)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x136e664ca)) (leaf 0x1151dd)) (.fork (leaf 0x18628c41803) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x118e2a26c)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1478de)) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62bc5588b) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 38 4 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf1ddc256)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15eeb656a)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x124e42274)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x133836)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x2b9)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x1428d4)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xffdf83ee)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1518f2)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x133e604be)) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x115623444)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32829) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x14d693524)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62b4558a3) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(start h 4 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 22 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x12e8ac)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x168eca29a)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12c651278)) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x110e1a268)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x144858)) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x105e04262)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1558fa)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1408d0)) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x138840)) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b43284d) (leaf 0x1de3ac738e3))) (.fork (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x156ea6290)) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e2bc5382f) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12a824)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x149862)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11e635270)) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x106e06262)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xce19431843) (leaf 0x185703604)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x13ae6e280)) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2b44688b) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xfb5ef3dc)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1696cb594)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12de54278)) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33857) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11161b434)) (leaf 0x19e31c61847)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x148e8a288)) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 24 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 39 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12c8a8)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1616bb574)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x125e44274)) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x10ce12266)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x2bf)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x141e7c4f6)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1308b0)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x152874)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x134e6227c)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12622c41803) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61bc3584b) (leaf 0x17e2ec578ab))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14f69728c)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b45582b) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 50 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 26 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(start h 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12b826)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12263d272)) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x109e0c416)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x18c7112ae)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x13de74282)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a22c448889) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xfedf625e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x150870)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13e8cc)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11462126a)) (leaf 0x1da3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x14c69128a)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 22 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf75e725a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1656c3298)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x129e4c276)) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d439865) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x134838)) (leaf 0x1aa33462845)) (.fork (leaf 0xea19422825) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x145683504)) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x103e00260)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x154878)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x137e6827e)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11a62d26e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x153ea028e)) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62ec5582b) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xeddd4254)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15aeae292)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x139842)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x108e0a264)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x188f0a2ac)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x13be70280)) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xfcdf225c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x16ced229c)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13065927a)) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1358ba)) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x149e8c288)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 53 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xf55e3258)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1626bd578)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x10de14266)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x102dfe260)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x153876)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x136e6627e)) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x18624c41803) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11862926c)) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14785e)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec578ab) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 38 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf15db256)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15eeb6294)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a8c4)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10ae0e41a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x2b7)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x142854)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xffdf825e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x151872)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x133e6027c)) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11562326a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x1be36c4f89b))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14d69328a)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762b4558a3) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(start h 3 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 22 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xf95eb25a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14d86a)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12be50278)) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110619430)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x146685508)) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x105603262)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x15587a)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x140850)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11c63126e)) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1566a5290)) (leaf 0x1de39c678af)) (.fork (leaf 0x1de2bc5582f) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xecdd2254)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x159eac292)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11f637270)) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x132834)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1568fc)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13b66f280)) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xfbdf03de)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14e8ec)) (leaf 0x2023f4768dd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12f65727a)) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x111e1c436)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x19e1442784b) (leaf 0x14968b288)) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 21 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf45e1258)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x161ebc576)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x126e46274)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x10d613266)) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1a432845) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x14267d4f8)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b627c4d893) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1025fd260)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17a6ed2a4)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x13f84e)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18622c41803) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11762744c)) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61ac2582b) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x15069928c)) (leaf 0x1161ed)) (.fork (leaf 0x1d62bc558a3) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 57 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 45 6 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xf05d9256)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x15e6b5294)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12363f272)) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x10a60d418)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2b3)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x13ee76282)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xff5f725e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1736df2a0)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x114e2226a)) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a433865) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x14ce9228a)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762bc568ab) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(start h 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 22 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xf85e925a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x165ec4298)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x13c848)) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x10fe18268)) (leaf 0x1151c5)) (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xba13425845) (leaf 0x145e84506)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x131832)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1816fb2a8)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13866927e)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1922a444809) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11b62f26e)) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x148860)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622b44682d) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xee5d53a8)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14a8e4)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12163b272)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10960b414)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1578fe)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x141852)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12f82e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x16fed829e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13165b27a)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x113e2026a)) (leaf 0x1da374688cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x14585a)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12d82a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14c8e8)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e615266)) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432845) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0xa213425845) (leaf 0x144e82286)) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1035ff260)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17def42a6)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13766727e)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13783e)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x152e9e28e)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 58 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xf25dd256)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14b8e6)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x125643274)) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1338b6)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x2bb)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x14167b284)) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1005f93f0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x176ee62a2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x13466127c)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13683c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14685c)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762b45588b) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(start h 5 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 22 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xfadee25c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x168eca592)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x110e1a432)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b235c2c857))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1448d8)) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x105e04406)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x184f022aa)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a66d280)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1388c0)) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1576a7290)) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e29c4782f) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 52 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xebc2a74c4395ca2d125fac52317e930565318a65182a18943304c418b3a166c5a14c3f90ce21f261ec57d0ab130ee29786609873131c2fd84ec98470a046114b5d94a62d7452a4c3785120cba61ac9bd046626fa619cb47095e14ba618c999135130be4fb8b5b13f130b62fc85d0984f29bc6134c2b8d760cb2614c45d0cb530466088a78984f304453b4c1b98361982612c6370c6619ba611c339065d308631b849d0c99307e19c8328983b10bc1dc4c1b841e1aac1084c198bf2173260bca2d05be28ba60aca63067a2992609c4f50da613ca608ca7316be29d2607c441087e2d0a606c4bf1685302e1ec85d0981315f42a94c0789f213ec3374c058c6a18e43374c03897e13b2600c2bd0d560afa5ffc0c9060a03fa597cb2f0cc12ff616786b105a12fee28e85750aad2fe624b847c97ef196c21e863d08a52fd62908b4297e7177c1ec85f90b992fc6194866297df066c0cb8b4097db013c1cd866097d70ae41608aed05b62d125e5c1a517952fa606482c897cf198c21b8be58c4618425f1cb4d077e0f741dc4be1846208b45a24bdf8cc6186c3198bd897bb11ac5ea4bdb89de1bcc2794bd98c2a198a5ebc59f0b422d0a5eac4fd09ee2d1a5e9c5f109d92f461498bcf868a0c925e6c53f17992cbe597852b179b15045a34bcb833e2d025e4c65b068a015c0934bc7813602745a24bc58cb60d1c02d812697870d1c1924bc183ee07d45a04b2f8cc2149c597852a977f07bc0f68b409647142c5914bbd839a074c5a24bbb952a2a925b2cb65122d2ee65b28914976f2d944894bb596ca24425d9cb65121d2e1e5c3882c97632e1c4154baf970e20a25d6cb87104d2eae5c3882496e32dc440f4ba996e220725d3cb7110352e965b8881897472dc440b4b7596ea20025d0cb750ffd2e7e5ba87fc973b2dd43fd4b9b96ea1fe25cccb730f4d2e5e5b987a4972b2dcc3d14b9396e61e825c8cb7f0f092de65bc8774971f2de43b94b7b96f61d9a5b7cb7b0ec92e0e3ab8b8316de1d225c6cb830e892e2e32884b497131474591c5750a9d2dae5a583970a260e525b2c90b169e24325b3c5a30b4a2d0a564c65f03762b240e14b758fea2d343fb4b71902620545b6c3d50196196a5b4c8030d2620125bbc82f01c620c25c3c82116aa208a5bec0930f992e165c287dd0f9a2df45c28b8116e61f745c387970f4e1ed45c287df0f7a1f1a5bec68d0f552e1e3e6878d0d121e3a5c2cb85170e2dcc3d48b810f362df43c58b790ef62ddc5b48b6d16e22dd45b38b6515462a843854b6596ca1c625b3cb670e4d2dd65ba873096e32dc439f4b6d96da1d3a5b4cb690ebd2dde5bb876c970f2dcc5c08b7f16f22dec3dc87bb0f561e9c3cb87990f1a1e1c3ba8767170e2dbc5b587470e921d0c39b8b230e692e1e3ab80950ea12e163de87ca97072e0c3998b490e692e0e5b5873696e71e745a9879e97032dfc5be878896ff2dfc5c08b7316de2dac3ac875b0ea61d1c3a487430e6e2c8439a4b8196f61da25bfcb790eed2df65be8b7b16ee1daa5becb790ef12dee3b08b510ec52de63b78b4b0ee12dde5b48b730eb92da65b68b690e992db65b88b6d0e792dc65ba8b710e5d2dd65ba8b7715422a7c3844b7796ca1c5a5bacb670e492dce5b48b6f0e952da65b68b690e752db65b88b6d0e592dc65b88b73153e2a743834b7396ca1c525b8cb670e452dbe5b48b6b0e712da65b68b690e552db65b68b6f153a2a6c3824b6f96ca1c4a5b6cb670e412dae5b4872916d62db454c8a970e012db65b2870e96d72d9c38e4b6996d22dac54d8a990e052dae5b2871096d31c7c5b3c6530e352d96327870c96c70024367800a96c30024366800a96bf0024365800a96bb0024364800a96b70024360800a96b30024352800a96af001433f800696ab001433e800696a7001433d800696a3001433c8006969f000433b8002969b000433a8002969700043398002969300043388002968f1954328866a968b194c32786689687194432a86669683193c3298664967f19240054b3d8c8e002a59dc64500152ce6302800a966f180c0054b358c02002a599c58500152cc62c1800a965f132c0034b2d8992001a595c393000d2ca61c88006964f0e3c0034b2586fa000a591c37b00052c861bc8002963f001c1bb8004963b001c1ba80049637001c1b980049633001c1b88004962f001c1b78004962b000c1b680009627000c1b580009623000c1b48000961f000c1b38000961b000c1b280009617000c1b1800096130d340044b07861e0022582c30d00112c0e13d80089603064c0024aff8322001257ec18f00092bee0c6800495f3062c0024af78312001257ac16100012bce0af800095e305740004aef82b60002576c0d700092bae06a800495d3034c0024ae781a20012572c0cf00092b8e066800495c302ac0004adf8152000256ec0a700012b6e052800095b301b40024ad780d6001256ac06900092b4e033800495a301940024acf80c60012566c06100092b2e0238004959301140024ac780860012562c04100092b0e01f8004958300f40024abf804a000255ec02300012aee0028021000d2ae6002801f000d2ade002801d000d2ad6002801b000d2ace0028019000d2ac60028017000d2abe000801500052ab6000801300052aae000801100052aa6000800f00052a9e000800d0005) (ReplayFast.packedGroup 6 0x32325bbcc9716ee2eac5d188070fca2e6a5bbcb771065325e3e78b918f5a1efa5c9c743172532563a08b9297772eec64a8b911515325664a8a9297772eec64b8b911511325e64a8a9096bb2d745288c9714952d765ae8a58971b2e345278c9714912e365ae8a5696df2dbc64c89f496df30bc5004b8f971e32644f94b8f985e27fa649cc93193227ba649cc2f13f52e765ce8c93192224d2649cc9b12852e764a2894e974b2e945ce8c9112652e7664d8940974b25144a64ba7974e2e946488930974b326c49f4ba7928a252a5d7cbaf174e32444974ba7993624f25d7c94512912d965b28baf199623ea5d7cb5912112ee65dc8baf199623e25d7cb59120d2ede5db8baf199623da5d7cb5912092ed65da8baf199623d25d7cb5912052eb65d68baf173e202c5d34bad96ee20da646cc8d175a2e945ce8808991b2ddc41a4b93972632346498b8f16de2e3464e4d718b2e0f0421b8d149adf27844ef8d6f13be09944f04d6f8ac619826b6cb4d01ce030c0564cc5937a26fc6378cc49ad72d3c26084a29ad3197424b8cba99730d0c65c4c87969e321a6b3cb4d050a02cc0564c378cc60ce461b4c1f8cc6078c19c8c1f0d420cba6b2cc1f0cc5313e16e8c4e98432d3c0b3828302c52d8e5b18c209ac706845c44d618cc607e45e14d5f8cc618842ca861097a32f443314d5d84461ac41124d5b875e10c45b54d59844e1a1c1104d578aa21b6c2ab4d558cb2112c36a84489aa72d4c0374d51865a198a6a7c3250cc5353619786629a97116c32d4d4988ae196a6a3c4470cb1351622286589a87116432d4d4188aa196a69fc20b0cc134f65a784a296c32d841af4d3b88fe197269cc47b0cb934de29686609a6b14a43304d33969e058a698c52b0cc134be271865e9a5b138432f4d2b969a02b2694c2090cc1349e10686609a4b083c3304d23842619825adcb5b04f9348610886609a3f023c32b4d1d8376197a68dc1b90cbd34665ab81949a2f2d440244d15969a0ee2689c12b0cb53446094865a9a1f04b432d4d0d8382197a685c1bd0cbd342626d865e9a0f2d843254d0589be197a681c6150cc534065b1864c99ff183c3314cfd8902197267dc6170cc533e6309866299ef18443314cf5864e198a5a5cb4b072933ce23e865c993f11e432e4ca196c60d825cfcb9f19421fac3f187e10142195a650cca10cae1ef43e08c9f00f21eaa678c65d08f61b8c23f4cef835206b45a04ced869203245b94ceb810602045a04ce990c2103c4314ce7851a2d025ffcacb158a2ffa672cb4907160dfa671c5f30b91327664e8754982b30545344ce1982a299a650cca10fad324e6498780991b32343c84cdf8cbe00bc56581bc99bb196c02e8155191d336e26e865e99b325ec0ea897c99af22cc23488b499ab26f42a189be99a72e0c13b83b701312bf632f81bb15fa06f2668c1ab0aa1333e20e8117168e33365ab8b44999723c45c188ee9993230446188b3116a229c351889e998f25ec27f897c998b15143374cc388a6196a660c1bf0cbd32fe32b868b011d32f624b847899770eb423c4cb9830a0b4a65bc0c905a132d632f81c30d0606fa659c5710a9d32c612f826917ea1542657c65f073215a4642cbd5190a2d1a656c0c70926196a655c61d0c3619ba5e7cbcf0cc532a632d805d194f0d246474ca5860e03741774ca38706136a5c1c49b02a619725bdc12502462d025ccc3ef07e22d0a5bec28905e60ae25b9c30918cd2e065a4837e96ff0fb41f38b42970b197c2ec84e296eb196422586df088d2dc6289850f16852e1e117822b0cd92da62a986f50a9d2e5e5cb8b69170e2dc45d0881116ea2e145bf8b8116e61fc43f087f30f7a2df43f0877d010a195a5bec7850f322df43f080910f192df63d387950f4a1edc3e38b7d0fb12da65bb883a972f21344258b9716d220f25cbcba1101a2ea45d88b7996ee20e25d0cba116f232843ed8b9717321f225bcc7ef19421f543e687ed0fc61a3c3f04ca1972e1ef43e24c9f972a1eba5cbcb95172e1eca5cacb95193e32845bc8b7b193a2e0a650cc930f05327e6468792993b1d441c6875296b323f45ac88fe993724dc5ab8938993327b413b89ea992f29146288a46982b3054532833b14c5305660a866297232a145b08a86992b2a345b18a8e97332e5c3db8b99191a2e043cb4b97972e32546498b90992b32343ca4c938efa19643bf8bed0cad2dde4178b770cba0fcc4184c919256061c4944c8f824e196a646c78d00be1e3a5fbc65b07a6124c5fb4c8b968e2d4c5a24c898cc618842158614990f05fc0d48162990b12bc2714c8388ca118c5ea4c81969e06740b3816298ff112432c4c7d83b631ee27f865e98f331d42368c0698ef14943304c7588de11cc5ea4c7383ba075c5a24c718cb604b40938055168a04dc098866c98df26f44df8c350a921982636c5cb0dca173a635c32b0cc531a6331863b0b32183a57cc21d15f2088a633c185059131962c8859316852bfe07183e30cb92b2632f81c315920b0415c8aff15da2d12631c0c7024d318617a828b0571317e16d82dd16893176150829f1681316e293866098b30ce4144833098af151c2a58b4698ab0a1c2e44c538bb2172a628c2fd0bc2197a627c0b51801313616e80b50579312e0be82db18930b4c34a82cc983f078c60f4c478ae215ec3374c458a46)) (q (ReplayFast.packedGroup 6 0x19844ce8c351ccd3a9e2ba85589d4b157c2a84ea399b225bc4a8895a9d43374c5138e6d1b5a2d7464c8e9f982233846138e94998735043738cc29d3b10b432c4e9b84da077c10e4b978bb2173a5cace97172a2e5c72e884e972f2de45cb4e99940638445024e97900602dc4024dd38bf22932723cc950cad39167228e470cc135be32b8d6f1ba6197a74aca8317753a4e1d3839f16953a4618182ee9d1f33a441e4e8d830a3a2e18182c898ef19841cc854b18ed3a26331834318453a1e18583050b993a1672f8e1d16893a0e5a18b7f07560e245c04e8182fa08b46ac4e7f8fc602843f04e7d968631041e88be29c6738cc32d4e7b8b1e186273cc5f909d939de18282ee9c1319642318e089ceb196423183c318fd39ce0b48e71830234ca737c4c116852ff662f8bfc9a5b34b46974e6d982e28ca646cc8d0bcd39ae5108a309cd302fc16e8bfc9ccf26845c9c9b11385351e32c8d450dba351a5d0c7bd1741325664a8033172539964ad896e9cc7218421088629cc3171c67b4e5f8cc201341188c1a9cbb218408488629cb726f412189be9cb32d146ee802b1c3d395e1a48185043a1afc1144e5596922d02729c2cd0d5e0b425cfca1314412ec65d88b9e9ca3218420e88629c9f22244484c57937a315c4df4e4d83060b226a9c0511aa5392e27786f109e13926430841510c5391e48c81771235374e4ef8dd313c1391648c8dc9123538e616c8e389c8311847204d2d8da234b25c2c65f09622e12721cd15168531260c18c489c83119c3374e3f936a271a582cb050cd938f625d84f49c77131c2f884f49c730b5c3364e3788ca2d1a682c891114d336e66d86ef1a0938d61c385f909dd38ce232839d1a8530ce1c08b80979b196c1e484631a952ca632f85d9096234245948d2e965f19845978bcd073230ca718c2f5194938be32d834901923372716c631067a1982715c5070a0619ba714cd4f068e196a713c07b00fa2d02712c505168d388e15182b51a9935ae2568d6a9c43197c17c80311a392cd659a8b370b9937fe19c8dfe9c3f03c434880f69c3b19840b7822d1a45386e57e8ddd01e138661f483e51685385e0708b409c2b0f7c1ed8b429c270e0c5c04e118b4e0a743314e0f818a34aa706c3eb0bf217226e2c661072e18bc33084b11b89382e5a38bd5097a13d2704c3c31a89381e2c5858d168538162548d3c990b321432f4e03894e35aa6fdc58b1bf538062dc85bb168d37fe19e8cf69bfb0f842ed85d09bf712ac6b54ce78516339a64bc6611bd237740268c1a9717198432f81730bca2e2c64b85e69bf305946994df7830634ca611cc230cc537d669c84830236125432d4df38cc60d1c6a78df18242047c5a04def8cbe00a46ed4ded82d234ca6f5c491090a34ea6f4c101020a2f826f3c0db01be327a6f2c147029a34ea6f1c0c31a55378614d82991681377e076869901dd377608081051689376e32f817105f634726ecc2911baf0ce41984dd5805e04140794dd384d215a43304dd18b2a165c5a14dcf897e34f26e6cdcd0ac609943304dcd8ace197a6e5c5630abe197c32b82f90062342a6e4c1750966197a6e3c9c7139230d44d8899b13413716330855f18b5370e32e83d7090e33f26e0c65d07d20ec464f4dbf8692031c1644dbd9422288a649ca0713c6324a6ddc9c113a136e64cf89b29b6f267c4d74db592fe264a665cccb12d536ce4ab896a9937255c4b84b5996b2326a6d8c8b9119d35ce45c88d49af722344514bb5911a22a25cdcb9b10f92dde5bb88589767210442c4baf96ee214a6bcc84110a535f66488d7d130132466658c9112d9332e6658d79175e2ecc4904ccb999625626bccd79176a35ec4734d799aee35e44684d779aea35dc45d4d75993a35d44524c9d993a35cc4474c9d9736327443f4daf969e130427a84cd09452e6e5d18b9b10d12e8e5bb8ba310a92dde5d58b771085305603b865699170774280850903ae322a667c415021e333a5c8c65d07d2125c1d48478983b0f942c68b4d079e0f0460e4c978b0212da646c5810ad92e865d087d1191a325c3f44bab97422eac5c887d296bb2d7460a4d7f9afe30526d6ca2b147136ae5148a389b5328ac51b4da7945228da6d2ca0d1439368e5068a1a9b43276c5b74d9f937627326cec9b91399366e4dd89ca9b3326e44e54d97933226aa6cac9771315364e4bc898a9b2325e44c64d8f973a258a5b2c8db16c9363646e8b649b1722c44624d89915e23126c3c8b1118d36164428898972f2e5c43a4b95972e21ca5d0cba1172a1ec25d0c7ad0f852eee53e8bba973f29ec5dd4ba994fa2a025d8ca7b1501360e6c1885c96f3360c42d4b979b062e5c42f4bad975a21126c1cd8316f22ec45d48b9f1742203a6c1cbad109136065d68846977729fc5dd4c1194e2304260aca611829338652f8ce096bb290c5ae4d7f94822d725c6ca3f1719326651e8b8c96df27a45b74b8f93ce2e3a617c9e5185e32644f84c2f985e27f26bec9691923332c4aa4b9d924e2e725d2c92517492e9e4918ba69937247c5d74ccb9766332c64d891d192224b264dcc9b1275332e4a2894696cb23b45b24bb991d62ee25dbc8e9176d2d664728bb4976735ec5d98b5911c6332c4794b5996b224026bdc8cd1af322dc6bbc8a11aeb222c6b9c87b193b21945cdc85117472ddc41f4bab8fce) (ReplayFast.packedGroup 6 0xd1465b4e7d962a39f27b0c19f052a37e27afc50118e614245aa4f5d851607840b48c869c1f0a5c7074eb19d62198266dccdb0cbd320614181f1030632026fdc50f1bf52ece6c08bb2969710a45a54cc39986196a7adc62319f12c1e583866c9eb30a5414b8b409eaf10cc67b4f558cc60d7467a4f5393ae2e3a5f3c6630b4a2f9a7a8cb4316fe0f342138f4e9ce337847384f4f878234527a6c5990cc53d2e587850d098a3cfa6ecc28f05222d026ebcdd71bb20a3c5a04b4b872e2d2a73ecb11161a109c73e4c7d80f2195a6b7cd6f1b453cf679e8c7d0cd93d265d18d7f187e39744274f4793863d1676189d3185d33467a18c9e9e5306647948cd09e8710ec21c8b429a0f18a46834f4199e61bac69c4c7d92f631f44be4f3f98ca12ac69e4f3d92fa25ec0ec8f3b998e197a74cc97b0d6e25f26ddcdbb1d313cde28a8f369e732da479bc1e30cc13cd632e8cf31a722e0c3758d129aa3198c67a86bd1aa13cce1d883af188138f62ba8e3c9e630fbc2ce85c897a7131c5e94e2d9c5a1962797cb7f0b913cb632d889d19ae3cae45388bc9757195c3de8baa9e53157c32f4d53978e354a57dc2c915f60b42793c3cb0bf61024371840a9e4b146c28f8b429697147c1d08b4a9e47009c68e4f218cba2d0c60783af193d33264618cc9113a229a78fc5111d4931660f1834718b13c762888ea49e370a546fb4f198cb60d246314bf997f2197278bc8b31d6a22d278ac14701e1342e32f8cc10d4e342a789c65702d2337a784c111022a19b266fc07100e62d0257ecafd19be2d12783cec1142d2b1e24485e31a0d32a618282c89e0b0c141684ef98cae0c7418f831b06260d741ad865d1df23c14059860d0c1632a40708d2b076633c432c82f509162b1c07a8ae5168a3af4783855095ef0ec41d78b429d7b19840b78d26995318341ae831f19521962786c68b0131383e0738e0e9b9337342af8d249953197424383d71dbe370c6568ca89e0b3be45a6835d0cba0c4c18c831d1e0a3b541d883af16863724788cd3d097e130c6ac4dc987622d341d78b430cae3afc69384ab01663722782cf050cad3c3e11186ad04413c160598f051e1e3c445a68f0d17ea3be41ae865d06360c6418f831d1d7a0d7476886589d7b038469586590866186475e822715ee33c478482f501ea2b1c6214f0586b63c3477c835d06260c740598f051da21962782cd27169a2fd478285509a4f198469186851a4d3c3e13b835b169a3c345fa854e9e233be41ae831306360c7c18e86071e22188c32c4f118cc23c443428d270cb218840b78ed11e1d3c463308d230cb218840b78ed11e1f197407082f5016630046958ae9168a2b1c7848cf09e1b0d7432e831b063e196421980e1016634ac32e8cad1b813c2e6e685509dd701741114ef986ba197477c84330cb13be632b8ef906b63bac33085111d4a0d7477c80b30cbe3c2c76886589e1719740708efb19e23c2624586589e0f157c32b8efb0cbd2fb65f686569df70be477d4f0581c219742af86570cbe00c417c80ef0cb2122c2198cf09dc73b8c32e4f03806e2d12780c4330c46186277fced10cb13bf621e863d0c313bee01880ee9b93129c6e48b7d0cbd3be61ae83b30cb93bde06282c89deb00d45a24bf780be01745fb4ef38cc212ac30f8c3a9de3197c0b88ac89ddf131469e4eeb85ea0d7418d831f1dd530e62ba8c389ddb197c1318e209da31974219848719e13ba60888115170d3bae32e8eeb1dd210cc32c4ee995b62b7c7748ed09dd703840598d2a9dd32b7c56d865d0cb2121c2458ac701ea2b945f04ee59706124c772865a9dcf0f5c5fc4edf9dbe1972772c05d191d3b8e2498dc09d7b18fc75e4ee18b1218ec30c4edf8926370a75ecebd0cb53b7605b80f29db7121c24580f09db302ec0708d2a9daf02d416e82c29da32a9c5558ed11bc234aa76ac3b117e93b4e4b38983130a331c4a98db29da3197465683eb19f93a7674e811d0cb53b3e31e8cfe9d9b198c08d8bc29d972184431810f022e2d12764c2731aef017410e4c938cbe05c41798d1c95d703bc57580f09bf307840c18df89b432c045a24b9b84be09a42ab4bab9cfe2eaa737ce6f09d92ebe32f8d1b0d6a3432694c6611a521ae469f4c958afa0eb42a74ca999fa2e0c6544bf9875a2fe25aacb55168d3a5e74b884f0cae32543de8baf187e3a3c5cd4d6f9ade368274cce991ade324a617cd6f185d360674b8d8096b339145ac4ba79c8a2e9a723ce971c8e35dc46a4ba59c8a2e926c7ce451b1d2de674b8b78975b3a5c5d64b779c8e3a5c5bb4d839d2e360a648ce971c8a391c6484ccb9c8e3a5c7228cca9aeb3a5c7238d749afb391c74b8e451afa264a763ce471d2e2eba762ce471d2e35dc4674d7f9d2e391c5cd4ba39d2e391c5d14bab9d2e391c5d54ba19d2e391c5d04c9d9d2e391c64e88a89b0b2e546c24dd39ba635fa5aecdd316b92e366e98b8c9933374c64c4da59d3236926d1ce991b452e3e6b78b8e96df35bc4ee8b6e9d873a645044ec19d32282a75fcdc902ee198275ec0c71a553aee1d385230a9d3ae60c1821c958f03bc56380f4997b32f432e4eb79992221c4484eb588ea11c45a34eb3830a0872758cd350dde34c2757c5170a322d0a645c97b191625f2756c5c71a713aae11b823f0cd92fb65f686589d5306740d18b409ccf))) (q (q (ReplayFast.packedGroup 6 0x36167ee8d84972b3f745ca8885113530467f18c10984f3f8c61350039f0a2652800cfdd11053ffe7ee88809ffb3e144cb4ffb87d617642c78c2c9ff32e642e84bdd97aa392a63ccc7917ba301a67ac6631a9a1a7c67a4b099d3a046c6784e3788c638da695c0b91a552c1615e8b0505722c2415e4d7d8cbe09847104c919fba3e145708c911b6a3f946be4e9f9fc62d7474f4ff79c2239da656ccad1dc932a61a48ca89feb35ec6b9cd731b053fce0188fee9fe3198c3108f569fdf02cc690c2fb01dd3ece7d985111a413fb60c182209fd712c461d4fe98cbe0bec68d4fe78cc614447ad4fe59d32259a7f1ca6b069629b2664c8ad19912f662da85af17b13f8619c86631c5a37fc37f8cf89fbf11a409e865a9bc702cc6f14fdd90ee3a7443c4eb78cb6227c4558eb69f273e4c32e4fd58cc63f546a74fdb9e0e28927ecc663051232c633183471ac93e4e7728f9319e53c8e1318f2299c70fac6714b3f84c62cfa70bc0e51c2d3bfe6d88b58996705c419c82c0967f00b40e24fa99b6e36ea7b8c38b09e13f5e459813911693f2e09e8887116a22447954ad7816a03ca78ccae10f9a39fc5d14fc196863c9469e4cd3868e33725d5cbab15c331f43d54f7b9126229c7d04e9d9d3a3dec32e4f218abe2dc46ab4f9380ba3e4a5bfcec312e53f563628c6a9f7b10bc2188b42987719842af8c3a9def37840c28ef6958700bc56180f29a2b0fbc68a4ac1958a2b046604fc980a63f225aac23d0a8e2d526bbc3491aed3f0e0c283491d913f367e6858f1c223f0c7de85f91faa2e74288852317ea18245bf85cd0cae314463e838b170219842fc807500ee1a2c7908cf1193e196c7b3834900ba313c57084d709a6154c13b8cd31f82087401b8f1895c3196c02e8349006601c403a866118fa197c0b88fa715c22b5c68d8d1d19be2fbc6398fcb1fad3a6e11880531ab93c660c384f09f9709dc2774fd58bf23f0c7ea8b7f0b9a314463e8fbd16860e2c5c08fcb0cae01d403b80330a9e154413b84d71e42196c1a4805d15c23f5c66f4ae1806602cc5708ed10cb12b8632d80c70692197457084330cb12b866788c9f1ece3b9457080ee9e43197421e8ee2981f19742198cf09fab195c7e18fbd1f9a31f45858fd50bf219741f585cd181e33c479084930b1e3f2c78c8e9b0cb601741a4865700ee3dc478e82770cbe3f140b8818319be02cc7d481fb03fe357274dc65b0692017474d8b3f18a201dc3458f711966334c13b838d1f8a061c2788b351dfe195c33085511962133c2b58c8d0bc93c6663e865d0926196c02e83491ece2e0c62886610cae01dc7b88f1d04ee197c32c8ed100623f5c66f80b301de2b8478c4fd78cbe059c0c18d1d15ea08727eac0750cad3f4e4bd8c7312f93f4602e8fc49f9f360c45e88d29d37061474d8fc504ee3dc27afc97b1ebe25f27e6ce0d0cba01d432b4fcb98fa373412685509f93090c6ae4fc783c22d027e2cfc504393f066278fc09f8b1ae410f4fc38b46383432e80750cad3f065f08e810446014c5a24fbf81660ae25c5cd3f15aa348a5dbc0c71acd360e6c18bb696b3360c5ac4bb99b062ee26c6cd831b192d966c18b649923360c6484ccb9b06332a6becd831af9316e330862318b52cb659b8b2d17152d565aa8b449f7b2c442d28f2e9f77339c17982ee9f73088c1108277030e13d27dbc18519722ba41644b61866e2d827dac3cd1ae13cbe2fc8f2e9f67079c28a86609f6319741f28d689f5f032416a4fad844e2b4410e4be58cc614445f24cff8cc6147467f4fab8b263d3a74ac9a1136e367c6b78da71ba6304474a8c2719c232645198a251e0e3d4c4e38dc719ab33544d64e4f9182332466b8e4e9f5331442d48e1105713e9e6e6826104c6154428886609d6b3ad432c4f438cb6124c7a18b43079a30a27d2c8610846218a7d1c97b0a1225f27d0c8bf110e35ea7cfc38b09d93e762af85569f37109476f4f998aa210fc57b4f979b9a157c7104f9587622e22745ce8b06062ba41694aed95da0b027c9c14f191d32a60648ca89f2312142478cfc9f1f17542f685d09f1b0f4468a4f8b86122fa27c4c05d04de08726c1c8e11ece237a6d2cda51b063e1c42b4d839b0621ba7c3c86110c61a744274f859322263c0f385150cc13e0e12f8f0a95af013468f8ad71a413e0632f82f302ce34725f4c34517d13dfe2c385f30bb217427bec65704c600c465f4f7b886a19627bcc3a507522d0a7bbc107020619b27bac5cf0dc217225b9cb730612061436182ca9ee720f45d9886b10da39744278d789a6319842b18d309a0312842bd86411a013dc663e8bf50a9d3dbe4e189c519aa26b46db4f6d8bf2302a5cec1e70a2219826c3ca311719362e6c58d87116622d4455889f0d4622725d3c55f0a22156267dc66319ee1bb467d4ec198fa34e25b7cb6f1d81368e5b78da2976f2edc5d34b7996f221ba6d2cd8310e13b067608da49c8b3b0450c4c2f985e27044ea4ba5974a39145ce89649ed72e944b04ec3974a257a617cc2f1d852e3e4ec8b8e9ed330d43308c570836105c6624f67829a195a7a8cc651ea139c65568e709e7f2c4c79f4d539572354a739c1a703d239ca7a5cb131e953b660578ed89ad7162c6b54e298866198c21a84251c5137ae6f5865c9ecb198c30f85890c21380e2878e029ec70a0c0c18dec996f) (ReplayFast.packedGroup 6 0x38d41c38b2aa1a33a742198d4ea19f047c5db50cd9c5a188c67a4bcd8cb6124c2128bcc9dd707cc77550819ae642047234eeb84de3baa61ec3ad1879432e4e18b8ea19309dc77550c79ed625ca862c9c5171d2d860a58b60979b196c1e484631799430e62e8c869c8738647214c298dae30a2860c61f1df92cae595840a9dd70d1c77550518cb60d1c08f9050a17f109471b8d54a17b2ed48494e099cea38247b38bed197d373e2ba8f95188a37446e78b4297a3047c5e8500782422f42703c3b1075e2bdc70384ab1ddd35f632f81a11af93ed632e8fb51b0536c64a9865f20be400c4bd897d1b6236ca83ad075200d2f3661486d7179942ee7969044a1731044209866ea16f2e846bc50b5930e400268ac59308720ef41e28d149f47417c8018fa31b663c5c77f50b39c3232f2858c1e3170e088a77bcc1d1ded3ed61d78af71c323ed277ec5891df942be0a48e1e9b2f15d47ce4ef79bf62bda7d0c9b7138d3f2e430811310c534de64d8cc720bd2f260908bc89877157c61d86d51a6d2f2632d8155179141d644f865b20ea3f2c7d0503f9c8a289460b8a331b5a40fa570c5390aee2b82555caab154e3bda5d2caab155a337a63cc59d085e31e26c6cd8d17492d965b28ba49b1f36346c74ba996ca363a608cc1117513ff67fe8d96a15b3ff44d350019ffa26925bccb79200136966d29000977323645dc4fff90da3ffa7c9cf930cb5425e84b865a9ef33de432e4add86422b727dccf0f1f7137d674e8df49b07360c32e4cbb9976197265eccbd0cb9373e2868dce99a7334c32d4f239e46197a79fc2310692077c1368055030a08a2587cb0f1e7d34062fe8d009aa72adc6a950ab84fe037417a8e769d27144c7494de38522378a7a7c58d1e9d406e213901a9f373e6c32e4e73850639ca76cc2971db13d8e0f08f62984f309c73350a980562d6604e8105006a345a84dd09b16b13a9e2af8ea6a14f0fac6c14c33870a30ca7a4cf49145d42967b381471a713aa608f81211d513b167628b589e973d2c5cc50a3892610942414d0f991e2b3c6874d838926109464f4f7b917a35ca849d0931ef5391e7238d829c7715d471d4ae195c2196a850cc3f1769427e6bd8b53187d42762ba8f9ea137221c7624cc38cb6190c1d1849f07a6330a5c9cb93171d41b68369060a13303d434080f299b700cc66d4f739ee63ffa801c985200541b62ec83f120d9425e1a181f31f12060c669811f19d542563318b671ead40861f59020a127420445e509182fa356281dc18520753f2e61f8b571f963b2a847c7e301461f82829c27320a5423616086910575422e2ad85710aad42260a08c9ea10f02740828d16a10b31042e45083980e13ba840ccd7113d41fe1c58c40a02722cc45a81392025378e06c8de2a0eb227c45e8fa120ea3c5a83ec8b3116a3c5c09e8139199932ee24a8cbaa06f040c81b507b9c8a28926d8c50103ae2d645a9904d1b6141e65a98d749e9f109c7a750779c92322a74ac97b12fa3e8c74a50759ca230fa839c1871f893b4e8018e991da541c64b7905ea0df31f40a28c9ea0db31942e7506b8abe1542834c9bd137e08e4120866c9a4300c4690506791ae2ee2832c44d08a233e275cc34316822f0475c506390d63ffa830c5cd0df61722829c1f720a53a4e1cb8e929ce32f047388b40a0bf260c801505d80623c5282dcc7d1e393c2e2af8af70aa1409e8138f0b1a3941665678ad91e1d415e13b82530aad342601980311a112dae02f8b6a9d2710a47495055937a26fc808824104723c2268cc1cd1a31414e02c821ca0a3030c66e504f987e224a826cc3f1af52d564de89bf1cb62d527c2cdb31ebe3e12825c95d12dd2d562a58b54a09326c4804c983200626825a9c86110c63b2c5a99008a08f26c47a3504591a6360a821cc3f1126229a820c2271f5a368281fcc991d3d40f60bf8d32a0773eb45de4b978b0e17c45cb503995ee2c8a78dc1f51e35309e4d189b11ede309c4e15037829203c27a7c3d11e9d31e61dd83c71a29378e08f8de298eb31d463c4add862a2f0456e82b8990f321c5a05035969e2bda819c05d1e1940c67998550a05f2bdc2a84cd98c5a189c3374f799ef232f624b8cbd0dd233ca665cccb19223e1466c8950a05b0f0c2d5502b9b663e12814c4a71ddd409e32f82611a393d5e33186231ead3f7e4598fdf11692f8e1e78be2a04b19741f084331a71408e4bd8e2b12f92f0e0f98bc2a043124c241501f8cba0f8469c501d9d3a046c69c500b909e402a80dc3e7079a3eaa805cec7201540661c58f50a02f0e2c5c04dcf8956373a6c3cda71e0e361a80acb8d1d3d404e7ef8b44a023396c5a2900f937a08f44df500d8bb21742805cc3f1d1e3f726c3ca25142628cc5108d871d3d402620a841d168d401e45988bca00b2d4c5a34db599963e127a4c5bd0b7e19ba570c56f0a7639046a44e958a022d1a583c66306660cfc6a64c27986a266a643cbc1190d2ec65ae8a3118222e345d88ce199c2309a581cd1d19822c0c5834fe39fc63a527eecfdd15c23d22750cfe31d413a5e5708fdd1d2d3e167c28db49c8f2b847ee8e469b2f3e146cb4c319f0a30c25bbcae116ed332e5708fdd199535d65708fdd1ae93b1e5708ec69d8b2b847ee8ec49aff2b847ee8d7e97472b845d14ba195c22e8261fcfdd187d32767ee8ae11939)) (q (ReplayFast.packedGroup 6 0x38645908bd715fd3186363831d1f32060c6994b2187623394590855309a213ba57fc433169e2bfc6308e429d7715f475d8df698b72fd42a74d598ae2154a643caaf15522ab46434ee18c423b825e2ccab0c313e6657781690cc1354e6a98133027619b257fc433168637441e08e429dc314747704df78cba38646b44aef95de059c6fb4ad38cae197464f90a51706124c32d8055197e2b4c6894aef863a37dc5778aff06320d7432e835b169e197c2af85111f322f146ac8ebf03fa196462d83af15ee0ec482b821d00be017432d865d07ca124c7a1844319f92f1678e865e95ff0d6c766865e9bef0d6c2888df70abe31f42a84df7863a2abc55686c70cbe2f2c6fb4c61816e3182697c3cf1c8535466a88662a0b33d9c7be4acd8dfa172a56acad5159a088a6e4c5530cae01346e44e4f91223adc4568e4e991f2db41e98c8e977b2adc558805317c2088a73ec575098e13b2790cf671d3a04fc69c509383c2060c6ac4fad84da06147d64c9d9756360442b90631126327484986589953060c14a8ca89aef060c6bb4c7194663a7e64c8e9e9e5f198c2888cf6a10335d48404ec5913e3b127a4cf491459365e0b78ddc9e3f1f3473f8ec6a1a725448694dc58cc2144c6e24ecf8cc610f47674e8d8cbe09746494c698cc614746344cff8cc618ec67f4d4997c2349a6f9c22304ee13b256bcbe11bd22b5a87eca1f142a288451a90fca07f287c81f4d078ac2341a735ce6b171937d670b82f905dd434632c90d11c220a2467650d18cb243448518df5033206ac32f855f1be631f42a850a38cc614448744df39bea06ac0cc865f0cb2195c24381a9035a1454288850f0a2638546f985130a1e385432c848718fa428a6f9c65b21ea37cc1d6835d19e643bc5868d48a1a337d432c865721a210cc7468df5060e3c7c6fa81990cbe06ac86885111b2d3c7e5558d3c9d1b3f9c1a58e8d018a3c7a69ec343030a414c67750d19bea195c183866315563c7e0388cee9aa30d145f84df59bea19646a88e1119d935466fa86630cb210cc243830701ba354463e8df50cc6195c03b8f1e9aa3197c17983e11d820bba651cc5f02f60b4a653c65b0192329a6fac6571bea328c32c842521ea196a651cca31bea3a741448d51060e434428a83ad03e6196424384250cb634f432f8f2f05e60f8465a82ef039e074c0e6835506ba0d3c18b902719e6009c5c18bc1018631c269ec55f1aad43466fa8e9d0512354432c8487084a10bc868865b075a38a41ad835d069e34f479083df1cf934f632f8f2f05e60f8465a8d3d19e6073c0e981cd17060d1c63880bd177a015482c8d129947039c0758bc11bea328c697865f1aa20bcc65a81cd03a62bfc07380e901d637d474e8289075a1964243842519e62e0c5e28d3d1bea1964144835b1c512f165e28c869947196421290f50cb54346212865b06aa0d048684d2f81ce03ac5e08aff01d237d46978e7d0cb2109487a865a9cfb0a241d68cf30cb210bc6a4835b1c5134be243865895db2bb415c4ecd8a16365a6fac3e10cb237d41448e30a1ab07c486a50c18a2243026b0cc311b313cbe17881d119693d5613b827116d13eee0ac8ca0a1f30374696cddd01fd44060398b409aa33afc6a88663220206ac0cc865f0a22157c2ab84eb1a5944066a891011c221964676c66308662f92880cd510cc6440467685110cb243a633184330c46439a880c3e10cb60c1c139803b1aa2198c21e8ebf030a195c880807121d243e40398fbb092641ba782c0c91e093d6e33184331eb541267a29049138535461f08d51033206ac14486590cbe195c2af84871eaa43d41d68f2f1d3a10cc2178d571a9235841ae8cf29e5f06ac1d682890332197c2af8d5721ca3c7428a8f2f1d993d5632c865700ea3e6c32d4df5890e3b02880cebf15de059c87c4d5187c2354432c9101084a196c87a8656a203440432c84871d8135461f0910106ba19642438bf8978b196c1a3805b178a3cd405e90ffa0b22d126a4cb691e420ed470951018512440432c84871a920c1c880865921fe3a742198e291aa22bc40fb82af21d20bba87fc3ad07c2121c87f86a9055e197c8358f1d203e37d428a8f549a93352406e8ebf060e0bbc62886a90cbe157c32b8d2f21ea196c73e8ca2a1f3197c2af90f8a20301dc32b4d49860e33b465c865b054a31f46a450ff85de03a480f4b4b875e2d2a87ece9f1cd62e3287dc579075a153a735ca1f182e39aa69ec579075a2da2818c2a705a5328e651906b206234f2874c0eb21d143e632f81cb09fe34b6696865ea1ef196c0aa90f09f6f0d0c7db4d3d87622bdc5b88d3ca1eb00ec0aa90ea96b7027c5ad50f3817e3c126a4c3e105de03a47a04d419a823524375865a9947197c37a8ca316e143c632d83450192323a877c4871f7a34e2795c8911e564112652c2f9194943b65d98ce920c52aae1a18aaa9ca702fc16e8e52a1d709cc81950e981ce2d027fcc5d90b0e3fe285ec887112242f432c50e799f21bfc67b50e59a721b6467e4ec1828a3b02871c8bd1771438613b8552a1bf195c3de8f18a1bb2acc5588ab51cb1436e4c38ffca1b33bfc66b8658a1af331c4a94f2f86ba1444331507fa0fe3cba86ac1a7207934be2738d2ea1a7259c663902a9657124c7b38cfc97772c5c62b4e338a6a38ca796c8911e5930466088bba9c6b) (q (ReplayFast.packedGroup 6 0x2bdc5c44d3b8cba125469d4aab86122aaa8a0c5f90b9944fe33183430502307a7e0c4b9094a3f0289ec5f920c144ee45588c0a0e3259c66390709d13198c0f18e88a25f198c08d912e959f2b3c56c8222a2733f14330513790c2218c20c841f0cdd44d62468482a26731746524e639f4a398a898c1651c4138de13186611b9a14442aa4d1997c205ac68c4d4f816e377a615cc2b1a9e198428a8f9c964f2c9c27a4b47968e38dc1ce845ea25f198c1a28c2a9a1b0734686512d94ba367a5abc5530dee1542840c88721013d3e1f78f4e990f321c3314e478be2172278bc0750cad33367eb8ccd1e2d35ce1f585f30b91352e71683391a95376e32f82630062376a86ac16921a92f8e217859d17c543b67ee88871af62eac87690bd0cb235cc7238fdf1e2e2d5c7654d2b816234aa748c2931d2140fe7a98f4516de40fa667c86310c222cc45a8fdf08ea333a895c3391d0944a65a28ddd00563c52893c6611c5a05c4694512581820b42891d1131dfd3e8e4b7905f1f4625f2889cfdf222532560d08c9498e328946d48c709a1b05ac6864f658a223d92890c24b1b9a155a88fc2ff05ae3c4288ec07718fa153a88dc1e317c208a281ecdd916822f040b3903ca23302dc1df8d2099a3124c668511796e23c2a88ac2811c720afa7f8c6630b123fc2889ccd71e2e196c5a88fd7168940a62cd9028a043121c7999020a00b166c2e74e639cc640147654f2d823619644438f2ca2232d0c25f8fc0990f163c643505d81b64172887c17d045a0882748c2f903323a427fac65b113a335c7fa500d8bf24032886c1e319ed321e3108d4aa01b31948064c4f989e321a885c2f9179639da884c105006a02740158bff1a2d2ff613f8bfca20f198c19c82811aa144162cc91038be217227d1d05f1f4614044bd4f439e86197403a86569e873e5403b86569bef10cc32c4e1387be384a644c6630b1e3222721c281190d2bfe63e854e990f2d1462f8c869643021c0458d3e988b15f45d34c5b82aa00ec07f4dc185ea313a7d8c65d192a3ec45fa4e8d8cbe06847464def8cbe06946f74b6d816a040484c4eaf8cc63abc7ab4dbf830a36fa68ec11f024233ba73bc0dd1ced34c66988ebf1a39327666f865696f32de44308da5175a20f434d88629a5f198432b865f04c615aa7c9cc510bc9420e20290829e833d047c95081a1021962586cb0d1a5d2cae595865c9c0f142c7034e479c8e35fe6bf8c9c9df335fc77c50bfa17e1962753c50b1d4d32960cc8ca496c3099c5b05007a00e198a5e8cbd10cc5429e853865ca05314348144feb9fd61982615c6631856353a6a5c6631a061be467b4fc99f921972614c65b1852352a7a0cf410cb94396872865ca1db43b47b94bf7956a2ac47654ee995762adc7654ae992a613544a84b638afe17bc5b14c3b987619827c8cf910cb931862c78ff0a1df43bc32e50e7a1ce198a80aca3114b64052788c2d30d2e0b3a577c03521f1420e247840321052ef67798e31851238c2643c16f21192afe21986211a052f762fc8bdca0af0be46854dd1875a15f45b44dcf8be23ccc2e44fc999e61ba464f4acd959a1732610c18318413cbe30f8f2e96fb09cc04c4d1f9bc234960bd8f8a9b3f26dc6cf8d6f1b4e374c6088ce1193228cc5128f071ea630d44e34aa9955e2aa45e0834704392bce13b826f0aa531b62ec8c6c974b418c6748f729e27287c7228a2521f92b4e0c384c70441328e6518b449df332748224f1b84ee15d411150f3968a317c8794c038aea300a621c9c51e893bce779865895972b2c6214f998cba0fac6b44bc5819205540974ef398fa3bca562cac516893bce1ad8ef30cae2f147cc8f1b1b9a157c32f835d0cba10cc32b80311f320c6418f8cdf1df20fac5694f1b8cc201cc78d4ef38aa214443308ef31f32195c5e28f1b154e3c4a78dcf1b063a0c4c18c835b174a2bcc5a082231df209dc026855316d237346924bc586b614742ba8c7d0a9d30166028bc495ab0bd47df4f1b80a6016478d4ef386b63bcc3308ad506b60d7432e8ef30cc2195c2198f99063a0c4c18c831f0062347c5a68ef916fa014c7e48dcd1b9e2e0c24986e31a2637445694d1f99be195a56ac65f18fa3c726e7c65d1b9e195c04d8c7d16d2379413b8ad51a3d2df60598b7c9de73bcc32b831d0626415c77986571f322afc18e8313190e14445798d26a0af197c1319057009a08c410a50579df22e945e54c87863a0c4c18c8c8715e62e946938b410abe3be482b8bbc9de7195c7798aef1dd93bce1ad86570cc214447cb8c7d0aa13f261ae865d06b619842888551063a2d3477c8af717f6415c7e48ef29ba30d7432e83b1075e3744288831d06322d3477c8af715b212ac7884b0382922c0a577c35b0cae0c741898aef1a4e31f478e4c87863a0c4c1ad8ecd0aea2e6c69f8b8b190d2bce5d282311e352bbe7cc865704623be466f4ac997162b22643c04b1e373be45a04f999f323c6c64386c706ba0d541a7831906260c7457786591f32198457982e105c60b9c63082c905a62ba432e8be11dd2195c0158edb18fa303a630cd270cad321e363835b06ba0c7c18c8313063a2bbc32c8f990cc2321c630819f15e6197c5a7865d08662fdc32e8b6d07a60f3c32d8af700ba2e247728fc51b8209dc62d4bf797ee311413b8575043931162fd8b4f188a) (ReplayFast.packedGroup 6 0x301e17c8c069fa73f4c79d4bb197562ec441e4fd1830a0d241398fd09a6f326c69b90011342367a5d2c84f1749367e50f8d9f1fc5398e731904c9a3b42d48008f119fca25ba673cb4119ce2b52660c65f05e6330265ac65f039a32d2660c65f039a05b4660513984fe0c0c6df83492272198c78881990356347432f8d650cc23b3469e4f1184e60614181827f1e22455462f91390cc636fc1a4803700ba072c0e9865f22ea198c13f8ceb1b6607cc8185175a2ea3d8c7b98aa8a2eb337c32b5139830a09fc788915518be0d241818dbf04e600dc02e91390352337c32b51398396074c32f8c7d227201dc32b51399e3a2e2489c5155a2aa01dc32b51558cae01d48aa91750a1619746998f3f0a7a3d6c32c4f3fa2ea4554285865d1a663cfc1d783b1212a196279fc50b0a9d34ce32b915522ea142c6998055060609fc6df82731e7e2f0472b865900e233bc81e8e710cbe3afc61d51758cae0d240c2830304fe36fc8aa91751d923cdc17a866318fa416c66f8f290cbe059c01890269e7f01cc32b5175a2ea01cc32b4d3384fe3d741818dbf1a65455602a8ab104fe0d240c291550cc23cfc139911b1f8a198c63e8b889a8317142e185c11859350e6a183fd1a8133ce5c1814f19e533ee67d8cf71d3a38ba844ce9d170642225d5cbab20c63ffc7c38d78a2f319741f58cbc9fc7266c3308a1f1fc5411644386591f9e411466b889f2099353e7b38d4e9dbf109476f517798fa303a681ce5d20c532ae6558c251a05458e72e904c9e230c0c78850919bba42446ee823504763dda84ed09d22c543de32d8df121ed3ace1a1818520a53d567948f551e6e142c1a18eb298c7047c631517597823f0a897c66306ba44ba650c275194145ce1ad8b68a2e315d428f854ea2c72d247cf82771d712d9618290f89b430afc35482ba996732cc5768da0a2bf0fac64f4ba19742418c7ff8f87216d2e968b288571ffe2ec441e90b697e32ecc8278ce9107936166c28bf0a2db2ed47ac8d8b227645b25fccbb51eb2362c75b916c96ef45945bb500193124002856c98921593ff64c48ffc9b23261c8564f6b9ed63642586cf6b12e93b0e7618d90977322fc5dc5045917e41125bccb79112942065bc8896972b2de45ca4da59b4a22527accda5112d2ed66d28b949fbb3f745da4d7b9fba35ea5d9cfdd11252eae5d58bb29b032eac6c04ba197422eca841c49921053f067e08b42955b2ab47ac512981b644a26bfcd7f210140862129020979f2f3c331503d97de40f258acb1516193bbe2cd8eee98b331647ec4bc39786198a797cf2f0cc52afe55f8662a24f188c8934e3784c238da563c62b158d3d967b2866298c331843314ecf9d9e198a6b3c0d91acd4096812865c98d731ac3314ab582f22ad275acb191d693dce7668660a2d73c5c8b54c3d8abe2dc461e516b8f7a41a45d5916b1ee6121c1eb8bf8a2d72eac6c08da5119245ac21283eb197541a64648bab1b0236943e690691cfe2e948af916b16ca109483391631fba3b7c41e516ba2be45aa8b7c55d0aa52fc66c58bf0a2d72d948b59066a2db419c5b24bf197e22d928b5c8971d6d45a62d18af6a2cf0fac89e4f8197963e028b2cba11b01458e44b8893199145861498e76999b03245b9513b8cb6227466b913a9f4b3f7c5fb8fa5199932d60b68cb4a2bf2e5444b8d8a9d9f166476750698f9a39fc5bb4e739ce6389a82ad0550216043483450d99ece051c8724d67818a359a6bacd7521b1434e869865ea2bb259c4b78ed2a04b121c812515b944e39b28accc731fd1455e17a8e1705dd3b1632f866102e207ac56450d9a1b23b12791c65f02e23c8a6cbcddb0cc13efe05980d91f7e365c84c4d0b8cc208b475e4c45875a3112668ccdf0cad352633081e31a9134ce66f865698cf0d0c6335135884a121489a4b27964e13b2818d0311a652c2e3318b6717c93b4e769905e98b33bcc62c4db38cc607cc1ad8d4c9e6f3cdc5ce8662a007417c8018fe51b653e2e0c08f8a96272c4c5858b110cba0fac57b8cd097ab2f545ed85fb070e382a603c1a106b60bba715ce2b180e342a8aac0c105ba0b328a9cc7d1e2e327a8a8c5e90baa1742817c5a50b4640ba75acb1f1d69453e4de8545137d453608c8eaa98e33c1c6384c638cb60d146314ca182ae32827fbc0dd05ea3fda6b4cd690cb92ec64278ce922952fc6727906698d731ac3638bf0979f37c45e74e6d941e305c7368dbd17613cae13f8c4c987f09dc2be8f0c9eb30c147ac818305a9402e8058d7a959f196c02a8acf1a253a5e78c8df09eff0fac7bf4d93898e17ec7cf4d919b22364c7f289729e5b221c7274f1984e601740bf8aa89af32eac6bc50bd97563dcc85e8f191e5a1f3432b8e7f1d2d3cb67b98f2d217a20f478c884f1af230fc32c8ccf1e563a741f5814319753c6641e8f73217a397461f86570f7a3c64796914d0cb60fac74e81431975453608d8f73217a397461f8f2d107a3a7432b87bd1ad23c627c4c1f31f1135a61f58d689e57196c44f811b110e23247955075a0ea4112796c65d11963cb4822514b90ae418a8a4cb711f393fd68338bb91e5a232285ec659110e42f48228ff5023623228a3cc411ae52f0e1ad8bc29dcf3b9c32e4d198cbe06947914d578a2a07cc6ab4ab595762ad468c4e4395722aec55a83391c8545162cc8ce2a287))))) (q (q (q (ReplayFast.packedGroup 6 0x3247e686631892334c41e8bad1e52221c6d287cd1742393c7fa88c91b0a3a7444f865721be0fac7268ec10cc23f9c02e81551f9a198c1a3914d14ba121424484771be62da48098035187d39367e686631fce03247948c4919a60fac74e906e9893124c2128f2907d641ba794cfcd1fce198c6f18f2d1e52195c19a8281068e378c06482fb0062337c6248d7702ce393415582a904d609d458281491bbd3cb60fa8cdf0cad336e86e865f1cb6403c8088b551bba2db427e8e1f18a2336a7f3cfe70cae01fc79650b9a1723da261ecc3d07e232ea7f3cfe7195e196a76ed03d07d638342cd8f78a0ab41544de89bf0a8e2db476e8edb20222d4485f4f2d9fce3cb432d85f120423dd2796cf2d20ba3f3489f505d9336259c44e865b19ae20f45d68bb51b1219846e887cd17423d6489d905d12a2363c32f8cc71b2a30c47f38b97141e39744e78fcd14ba26b432b87bd21be39fc5d988a721c62dfc85a89b51b3a35bc4438dd10f9a2e845d988a70cbe2e5c5078cc712a2273c66b8967147626b48268f7b12b625bc82f89a11b8e26c47a98f071d42284c1f58d0122823d146e791350bba175466289c2a0bb3cb432d8fe70cc217c417d8151084a195c82e810907d6383424983d301f6373c2cd840d16d241fc5b58c3e9e5b3f9c32d8caf87d6373c8534fe79e2e196c7cd8fe69ceb18bc3318f2905620adc5ba8ddf1cea32ba7f3cfe700ee195a6b2c967218e2dea7f3c83d175a39747e686630686196c2128cd7113a259c52e89ad05020fac7f38c351aca44fc85e88c91976195c3de90df20d22eac7648f2d161a25bc7b58ffd1b32259c44e865b19ae3b244b78c35182e273c50f8a3b135a221c8268eff1da642b44da89c71ea62dbc6d38e9f14662894783913d141d3f9e7f383eb0cb610942498f1719f93f9e41e8bad0cc237443e68ba11eb244ec44e865b19ae2ed46c490df22fe229c8718d8d07d63f3452e8485091237ce41e86611ba21f345d0917f114e266c60b8e5d12ce221c8268f7b1ed6431c5bd8c311be63b4c77f8f17119137ce4d689b51b3a266c33089cf14763f8c4d08dc7141e26c481f9061138617d42f58cc4a1ab43546f18e269d8b3aa47624ad395a637ca8acc65f04c64562839cbdb09e209dc83950658a22188c219906517ca3f9c5f38d5b0b46113c5cc918c9d37378c5e04cb9850232e2886cf37221939ce32b8aab1ce5414e139803b030a0c2455581e305020d0c7db90531d36328c0159087038e01cc7b18b409da725744b78ed29b6b435c6da4dd581e2041c32b90371c3601547558251044545be2b9916e9b430bec6d08dd518bd3ad645a8eb511652aee55d8ab91fa52c5e58b8b191d292c7658e8b1f1d292ace5588ab31fa5464e87a865a9a5334a459080891c3d464667c827f06962bea8c7ce5f17f92dee85a90d71a39442e73b8d718cc60ffc1fc838b1ae22fd46304b258cc610cc64350199cee4062764cec912b93cbe33184330b1e3cba80cc6630cb63184290852320313ea6330899d186a3ea27afce9d18fa050c80f4ac78aca2b1a69dc3ad1a7538be33081e304c600c417d8d2321ba2b5a8acc03116da05c48ac4f2d9eb23cb47fa4e759ece39d273bce770cbe17647178e9d1ebe196c08d83f9080e17442c9859108062bdc64f4f5f9cee197c1fc8f5f164a0ebc8064f5f9c5e050c8534e779c5e39dc32d8121023e3d7c149910a9cef31f432b8e2f1ebe01cc17c82931cee067c5bd90a6a31b2bdc7e44d078912175c6834f5f87f244f255bc62f12f62adc0d88e08956f322c55b897b1ebe06cc1cc846516e938be717865700ea31f4853513380e644ca8c5c65f0062098c0b88ddb0d663fa2652c2931949301e1498c069a87196c212839d08ca350a8c4c89d0cb635ec7cd883ca2e30ebc8b8518795ee3a9a603c0dd180d34b66878d2ca30b25bc85e895a9d5f0fbc75750a1a1424112801d0031341340e42b8d02a307036c06f8fc8a30301c48804f3f913e3cfa8bfce5d209d3b267648efe9dfb2fd43108efca11b10cc7704bb9a09e2ee2718c1ab06b638c2580cb01211942162f89084a2fb417c856517b910e393a5dcc89f114e3b245dc4f8782e20ce45c54d458cc2098c0258d449d47431c7514fa59f9e3e948224d1d92b6347279fd04f1e7d3ffe82790a0999b0d2466650d5851e4352794c3430502353268ecb0d1a393b26443904c9ce3067c6f8503d8be23cc2673c65f02e237bc6734cef89d2154a84ac66306860a4c6a64abf8cc6162455f4f5b97960bba691c66102e20ce46914d458cc205c419c8d3e9a9f3c5c63e901e9aab196421284691aa9351e63e8b6900ee195a5bac6590c5e2dd46a38d4f1a89415e82b865e9b87125c6e1883d175540068158fd71fbe3f4a751d0b51d46400279fc8a7208931c650f8d911fc626d461a8d9b138e35bc7a98c709a6740ac2a58f5e955309bc8194f7384ee09bc7ce4cbd8cba0eb465e4d139706124c689503185ea2db273ec5f11cf936ce13b857500ba2be28a6c28118953f2e43088631f964534765517584ee093c2a75155843e1af41124f8d96862e647c6512b8cc20bd45b6912a9b3f397c1f590d91cb13b1632f8661067209747624aa7954e37c46b64c9b92ba326a79dc263224d3f1e0f28fc695cb2b9457180f29a1b343432f4f718bf63dc27d7c3051f5d) (ReplayFast.packedGroup 6 0x3a444b3803105f240dc1828c07139e0a4c52e89ad212a2c1c19a8f3d20aa40ac4e1915a96b709ac5ad515b9b6e3d146dd8a1322b53e361f58ee32019380e8538b131dc62cac7998efb1c0602dc7c64c3d987a316c5b986570cc601740aa80dd1d1242ac867866104b231f48954c3d8cbe316c32d84251d12198461e8c5b1d12198432f855f16e642ac17a865b084a195c6c485d90c5e12c45948b851a12320c5ba8399190a382468a8e750492452479b84e5161e3c2a6c4cc5b135a23244a8883d175a2ed444e865b19ae36245d48d3d12ce197c6638d951d12266c61887cd17423d6489d906716fe42d44da8d9d0cae39fc3308c1714ba283c44388912176256c8388dc71342368c4d88f6f0cb635ec79990a69af7197c62d8e890cc234f470189ad1192254441e8bad176a227432d8cd71b122ea44b38cc71b2a266c61887cd17423d6489d906716fe42d44da8d9d141e2dcc32b80dd110e224485d895b20e2371c6d18e7f182e109452e8d7b0cc20fc41f78077222d35ee3de8d7b1dfe434c6138db7171e3c1c6d48077139e3d145098a271cda36ec5958cda9edf287c03b88c9139e3d4c3de8d871af63d1477f90d31edd34f632b8c5b16e6198c0c2829306860c1406e8e8905ea42ac3308d3d018a02cc16a909905b637740298c7d1ea9316e62d866316e6037432b90cf1a92316c5b980dd0cc6433c32b835b02aa017463e912a9e5307dc79b8f28a2572da40388c80a1bb037486e912a98b7196c21283eb092641ba7ddc2751f752d8617b8b60a3030c1c06e91810186316a6f2c425092a37926a4c66103c60374818833919be05a46a490dd020a0234694513180e2098c5e5913116813f9e7a78dfb15ed30de33181e3186d3abe6f88c58a0ab00c482a4d399a723ab41f88eae95ab2e747e38fe1051a2b526b6cb4118ba02bc6b64b739e2e2dcc7f38657090e3e6c773919296e73f9c5b98ccd16e63a648bc86611f9a198c1a38c1f1c22338a74ccb731fce195c87a8de787d632f26e3c9ad1b8d32be4de89bf201e3bfc2a39112a2f345e4657865700fe37428bcccaf075a45e2657cfe716e643d432b4c538b22314a5b9cb730cb632bc24a8425075a379c7f38fcd0cc63a641a182811ca645341848cb9030a34ec32d8caf092a10941d68de71fce3f343318e9906860a04729914d061232e40c2855f1aae195c6f290dd1cb241047d690e09a7719840f1913f067234ec32b8e731ece437472c8e9320812dce32b865f0cb632bc24a8425075a379c7f38fcd0cc63a641a18b731bca00c407c8e1e9d272f8413b8dc89d333a647e68e9318aa1982749ccaf0cae3a6432d8e931d05315633183eb0be631541a18c1e9d07036c24a83eb0be60f4c6718acd1e62166c6208c511d060e24019840d02123c526e3cdc7136a364478890ac9d3332bc32d84251ad142e603b8656995f3c5c657514f98de453c85c4d739ae63ccc8534caf8cb632bc8b38fcd0cc63f9c32b8077139e3a6441e8bad0f9a2e847ac913b1192419c8b68e7f0f7a437c8bf90bb1ed63acc4a8895b161a436c32f865b19ae297451d8a0f20a6305c4cd8d371dfe221c8c44eb39d660d0c0c28309155609cc01d8bef00e6072c6f08bc11f6e40ea7f3c65700ea3f9c7e6866301920d1c81f84871fc63d7c66e4fe39f3640fa76ec3eb0bf2418281fd03f1dba195c03b8fe3186a26b4675865f198e259c4648951107a2eb45da87bd17563d646c58ba91b2a195c73f87cd176633248338b7f21b636647e686631fce01c402e815521be40fc81e8b97141e378c72e8a5d1476273c8368d6f12b625bc82f90ad136a371c7a98f071d42284c7a28e67190245265b483b1229140fe4b38ceb0cbe331c4648951107a2eb45d58f591f9a198c7f181e31fce29744d6910722f642f4090906712b62dfc4b7905f215a26d46e3903e98330fac60c4c3d987a0fbc65d503f986a26b432f8cc712ce23244a8883d175a2ed45d58f591b162ea46ca90db1b32195c6f18a3b00ee055402e89cf190240fc6a38e669fc73f8c03b86569fc7266c4b38ceb0cbe331c4648951107a2eb45da86611ba21f345d08f591b162ea46ca8c310cae39fc3de8bb31992419c5bf90b521be3f8c65790f0a0db2e844648caf1e7d3f8e4e7865f198e25447e68e5d12ce297460b8fe320be25bc4ad888721413f8e32f8a3b1fc6283c6e285f920d93ca66408f9c99d7195c03b8fcd19d63f9c7948c491fce01740aa8fcd0cc6378c0f1865704c60ce470e8c971cbe35140b880310be20bec1408c811dae35246948b5901be31cc72385ad09e9312602e81550cc6078c1a38c491d3a31f432b803105f62da478d8c3f040200d47be8ad701be4292624c6570cc6378c658828f19bd33ae794866121e232bc79450f19fce01740aa86571f9a198c6f190f1024232045b48f331c19320613b8c3f00723ae2794cfcd0cc63f9c6f18f29190233aa794cf29075a45e2794cfcd0cc63ca47f380c91892334c1888121217a227c41e8bad110e369446489670f9a2e847278d851fea3dac8638e4d05f63f34331828102e23b5c7f38de3068e45347968887139e017460b883d12ce297451d89ad0cae437c1318031178e458c63e807319be3ae42fc90931bf209dc04b823117c237a45b48d171fa634a40da90db01be254c830895b141e3e8c6384e4d9fce)) (q (ReplayFast.packedGroup 6 0x3114330858717a60d748b88c1d1a1e190c21284c70aea124c1e98ee30bf616dc7e08b270b762d1a687c65f00e6098c01884c70aea196c064834502aa44c408f8d0f1db2364c6098f25168631cc6b58bae97a732842ba910b17a531166508dfb183a40e27ccce071645346632f81711a31328678b8ca108663e642438d4e9f3332842198f990cae311432f916b12a632847d78621107a2eb45b98e5d15de287c61580c906920c1446489ad0f9a43d486f8ba112ce413c7ac8cc920ce3b0c71b89cf0b1e32a452d8f2f19f619844ce8b9d0a46148461a82631d0230c46cc8fdf110e42844ad8d6512de26d44e38f5316de38647da889f209a36c477f8e671e8a39145128dad21fa36ec6db902b1566463a654c65716e601cc615805d15de32a487b8c7d214d38de03b8656988b32847fd8faf95de30ac5b982f50692328421986571f5e0eb42be8c450cbe00c471b90ab16e6328432b865f006210cc7468ddb192a148475d50ab8cc2144464a90ab1ba23bcc12a8dd51a713ebe32b80771f5e197c5f2865716e63ebc32f8031194210cc5778c2b069209fc62583051cd2055406e8ca91d1205c41318fe917fe43cc5f0804d1e7641647d98cf718fa3ab25f2c66117ca3284288862315de30ac5b9834904fe3c1406e80c90866195c77982e919da41947308be70b4640bc66e8af71f2e3c841568d2097cb2dcc32b8aef185632a45f28de319bd31162be83ad04fe0d246258c451b3e153c2908eba9f5f195c03b8ca11f5e2dcc06e88c9107a2eb43e68ba11eb23974650843321be413c6649067176a362c6c68aef185633344b38cc71b2a0d2413f8c4b0cae0c1403b89cf01923f7c60b8a0f1952287c4d68c35110e428486390db1b3235bc82d899d1a920fac6b28a5b136a271c7a98d871e8a399c838895b1d92254444f8b2b1fe633427d7d05b0cc12bbe6f38aef19423ebc61584330cae2dcc02e8ff90cbe0be40398f651ff2197c32b803116e60be461590f500ba328406e8faf0b1218841a48433221a41447f88abf1ae216cc2d88ad309da37a42a68edb181d3d963308f65218245840cf90f69ff33dfc7d74aef99423ebc219865716e63bcc7b2866115de3ebc6508b731de62afc2d88ff10a4614847fc4aef85d2376a7efc1551fbe2bbc8094faf9f5e328463e8ed09f5f2dcc6158faf01920c1465084330cae3fdc56a8ff716e630ac7d78ca10866195c32f8bdf1b3e30246f54bdf8cbe3fdc5b986571856328421990f51a9217c42cc83eb17be45442e885dd1f22311c8418c7d1f912b56330817104c60374818815500e62b5472f8aef1689367e33080dd2062097c0ef8d9e9fef3fdc6508b730cae30ac288807721d231f46f18f809f5f09fc1a4817d05b63eba6eacb7306a60d6406e8f671ba92d8e5ca8d8b110e2de26f5c433075a37ac5b183eb22de16648728bdf22a212243374c098cc20eb40f18c0921ba0fac86c4c099b9a097c6044f818aa2373432f80311f0141465b9865700e632842199131169a41447718efc9f0301c47c08cde9fef195c65085110abe31f403b85509a93378c6a44be596e6195c01880dd194210cc2888be51fee171c0cf8be70b462bdc8528fef19bd30ae32d83eb18fa360a744c65f05e605c468c8eae994332843308e891856198c0648c3d090e334c76f8c3c99a7334c74e83d71d81328661586630cae2dcc0aa805d194201cc653865716e632840398c2b22e630f4243805d0cc60a4c1a18aa71785329e653905121ee04845e58bc118412f0e331829317a2401c5e18bce9943198c1a18b73060a30ac8b98ca10cae01740aa8c3d01920a4c243865f1c52425c7cd8c3ca12f425c653905102423ca46409095219a3e74289850f1c2a33f45b980c9212e01740aa8ca7024243448288c811f3a144c19a807300ba0554653812120a232041a180c91a222dcc24390f71d7232a4556826b1c7204d463f8c7d080a100c1df8e12954f07d45e08df1154e35545e251738cc62dcc615805d02aa195c8b98edf187945ce65390510242320463e91729857196c7cd8c3c97872f2c6104e2980ba0554331834716e63a742128e29178630ac8288bc1007230fa6aac0b71aa9398e7318efe9c27384c7374c3d96e6195c61e8e9b1b4935de5b482771aed3a6e331807301ba3a6c603819f1841301e33190cf00e22d026d2c663187a196c6d28b73060a301c1d680dd0cae37946e88e2e9b4b232441e8bad187a195c4438da52276419c60b865b084a335c44e8b730cc60c1460389cf05f200c48b5834301ba397452e89ad0f9a01cc5d0889121763dac748865b084a0fac249906e9d233a448b08e8912ce19844cd90df218e3594618904d136a3bfc6ce895d22ba371c4d08f5313622dbc7dd865b084a2dcc330865701ba40c460b89cf036a42a480889c31e8a380c6e28f8c9c07196c2128a0f1b0e287c1f58e029f77254c7dd8f3d1cee2adc8158c271b6e3d147228da91a822f047f9814b20aa36ec7898fe7214d35065b983050cc60d0c7dd80dd05f23a243308d411d22301c0189037139e297484a8335056e415484c8dbb020e42447898eab00a62b4a79ecb73060a198c1a18fbb05f245840398c1701ba00c481b8293141e3c1c6d48f3d1782359c7f980b3062a2b740a58da1222a06dc0d7823716b53cf65078e89133619845b980dd0cc6) (q (ReplayFast.packedGroup 6 0x19846508c4d18d22cd486a8cc2a1eb330c87a8b3498d3198c2198c68998731346508cc31b993ce60f58f389b9b37346a78b350cc22c9417a8073189a35cc32d8425194214747f08ecf18fa2ef45b08ab920623e0c0d4807119be306c05983231c1d37366268d730b32338a6b9cd4f164a198c6b982f500e6373455cc66106722ae45808fbf177d373663e8d4f0cc62cd46b98e310cc2328432d8b6106722d5c6e6903100e2078c60dc661009a0bd406e803b1716306c0b48ad1048e091488080b321323ddc13c81591e1940c606e903105ea44a48534d738cb6313478b8d72960319840b78b00966b32842ba8b350a3a447259acc4d1942131c2ba8661166a42e489783eb1cf231f47e450b98cc63c5c6508c4d217245c46a782f501ba131c2ba85f109ea19848ac8ca1189a196c3218d43217215d426385f1164e1984705910918f237347928b9aa2b3197c8ac826315622bfa792cb5707623c9259acc4d1942131c2ba85f109ea39f46a78b2500ee2cd48b885f11e62131c2ba84f507e22e647928c41200a3bbc2ab8c511b5e2cf45964b359b9e2b3459a8cef167a2ccc2678d2f191a3e4a626cc4d1e2e379a626cc4d1c2209fc7064c4d989a328403b8c7d171131366a78c4d194201dc3318c670cc231341848cb90cc5319e04e810500760c24330833918ce078c5558c7d19be2d5c0b48dcd1a4e34a410d80fd16f932e665c83431f6e09cc0c2911b00a6317a626cf17189a198c6508575217244246e68c7d0aa5442665090b922e215d457f91090cb60ecc8534aff964a198485c82f51c860ce46508aff189e3cdc28d8b8b00e631f45cc81691f92124c87b4c4d989a44fc3304c4d964a19843318c4d00ee273c4ce8d4f107a2eb43e68ba11eb2397486f904f19922ed446490671b1a36a46188a3b0cc62c9460b8a1f0cc2283c65090bb19ae3cdc88390bd1aca418c131895112b641c2831cca100ee45c45928661133a353c464883d21be39743e68ba1209e2eb47ac8cc920ce2ed46c68da91862283c50f8c171476273c85d8cd70a362e6479b857520c617e485484ff0a6e13d2831c6630cc22c946f1833900e632748318169196d313632f817105f631346a78b250cc2390c5e3817104c60ce465081e3192e3a1469180350436086463e8d2901322e0c8c14cd78aea447285dc65b113a42ec66b8ec91aca41c683889a12259353e78b8d4ea32345c47ca8b669a9f353c219848718fa33c268fc4bf2285452e72e914a980741cc60850638cc2198c19c910720c62e2a73cc4031cf13a1e2ba8dcf1e7132de1408c5f17d632dc6288e869a9f198433181e30cc2353c88384871ebd353e243865b084a353a58bc9b1162e40225bbce5d16ed42ce60b8f069d7b284c75e4da992ce365486b8ec2985f270c6174f079e0e36a275ecf07144d2c564db89c89b3b26d46ce4d8b936a27225dacbb51b152e565ca8d8a96bb296c5ae4ce194b633826e9ca5d1ba52b4e52e8b5ca0e729746704b318a9e2cc42a84cab9956198a762cec50cbd392e72590729e1f3c3c5694dc39b8619727c3cf870cc141a6834865c96232c4458a4b61869e2d826f3cde70cb9318e631865a9dbf3b7c32e4fdd97663f72751cea31ac92ece5d58bb298f7077463d4b0196023af2831c1691be12dde5bb9062979b30c46cd510981ba05548844b2580ee2c945e685d907d645025e6cb251efe32845e683ad21f6146c28f8f1721652f365e6807318063c5c68f8c7d214d300e6018155179a00ec06483051942198c21986210a3a46445b2805104e63c32601c3eb18060ebc1d8865b092610945928ac71942176480d8c651ea23c947c78e050ba210042fb8c2915c22f247204c039e2e429c32d4bcd99422c945e683b1075e300c8064bcd994215d48b88b891806198c5e68293060a3c5c5f48fc9030e100c20284ec979b2c946508b890cc615d42a791711806196c5e684250926360c1ae90191cf238cc5ee4bc98aba155a592cb2522cd347e01d865b02aa347c32d80c91791347e68f865b1bc203241a2830901b2047c6964de19bc23e2c5a04b2599422c940398c45060a0a4c06e8afb0076349432f8afb194a0d740cc80dd05f200c4212849307d6386c67e4d258cb603241a281551a4a3e2c6f88d2c95f7311432f829300e60c14650857522e22bec73b8ca122e215d484682e90b8e2e641f783f12222146c8908e2095f7196c5f480c9068a061c57d8c0321ee2d3c55791310cc239e481c83ff085e3eaa87bc65b02aa0d1406480dd060a43dc6f8805100ae34b46b68ef49c433afc7104c039c320fe41fd8c02a11b109473b835d0cbe037417c803105d2386c2498cfc9c3732842ba8e1b0cc2142c88e4e77988a32841498575060a39dc8468ca1084a01d48b8910b1819423632d8be9030e39e2606c57520363b8c6068e78988b197c62281991942037401882f9211a196c7a78f4b1c363e643304f4b99423114846865b1e962d2c32f80310332098c6494b4b969619827a5d08d0cb6109403a849319f9386e2438f670cbe098c82c804d1c352d2e5a58f4aa11b3114650908d0cc644cc1aa834f1a1a198460e8e0716463282686c1550076197c039803103320c1c1318eed1a1a415c898816503a2073c061918121f23ddc02682471aa544ce650908d0cc6197c622807122653116650908d0cc6) (ReplayFast.packedGroup 6 0x459c6f39141141e1f3462887bd1cfe2e947628beb1d8e45ec4e78bf71566419c6c29045179939567d886630cbe19848838d45023e2f2c6ed4dfd8cba0fac1a284871bfa164c2c88af721de3f245848cad1ca93ec603a865d00ee3ec403a865d18d2213c03b87bd0cc22e4478f805d0692197c1318e5f186a23248a58bb1110e393c8338d85182e05c44e78a1f12ce26744a982f31a9626b48878d611d9641147328d651ca23d4c5b78f2b00ea197463480770f7a2ec4427914b0cbe221c72788c91b0a198461a899d1722352c4d68d6120ce3c7c1318e5f00ba0d248878ecb208a359472889cf1ea62dbc13f8e7f0f9a287c4b38953181637d441e8ddb1aea0b947699125208e3f4c83d8fa91b553cae5078d191fb640545cf904720123cac7e94fb19c1a168c2d291431f992e4603a865d08662e447d84d4b84fe197c179857500ea19747ca866102e210cc131917116ce352c69f8b8b0096321c5f58ac918f62f2c6098b4d1a3d321e03a865d08660d246fa8c869a33198432f82f31a32098c1a28ef31a8a3e1c6eb8e711de137d6330865f05e634647798d451bae37c40cf8dda9ec3197c7b080750cba10cc77980711bea06945e58df1195a346a6fac65f1ec2385c5b0829305f200c41318df506020bfc57580750cba3e447b3814919fa42c45c3849904d63ee43368b5f1c552bae0788aeb197e013457e4d1b98fa3f2263dc65f005a31ec68d512585ba4492644d047173d3a2e57b853d16d12cfe0cc82f302e22cfc89c8e8b04fe0c0c32d834b085632248938c5f17fa300455a8ae316892c6658b8b191b15376629989ac9e47373c5914d339b3a36d46994ef186723bc47918dd89807300c670509fa0122c7484f4ba3939e36547518ba298072c646014ba3986238fc5d14ce1941e305c4d6899b139e3a8c7328c311b162e8e6b78ba29b1726b44cd86611c7e362c6708b54a1ff2be487f4d03833e340a601c99b1a3a2c5c6188c02962f266c68e8e651336198471f8d8b162e315a77fc84f20163bfc66a89b1162a3d4c83b8f471886396c8078c911b6d338e6718f3316ae0fac56684d722e233948424c4d9762213c7638c4c97af213c5eb8fdca0870ebc1d88b669d1f1f345d2884f1e3e31366268e8f20853a2e13f8273030a0c0c7458ca31f892f5e73f900aa08f26b461a9046a24740248918cd49e873d0c5eb512784c6198c0268231224e3ecc67c4fa592ce3e947328e629eb341cc7ac8b8ca18b3af48624cc992ce431c6644c919d963242724ce49191640448244e639da6402455d8b1d1cc53f5e8338fd6a13f3b4c804909f1dfd2eee4cd8ed313622eea5aec88716ba1962665c57b16d13f2e7e58cca9faf35947eb8b7a96bb3d1c5ae9112a10342045ca514ba29642028b2d165210141167ff90449777266c5dd4cc992ce33246cc90d71cc93ade7838ebd1d6d2e8e6d38f531fb63ade6e98c991a6741cc60850c59b7a305c80a4f85941e30d44d68b931f09335664d90029b37366c66a8ffca197259c4cd8661219643144de8e5b1a6636da7accc171461444e4d68f47188626f44df900f1b6e151c8898cca9f0b26c47a390769637266c76989b11b163d4c83b8bbb97762c6c7c250779d7a42cc6e9907718213b4e4b38ed296ef323c2054bbb933619847a38bbb1f0b259c7c25077a0e6305c64c5001a00241dc815512395762c748914d819b022ddc7ac8eb7113e2e8c6268bb9199e438a5e6cb7f1cca45f68be9009179a3e8460150a1986a366a6daca3117192f3661a8bcc980735bc7a98fdb1e0e367464c8c029a0707d4610514b9b02452c5d85165974a45946814ad3946a2b4a5c6ca35171936765198ad2993328cc64c4dbd942636f2586c95d1619374e51d8dd2a1b7436c6ce4ffd9ffa3672618cc311b39366686d8d9899933ff46cc4d9b9ffa366a5d9cbb31991332e6658db497e32fc48504eb19d6234c25f8cb7717e136a66c68da89b0b419c6c28da8a003259c84d90011b6934c66988d3496ef2ddc5d84e6b9cd6426a83bcee920ed3f5e7eb8fce9947014c6514fa9a0563ea2728c9ad186a38fa7d4c9ad1f5143b68768e511afd423e3e68bf7211d3cfe85a8d1d15762c745a98f3e975736045d58f59176633248338d1d216a39ac77c4c4d9766229a7eeceff199e426a850d0a119d2333c41e8fdc972726b461a8b929f4330d47d05187871a13c2670c9b115664022662c499091e33125aece5b16b9427e55d909e9cd72aec58e8b5296f7259c8338b7f16f642d47e78eb519153b4e76989a096bb403c765508fa11e35d26d5ca151b55405651990149b57287c6d58a21146a2d746088e6b19c1302e2fc858f0bb6302a6dac9671b6a32427c2cf471886396c7c28db6976336045d84d5f8cc614846af4ca1a1023ada7f6cb411f8e3fb280acf0720292cfe0e98b3e9cc7444c7314fdd9fba3f3a64cca3b19312cbe63c8b2e98d331a4650850b0aea4472814d029230d31a6634827f189a31a47088ce298d331346508c6919862cd465090f51e2e38c487d851f0a36386465e4cc3998632846268c69164a198487a83ad0af22cd48c58f39067237246f186610672097c5c581691c4d37261188dc8964b2c946a7866119423134634833921ea0eb42bc8f391602435487d851f0a362e645668c5116da43d406d8de696db2db48948de6a1ab)))) (q (q (ReplayFast.packedGroup 6 0x3c046b189cf068e01744d685f307d63a7408f81211f222f2c28786f50a2631f46658fc916d22c248448af30ae23c6c2448c3f043a3d241c6818709e2453c7838a0f183a42745a1514f937e453c66285470a963c9c7124bcb8cbe047c0908bcb00620bcc63e902702ce337a7a0c89f200242ca7afcd19184201d432e8c69068e01742f983eb090e2f8c7af8f410a1e2dc457b838b202e33cc1fb8b769e8333e41a38d19184201d432e8de700ee3c047af8fd505d23e6c243805d07d631f45b48cf31e823cd42a882771b6640cc5678ae7158a372a7afc0750cba121c7af4f01868e01d432e8de700ba17cc1f584330a2216648bb8f0118fa3e44845854f185a12246128fc904ee2cdc5c1821d2066061c8c34f079336254c03a865d0cbe45ac4648c691bce1f345d2884f214e32848338ec31ac235bc41e90b712ce2dfc79f8e3f1ea63c1c44f8e7f217a221c3de900117ae36dc5dd8dbb1d7a36f46995035890e2f8c81a50b393623d1c75e90b31b6e36ec6de8ad31eb2304267ccd190a1615d488e5035961240d46f84f0380ea1974249827300ba01d432e8b831a263b948758acf15ce3c0a591d0b717e2399455d4c21984234645918fc299ef01d432e84330c46142c67b85a317ce33e403b8e8aa32346447064dd380ea1974634884f1e3e39fc3e688c9110e2fc2610cd631a3201d432e8c69109e23246108de70f9a2e948b28dd31a32142c2ba911c9ba745ec44390671b0a369e03a865d18d2213c50f8de70f9a0fac89e8c171f9a259c4a98b7f1cfe283c4cd88c90f7a3c7c5f88e651aca2c646cd8da31b4e374c608907319323f6c7a98077139d30864b3895300ea232432e8c69109e379c3e69165174a30848bd906716fe221c6c28c170cbe2c7403b89cf135a39fc50f8d6313361ef478f8bf11cca359458c8ffd1ea62dbc6d38ce9107a36743de8ce91842198c32f8d03179e401c17590cf19bd401e32f82f90062198c1a2829319ea401c5838e23066a0adc8ab8e171df60c045814d9d941e3f6c6ce8c1120e636d45cf8bbb211e3ba46ba508f92a6259c73287cd1336197c5dd8d75211e3922674ca1f182e2c744d6896712a601d4464865d18d2213c6f387cd22ca2e94610917b20ce2dfc4438d851ac6266c73f8f1f17e235947328ffd1632198c32f8077139e3d4c5b78da71a0617e468c8ce91f363ffc44f8fa5201626c4657807500e237f2657ca0f1fb6367460890731b6a2e7c5dd8caf1e8d2c7668c850b0aea44725e7c6630526067c0d282e9179d2aee804912315762c72800c96712a6197c03a865d18d2213c4648bd720012c7658e90789f4b227c4438fa49843346432f80750cba10cc31185110062308467b8f5b1cf6067c1f58be705da168c57b90a51fde337a73dcd191ac639ec6108f5b107a188c03a865d0866144467c8cf7182e283c32f82f9006231a442787bd2296259c50f899b22d6254c46483eb1bce2f9c2d18f910f9a2bdc73f8bb3181e441c85390a51f92419c244889f197e12647618b7f21da2fb45d588871cca3ac48058bd71b36376459d9123204626c48158b15219636dc6d18fdb202a2e7c6218c15139d2c6673289ad16312c8e03b8c7d16453d6e31180750cba1444219904319ed308613f8ef31842197c17c82ed05ca433c0388f5a984301d432e865f07d601746108c7d1f92360c5c18c63193939ee68c80750cba144473d8c60a20f158c13085509cf7197c03a865d08660d241f58e7b033e06946f8910718fa327a73dc0750cba10cc1f58f910b1e17e42e88d190a22188c73d865f1ac601dc84585d31a0e0be40188ea91aee3d9c03a865d093211dc3378fa71676450a6bbcc7d193d3aa603a8c7d181d450e65f8bed1d61441e03a865d195a337a6b1c65f1a32358c6ed910700ea197470685a30b4a01dc8a18fcca20f198c883811f1d5231f464e8b231aed358e6b18663052634640388bd106b63bb474e8d5103fe31f459190c916d13bb668c86630526197c03a8eed033e06946f88d51040e416463e8cf09ddb198c68c83450cbe3bb40b2820318d6047c66f4bd18cc60a4c32f8cf517a2080c5e58eec9ac731f403a8c0f1a32144432f9059040a08047768d6322ea01746ae50438cba410c7684d199a32462c3304d1980ea19746348d1907d63ec44b3865f0cc2098c4ce916b12a6213c4649103220a459c8a08de71b9e38443318a0f18a21f3485381710672348c7c38aed174a459444f888719ea32cc5648fd31c9e341463d82571b2a419c7eb8e3b139e2dfc72889ad21b6368c6588f85203a402424391849a33197c3308d190cc635147ec811f1796365a68cc0750cba31a442787bd22962ec42198fb112ce197c3308263133a254c4648d1900ea197463484331f6217ec3308ee10692017455f9177090e12241f58f60957f188432e8c1d0b0e10cc2fd8abf1fe2357c5ec86370b66148c5fa8ed51c320e2c7cf8f71181e3e442058571167212246554d19941e09fc68c88871c9e36148338b7f1722197c33081711af92e464e78b910f9a3c7c73f8e55107a37045d58bf11cca42846b78cff1ca2397c1a48f531fa63a048048ecb208e35d47d490c499ff33fc8b88f429cab01d463e8ed09f6301d432e8c69109e197c4438b790cc23ec488382630cc63e1c1408339182e05c472a83eb143e259c4ce89531192) (ReplayFast.packedGroup 6 0x3dce7668d191ee6346403a865d1d9a3fec82182931b8201cc5b0807103c62e0c03a865d092601746318293068a3fb475c8b41045e08ac10b8be104ea37b488f802b1e120bb48578b869ee719842888f7300e63ae2821c5df20863db275ccb8300ea1974249805d18c601c475c4fb7868a01d432e8497170634647db827300ba01cc87581851b7e2f0401b8e5722361984285862f1fd53b361a280750cba124c5c18d1900ba318c03b8ecd0cc2316474e9171186e0ba47b18cdea2e345c424c848f0dc614745fd8f9516ce15942ae8f8f1809346603a865d1a3231848a98b9d00ea19748a98cf70cb60fac6c18dcf00ea19741f5865f19ee196c7cd8425092633f47b38d1900e607dc0fa8bc11c2e3fca5cec663173a43a48c5866099ef01d432e915307d633dc62e8cf700ea1974634884f1a3238340f98de703c61ef478f87cd174a017473f89cf13361af40fa81f7135a197c01891530be631841f5916b12a623245c1849300e643ac44f8ca11d2e2d041c680371d1e419c7728c8f15be102c83a8ec31a3a2b6c05c8c31202238fc7a98b6f1982283c17d901f19ee01d432e915307d6373a80fd01f107a3fbc0798f67110e10748bb907d1dfd31766e78fc8998301d432e91530be60fac8304cf780ea19741f58cf700ea197468c8e0d03e6379c32f8c61033200c466081f503ee385c0398c5d22023a5c695805d04e6078c33085150d7a2e0c68990eb006e31f42a88b451b962b640e4915499ef31f47e44e0d9c1a462c6304e0d9c1a19828a9d15319ee01d432e911d0cc610cc630865f22722cfc32d86611dc62c4c585515399ee44747e6866299ef44743318c61231633dc330511da23a196c03a865d07d6124c2129152a23b01d432e8c6107d6447478c8caca23b346479b85752239318603b80750cba318433190cf23223f32630d0cf00ea19741f58c611762313432d5123913e259c68290751cca448a5d8cc61219e01d432e83eb189a01d432e8c690f7a2ec46308e7f219e17e44b383eb1a32197c8b58953109e232444f8ca120ce3b0c74381f31a313a1e4e78e871e6e379c6e785c922ce450488289ad0f9a3a3c78f8fc90aa22cc42cd8a0f03c641d42478499167a3d24877899b1cca347458c883d18623d4c6d190091d6e2c6c4d8909b1e8e31bc89b4c4d9b9e360a630c0750cba31a44278de71a321ef478f87cd22ca433c8b38e7f12ce45ac4a988c918c219846268d191e6e15d488e4c4d83e63f346268edf107a2ecc8338ec3110e369a626c9cf135a305c5d28a0f143e213c44f8ca1189a419c83a8ec3180531860f18d18a19f01d432e90cf0cb60fac63e8d82a19f346432f80750cba433c3318433173a31846ed90e921ce198471681e503c2098c6734ddb80ea19748678d190cc62e746ed866117ce3d5c2d18af71bb6266c4a980750cba45ac464909f107a39fc867866318d234645ce86611eae1ef4427914b07d62f9c2d18f790f9a2ecc8338ec312ce2dfc5d88bab207226b46188d7918c2305c50f8a0f214e227c74790751cca2c648048da3136201dc4e78f531fb640545ae8b9ea07301d432e90cf0cc634645ce8ddb0cc23d5c5f385a300ee40e26edc0750cba433c68c8663173a3184219909f0cbe00c41f582631bb637bc57a82ed03ca3f1c6738b4d176e3fbc6ff91691e41433e68c865f219e2bd40d282ed1be22edc5e050cf80ea197468c90cf0cc2145432f82f900620fac63e902715e232b61a28cdf023e01d432e8c7d19be32b47e450cf83c6346284fd09f0cc2433c7ad8662a19f34640fa81f71c2e433c66f509f9a32197c03a82631e6e19740f181e103ca198c6308ce70866410c6ff5123a246427c667904ca013402473590029a33346403a865b18fa429a5d5c8c90f7a2eaa68ccd1900ea197461090a300ea197467c8de707d630845b4805d068e09cc57c8e0d1a312be657c8f0300ea19741f58dce9e073f240398e971e05407e32e83eb1f922e0c2f98487203e40d42188c8f0b9a451c20583f517013836285857522392da603a865d19f2379c61083eb1a32373c7e48b8316d201d4464865d18d2308467c83eb0be6379c6e791411c1a166c877896712a61f345d2884f214e32848338b7f1ac6266c41e90b71e7e197c8b58ec31f922e0c44f913d141e441473f8d19217a221c73287bd157640046cd8bd71b722c546d18e7d135a2c6c03b89ce96d301741a38ee51cfa01dc5b48277058e087273ece7d1e460e3455450ef9f922e0c32e848721de2c241c5901707ea01741a38b7699f3308468c80750cba428c32f82f319f201d432e8de707d60d1c7808199196a01cc74b8f0318fa3f22780ccf900ea19746f3865f00ee273c1a382f3135a0fac6108d631a3200c478088871ebe20f45e58fd518d60ba41758acb0dea36cc28780750cba31a44278de70f9a42dc4b38953119245945d28e4f20ce2dfc6c28e7f0be60fac4cd865f07623ccc77b854d15ee3ef43de8a0f079e31e45888bf116462eac71a8b17223230c462b8f531b462cac7a04db3a14e3f245b48af317063b946d99033159e2b945a28ac105662b0a565ccf9068e346461080750cba197c03b8f0117963f5417582e918d63d7c01882f307d631f48538fc916d2409c2a88b831dca09dc6d982b31b962b3c565909897973d7c03a865d18d233e468c8c2100ee)) (q (ReplayFast.packedGroup 5 0x379c76e8281141e30d44d6899d109e1f345d2908122ca232450f8c1700ee3f34658917b217a419c6c68ba29ebb01d432e8b831a323d7467180750cba31a44278d191706379c3e691911eba1ef48348d95139e459473f88c9143e305c6368a0f203a20f45d98dd320ce3dac63e90a716ae3bcc586899d0cc2331c60c917d09b2254464d501da32201d432e82810cc20fac2438c7d203a32c2636c0750cba34645c1828107d631b48308c530b2617fc57b8fb71f91365603a865d18d234645c18de71eba1ef483489cf23222674330884f0f9a459473f88c912ce331c5f98edd183217e46718d95107a283c50f8e431766305c6e99067218e45f4732904b15d238f44438b531ae93d7612d8d4ca32301d432e8b832322096c6a6c66117060ce41408d4d0502198419c8f5d03c633d26a6c34703c63f346a64f5d80ea19745c1807723213bce44f8e7f00ea197463488c9110e2f5a5c1c0750cba0fac5c14dc3974a370c3e64b83970601d463e8fc89707346403a865d1706125c7798f5d0cc23c6468c8f5d0cc201dc7f28c3a9e333c641a3805d04e601cc8758df1006e3b946898ae721fe3cdc0f98c7d20d530ee03b8ef300e63d74330850b1a3201d432e8c3b1d7e129c8618b4d15ee3a92861c07121853f96285855f0a62155a751cea31fca42d27aecef300e63d747574d598aba356275ac5fb1a3222cc45a8eb508ea31d45ea8e4b071a30fa779c0731de63dcc6099177183a283c68c866113362e0c03a865d18d2124c02e8c63135a17ec663884f16c6232424b87cd174a32848338da912ce227c3718e7f1d7209dc13788872292273c68283cf0f7a3c7c83a90c71aca436c6b78b411a06254458c912317c631e471a8f53107a315c8598bd721a52d060388b409de73dcc609917705ea3464330855f052601741a38b831de631f45d38f1d15e630fc12c8f891d722af416282ee983b3464330855f170601d432e849300ba318c1a385fb0dc630742c38dc51dee12c43178dfb16862d246198ce507162f0475c8f0f04ee31dc5ed8bd51c02134c816517780ea197437181e3068e45dc61182e91ec632b28bbcc130526346403a8c7d22ee01dc78e8dc100ea197468c8f7f1ee537066e0807305ea0ce45b081e300e22e0c03a865d0926017463183471d722d047f6827504d63d8c0b4822f17c20bb47848b211db5304e68c80750cba15d47b984c7182613ec27c8c39070e126424786e3068a40a47668c3705d23d8c65650298cc2157c285902919b22cba5d3cc7d174d3b3663e807717113dce0398d191ee619842af8ecd1d7231f45794f739ee601d432e83450dc630dc1748f631959) (q (ReplayFast.packedGroup 4 0x3d7432e8c7d1712346432c4b899712195c4d69025107a2eb473f8ffb141e360c32d889f1e3a19844ce8c351bee19644438b791eba370c6b48e4f1a0a23248af8cf10f7a437c3e6907507d6419c5fc8c69093212247b58b0d1ac23a8c7288da3182e3e447a64c17943e305c7e88ed317253d367a69151214e35646554f1d8cae01dc78e4d8387d6360c32c4b9397263f6c8539015139e3222812d0250cb12e268538b8898d331a45eb86569b873d746348dc29f233d747c84d839eba360a6b4cd690cad40967ae90250cc53d7603a865696f3221c32c8c69109e2de268ccd190cad37de6fb86629ff73fec3314f1d9e3a198a5c4cb890cc53a9e7538656a14f01dc32b4c6998d2195a6b4c0751ad1457e8af865c98d301d4634865c9d4f01d4753865b18fa429a753cd1900ea19747538f5d0abe0fac63e8fc915e601cc75c4ea79a323d7463e8ea69ebb19847ae81e31f8619847ae81e300ea19746348d191706379c76e83391a160a045078c3500ba0d1c4d68d4d133a213c3e69165174a39fc1f588c912ce2fcc60c883d0bba331c8a28dcf1962429c7e49089110e1ef485e889f1942360424c8ef31b0a35946648eb51da639445c989b11b4641dc7c28c2f139e36dc775835706a23f2a663cb8300ea19746348d1917e6331c4b386611eba) (ReplayFast.packedGroup 0 0x6591d4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080084000000800010000000000000a0008000000010200088000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080084000000800010000000000000a0008000000010200088000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000000800010000000000000a0008000000010200088000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 31, 45, 52, 87, 101, 103, 156, 175, 202, 207, 219, 235, 250] 0x4000800080084000000800010000000000000a0008000000010200088000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)

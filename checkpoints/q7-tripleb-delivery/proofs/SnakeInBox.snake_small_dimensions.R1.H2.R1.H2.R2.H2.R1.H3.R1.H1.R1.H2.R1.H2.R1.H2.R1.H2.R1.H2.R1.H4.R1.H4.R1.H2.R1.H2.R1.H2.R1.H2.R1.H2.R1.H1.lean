import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c619c32863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x134838)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x20238460881)) (.fork (leaf 0x1d61b43584b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf7de825a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbfd782ee)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129e4c276)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xde19c31847) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac728e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x1de1bc2782f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xea1a432825) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x11e23445883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11462126a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1b43284d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf625e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc758723e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x132e5e27c)) (leaf 0x1e639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xd219c32849) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb6d66234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12263d272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xde19c17827)) (.fork (leaf 0xfe1dc33857) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x109e0c416)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd65a5348)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1418d2)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xd219431825) (leaf 0x145e84506))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b924c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f44087d)) (.fork (leaf 0x14624c41803) (leaf 0x15687c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5d03a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x14b866))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf025c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc357f2fc)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12de54278)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12a8a4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e635270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xba16c0e81b)) (.fork (leaf 0xfa1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e06262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a66d4d8)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe65c5250)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x63e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0xde1ac3382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1308b0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xcad8e240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134e624c2)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d21e434865) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf3de0258)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x125e44274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xda19426845)) (.fork (leaf 0x1021e434859) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da394668ad)) (.fork (leaf 0xd619c31823) (leaf 0x144e82502))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x20238440861)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110619430)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x87)) (.fork (leaf 0x1d61ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12e8ac)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x11e80c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12be50278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb0d5a2b2)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11c63126e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1021c437831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd0d9a244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x140850)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x19a2744688b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11562326a)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14620c11803)) (.fork (leaf 0xe21bc3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x120810)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x133e604be)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d21a433829) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a8c4)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee1dc33857) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e675282)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea19431825) (leaf 0x1448d8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12789e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3345688d)) (.fork (leaf 0x19224444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1358ba)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2102202402803004)) (.fork (leaf 0xda1ac3282d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11f80e)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13065927a)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb4d62234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x139842)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xda19416825)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x108e0a264)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd4da2246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13b66f4dc)) (leaf 0x1de3b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xde1a433827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe75c7250)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3cc6a8d3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11862926c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xda1341680d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x121892)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023fc70881)) (.fork (leaf 0x104169) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbdd742e6)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13b8c6)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0xee19c2b847)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10de14266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdc5b124a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4668ad)) (.fork (leaf 0xd619431823) (leaf 0x144681286))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x12689c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb215c2a853)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x85)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf8dea25a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13c848)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe95cb252)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac738e3)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11b62f26e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1021c43786d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x114e2226a)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x11620c05803)) (.fork (leaf 0xda1942682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f725e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc7d8830e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d21a433865) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb7d68236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xde1ac1782b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x151872))) (.fork (.fork (leaf 0x10614b) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x124898)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13de74282)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac7386f)) (.fork (leaf 0xda19431845) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13224444809) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x73066)) (.fork (leaf 0xfa1b435865) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfc5f13e0)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc4581300)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f65727a)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x14227c1081f)) (.fork (leaf 0xfa1d42a835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10760740c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123896)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ae6e4da)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1bc34867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de39c678c7)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11762744c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xcbd9031e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13f8ce)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc778df)) (.fork (leaf 0x1d21a432829) (leaf 0x159eac556))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf4de2258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbcd722e2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xbe15c27847)) (.fork (leaf 0xfa1ec3585b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14167b4f4)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x103163) (leaf 0x145683504))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb824c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023c440871)) (.fork (leaf 0x14622c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x110e1a432)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5702e)) (.fork (leaf 0x1d61ec3584b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc2d7e23c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10f1f5)) (.fork (leaf 0x1ce19c23827) (leaf 0x15069928c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb1d5c2b6)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xee15c1b817)) (.fork (leaf 0xf21d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04406)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c244)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139e6c280)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14585a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1288a0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x19a2344580d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13683c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc35867) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x105147) (leaf 0x1005f93f0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc9d8c240)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1346614c0)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10ea1b)) (.fork (leaf 0xe21a432829) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12c828)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb9d6c236)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125643274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20230440841)) (.fork (leaf 0x106a0b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1338b6)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd95ab248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1b434865) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3544e895)) (.fork (leaf 0x19226444809) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x113e2026a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2402803004003004)) (.fork (leaf 0xda1ac2682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f8ae)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc658523e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13165b27a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb5d64234)) (leaf 0x115195)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12163b272)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xea1941a825)) (.fork (leaf 0xf21dc33857) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13be704de)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc6b8d3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde13c1780f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e470881)) (.fork (leaf 0x1d61b435863) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12d8aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x128e4a276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbe16c2784b)) (.fork (leaf 0x104a07) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10e615266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdcdb224a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6686d)) (.fork (leaf 0xd619431843) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1021f42e83d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1348b8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5)) (.fork (leaf 0x1d61b43582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf85e925a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c31827) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1298a2)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc728e3)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13a2540e815)) (.fork (leaf 0x108a0f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x103e003fe)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xd219422825) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15623c45883) (leaf 0x2b3))) (.fork (.fork (leaf 0xe214427849) (leaf 0x114621440)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758730c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xd219c32829) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf05d9256)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11b806)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122e3e272)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124818)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13d673282)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0xea1b432863) (leaf 0x146685286))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe05b9370)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x18624c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x6704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc3d802fe)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1478de))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xecdd2254)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb355f2bc)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1422741081d)) (.fork (leaf 0xfa1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x123816)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ae6e280)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xde1a433863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe65c5388)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c678c7)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762726c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb212423809) (leaf 0x101dfc260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13f84e)) (leaf 0x1ee3bc738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d21a432849) (leaf 0x159eac292))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x126645274)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xea1942a845)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x10ce12422)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14167b284)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xdf5b736c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd219c32863)) (.fork (leaf 0x12622c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4e01c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfadee25c)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11e88c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12c651278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ce1dc33827) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb155b2b4)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xba15422815) (leaf 0x138840)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1021c428831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd159b244)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1408d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x390360680ca18822024) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe214427811) (leaf 0x115623444)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18620c21803)) (.fork (leaf 0xe21bc2782f) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120890)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13466127c)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47a8e9)) (.fork (leaf 0xe21a432849) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb956b236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124e42274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x133836)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4778ed)) (.fork (leaf 0xca18c22825) (leaf 0x147e88288))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe25bd24e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15226444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11361f26a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1b43582d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f82e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f88e)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x130e5a27a)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb5563234)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1398c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x15a29416825)) (.fork (leaf 0x1ea1d432835) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13be70280)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xd219c23827) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8d3)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xde19c2782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcd593242)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023fc60881)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d82a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128649276)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xa213c2684b)) (.fork (leaf 0x102a03) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10de14426)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdc5b1360)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14267d284)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xd619c31843) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x110619268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x1d61ec35863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf95eb25a)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xc157b2f4)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13c8c8)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xce18c23827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe9dcc252)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc738e3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11be3026e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c437869) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1318b2)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122894)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15a2744688b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x114e22442)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12620c09803)) (.fork (leaf 0xe21bc3582f) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc8589310)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x133e6027c)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d21a433849) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf15db256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8569236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a844)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1622b41882d)) (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd7da8248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13de744e6)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xea19431845) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe0dba372)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15224444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13583a)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x79072)) (.fork (leaf 0xda1ac3284d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc4d82302)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12fe5827a)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb4561234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x7a0d416825)) (.fork (leaf 0xea1942a835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1328b4)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd45a1246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13b66f280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23d4798d5)) (.fork (leaf 0xde1a433847) (leaf 0x14c691520))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe6dc638a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba36c6a8d3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x117e2826c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13a2340e80d)) (.fork (leaf 0xde1ac2782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121812)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf55e3258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b846)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xde19c27847)) (.fork (leaf 0xfe1ec3585b) (leaf 0x153876))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d613424)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x10218428821) (leaf 0x141e7c284)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x107163) (leaf 0x145e84286))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdfdb836e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023e440879)) (.fork (leaf 0x18622c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11161b268)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5b036)) (.fork (leaf 0x1d61ec3582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc357f23c)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d653278)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1161f5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb255d2b8)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11de34270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106605262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd259d338)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a66d280)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba354668c5)) (.fork (leaf 0x19a2744888d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0xde1ac3384f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x130830)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xca58d240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x134e6227c)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x110a1f)) (.fork (leaf 0xf21a432829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x125643484)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1021e43a859) (leaf 0x152874))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10c611266)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd9dac248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xda1a432845) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1922a444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x113e2043e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x640a813024043084)) (.fork (leaf 0xe21b43282d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfe5f525e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc6d8623e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13e84c)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21a433865) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb6565234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x121e3c272)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x7e0dc17827)) (.fork (leaf 0xf21dc2b837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd5da4346)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x141852)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1bc33863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c728e3)) (leaf 0x11018f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0d40e815)) (.fork (leaf 0xfe1bc2782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c470881)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf75e725a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbf57723a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12964b276)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xde1ac2784b)) (.fork (leaf 0x10817b) (leaf 0x154878))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x10e615428)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x142e7e284)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x225a77cc79d0f3e392277bc6ed0dce3932711ce231c921e7c44b4ef58a621bb435d4ef38afe222a778c74b0e86228a777c58311153bb608781111c953bae36f88929dd3223c051821d09ce13ac44a87a110513b9e19d83391c8d3b9644583d11dc7021c0724ee1862e0c747254edf9a4234c2749ce9316c93b767498b629db73a4c5b04ed99d262d7a76bce9316b93a267448a789dab3a2453b4ed39d1229d2768ce8914e53b3e7448a709cdf39bc5354ecd9cde29a2765ce6f14cd3b267378a649d8f39bc5314e739ce62932762ce7314953b0e7398a489d8339cc5234ebf9ce6291275ece8b147939e673c89ec9d7739e44f54eb99cf227a275bce7913cd3a1674289cc9cff39fc4de4eb59cfe26ea740ce81135d39d674089ac9ce3267c7388e7513213ace738898c9d6322143434eaf9112172a756c8850ab53aae444853c9d53221c1554ea78d321eda752c0a31d470fac0804ea18e2a1da439b4e9f867e391a74ec893095e3a6e15283089b2b36547234e999ca2154c38685469d2f2ddc5bc8e958d360a9c4494e9396b239545ad4e91836e2232747c1011ab6041a735c813111a39b602e88929cf71e8c3d28e489cef271404989c69ce729047298a429cdf297c5308e7d911a05740af888f0b922252741ca4f11b62942744ca6d1cb629ba746ca2d1456280c4698a049d1727c47458e871cf2289c74689dd13da27f47458e791d0a289c7468a291422284c5018a0513f227ac74489da9d1b28644e988cb13a93a2e7458e8d1cf227bc74389e11d06274473f89c31cfa39bc7398e771cf639b47358d2f1a5a254a735ce6b12c139b6736896e9cf739ec4bc4e779cee261a739ce73132d39be73789a69cfb39f44da4e8d93e22802745ce791d0e3a1450a8a17140628144f889fd13da277c744c9cd138a230c4e34e719ce225ec727897c9ce339c44bf4e7993c639644f24e879d0a3a0c4e74e859d0a3a1c73c8e751ce226844d1899b131e26444c5897f1c0a25f2743ce8113613a1673f89be9d073a0c7408e7d13653a0e73f89c09d0326a472b89aa9cff26dc72889b89cfb39bc73c89a49cdf39cc73789949ce739dc73989849cef39ec73b89769cf739ec73e8d2d1a56254273ece6b12bd39ee736896c9cf339bc73a89929cdf39cc73789829ce739dc73989749cef39dc73c8d2b1a52253a73cce6b12b939de736896a9ceb39bc73889809cdf39cc73789729ce739cc73a8d291a4e253273ace6b12b539ce73689689ce339bc4b88e711ce6349469189489ce739ac4ab4e719cda2592737ce6f1ce2349c692894a9ce339ac4ac4e6f92ce39b644389629cd7220c4aa4e698012244c0054e67801224440054e658012243c0054e63801224340054e61801224240054e5f801223b40054e5d800a22cc0034e5b800a22c40034e59800a22bc0034e57800a22b40034e55800222ac0014e53800222a40014e518002229c0014e4f800222940014e4d9112221444f4e4b910e220c44e4e49910a222444d4e479106221c44c4e45801622040044e43801621fc0044e41801621f40044e3f801621ec0044e3d801621e40044e3b90ea002a71cc873001538de435800a9c6b21a40054e33903e002a718c81d001538be40d800a9c5b1e040054e2b8efe002a714c6a1000d389e34f80069c4b1a740034e238cee000a710c6750005387e338800a9c3b173c0034e1b8b76000a70cc5b90005385e2db80029c2b15cc0034e138ae2001a708c56f000d383e2b680069c1b15140034e0b8a86001a704c541000d381e29180029c0b14840014e03800e147c0024e01800e14740024dff800e146c0024dfd800e14640024dfb800e145c0024df9800e14540024df78006144c0004df5800614440004df38006143c0004df1800614340004def8006142c0004ded8a0e00226f5c503001137a628080089bcf13c40044de589de00226f1c4cb0011378626480089bbf131c0044ddd898a00226edc3f7001137661fa80089baf0fcc0044dd587e200226e9c2c10009374615f80049b9f0af40024dcd857600126e5c2b90009372615b80049b8f0ad40024dc5856600126e1c2b10009370615780049b7f0a040004dbd84fe00026ddc27d000136e613d80009b6f09e40004db584ee00026d9c275000136c613980009b5f09c40004dad84da00226d5c26b001136a60b980049b4f05c40024da582de00126d1c16d000936860b580049b3f05a40024d9d82ce00126cdc165000936660b180049b2f05840024d95827200026c9c1370001364609a80009b1f04cc0004d8d826200026c5c12f0001362605c80049b0f02dc0024d85816a00126c1c0b30009360605880049aff02bc0024d7d815a00126bdc0ab000935e605480049aef029c0024d7580fe00026b9c07d000135c603d80009adf01e40004d6d80ee00026b5c073000935a603880049acf01bc0024d6580da00126b1c06b0009358603480049abf019c0024d5d80ca00126adc0630009356603080049aaf00c40004d55805e00026a9c02d0001354601580009a9f00a40004d4d804e00026a5c025000135260028023000d351e0028021000d3516002801f000d350e002801d000d3506002801b000d34fe0028019000d34f60008017000534ee0008015000534e60008013000534de0008011000534d6000800f000534ce000800d0005) (ReplayFast.packedGroup 6 0x424e06480c71c8d3d8e44585331ec54246446814f038a3cda847c26100ae0402846c3311e0e0d6a845c8930ede1b82844c4051c8d40f681e899c9ea33d4467a50879ea233ca73fce7f144539de73b89c8a04f409c4eb5085911e028c1309030a10707e446e81fca103334440a8cd2a0ff2f2418f8bcaa03f394419d901e9c4b2c043168b029c430a547108e251d6141f65808633160541ee82583ef0b36040a83cc7510e7141de35e8535008a222a83ace8f1c9541ce16c8738a0e32cfc8258b3ca0df2c3c5888b0116062bd44758aeca0db2f243778bcaa0d7187444750699116039446780e2a0cf056c22b50658ffa1fa2831cf0720c30cc41de8358a0bf0f041ea8f230e71404677b90111c9941760df888ca0b7412c44684bb00ba3a4282cc1571119415e41f88391145415644b8f45114620e441650538526135c2135051851e11842154f11911e15ac788504f896e05ec249504d8ba61764724504b84d22232824c0370335411e1878892a08b176c2ee8e48a087114c44a4ff589763fd2738ce4f0a493a2e22f8f2c9d7b1fec35f4ebb911e171431486209cf31c343848e489ce70414464810a9cdf0df41bc88a09d132f241978bca9d071cec49b8736a07f40fc7418e891cde3b1452e8e731cf227c475d89f91d7a3a345064e799d7a3a3473c8a11144a3a2c51f4e83a0662a1a81fca99152e40fc7418a88a07f3b1452c8ecd1daa3a068198a849d8b3b147408e7f144a40fc73c8a129d0328ec73f8a21143228e451688d5145539fe81f8a0f13e2410675c89f4a07f3ae475d89fa9d733ae481f90411cfe3a0481e8e70a08339dc4e5503fa04e276281ec9991fc2266a81dcb4b1cbe2d3281ccb851cba2e1a81bcc5307de3142742ccc71006332281acd111cce344a743cd191cd2346a73ccebb13fe39e48138e8713b93aee75d90351cee3a1281ad02713b540ce53d88910bbe29f274bcb791d2e22541548b76a0630874447502f87f63c52816c151038a06fa815c88d039201447825029912e3d0c7918828a04f274c05289d4a04b28ac51685b10b563932811cbc317ae2f645e48bcb177a240c5d95021911614d44418046a03f0224040501d86660a1c1ac4d99911a06dc6cc81baa0370bcc1788358a033396472550178ea214cc35b5015912e210c2f8882ea0270a7c16b8282a0231a0c35f500f8c5618a477b500d9caa0b341448282a0171f443e050098a4e1492803c7110aa2151a802c5871de5400e4478fd72003026c7254fff912e20a449c882e9d3f0cf474f4ffd844e223a7fdcd771af607da7fccd891b0607da7fbc89710ba1e544144dc586d637141b84ea3902639ac75188929feb0a942274ff380b20c227f8c1db03ba391a7f7c8410f0e20c27f6c58111153fae46281fa9fd305ec7f3c145038a06827f2c22d028a07f27f1c1dd01013f8602f888c9fbf126420184269fbb11842318e4a9fb71bdc37f8e4c9fb308b41124fd7843a088c6cd8fd5845e392a7e9c09101c93f462d685af11453f3e3e487c50f861f1c72685a70b52228a7e6cca70f9632a27e5cfcb08021f9a7e5c7e70f3622527e4c1f7117e07ea7e3c1471e593f16231814708553f0e231814708593f0644a829d08c23efe22c88e108a53ef63b0876d11453eee38f87369f7316cc2da88a29f6f15442bd4fb5911a224c7b684b71eaa0c240db8dc31f6736647254f238e3e3c8a7d8c71d0e713ebe67b84eb19f13eb638f87389f2312bc7c84fab912219ac2fd864a9f53197c3234fa78e5e1cb47264fa58d023e8e26b83509f43237c0de4f9f8c72228a7cec7990f2e39227cdc30d11253e6655a8aca9f2f2c041198b029f2b16842d18f689f271dbc3a04f91854a0c527c3c8950b8e3e1a7a2c8551e893e3e2a48f269f1b1d4439d4f8b899e07ea7c4c88d1e6e23847824f87912a217c77c8f858f7624d43df4f839e661ae27c0c5d10b8216f2731ccdb1cc633727bfc7511e693df660b838118313dee6538ca90fa21f4c7264f7984c2042a7bbc8c702093dd65f68bfe9ee7317c7308c609ed733ec7b54f718c4e223a7b7c64b11213db644984b7061939967328d049ed739946814f6990ae21444514f678f7a22527b2c71d1e913d8e445865f0af93d8636486b89ebf215c33788769ebb22543dc89470f793d6e2eb87ec9eb3223479b8f051eaa1304470889510023cea7abc35511e60d5a7aac88d096e3c127a9cca708ca32a27a8ccef09b233c2732ccff1cca34027a7c7510ee61cea7a6c7511e693d2e40085d70fd53d2630286031c913d1e77c88289e731c6c79c4f4590b6228a7a1c6010bfe39227a0c57b11153cfe445865f0af53cf644a87950f6e217c051888e9e771e543f74f398e32392279bc1c111193cd63b7873a9e671ba437588a29d2b3a5444a4f3190a621644514f2f8d261b6a796c42b11e610b2795c88b0cbe3c62794c8910bae1932793c71f0c02151a792c45511f2115a791c71d1c913c864498f1f11ee0c3278fc31111253c762fd88969e3739942794f1991161d442bd4f1785960b147234f15884e10bc6d184611c953c4e446815b09623a42788c88f10c21872787c15b089d3c36422882a9e17223c0a782269e13051c783c37f06f6392a782c1bb11193c0e734881910ae21da780c8971072214477d4eff8dba24d43704efd908a211c1a84efb905e)) (q (ReplayFast.packedGroup 6 0x45368a5914d17cd452e74b914b17a13a5e8388e97177541c683891471da63b5c5b75071a0e22e928a3d1471db2452459a5147a28a451c58f5145a28645145845143a27e450c579513fa27e450456e513f9d7e44fc56651a39caa224c34a86e30d4619e275fcec71d7e2ada763d0331d8e2a8a819cecf20662a3a78bcd351a66393c02c8f1700653e1e6fa8df11f0d3e3e72885611f1d3e0672987930c063e028d0c77d0d15467e3be855ca33b21bc29f519b90da1a227a8c4c3081d40d627682ac9d0b13f423c4eb989f60122762cec51d71409e7628a1d204e3a145194ecf9d8a3b3c81a8a1e9cc7398c7a851659cc645928b0d16122c946666528cb6a32f328c65b5195994a32d28c9cca31969464663d8c8ea31f31ec646518d987a39d28c5cc15185546266098c2aa30f30546145185982630a28c1cbed180146065e28bdaa2ff2f1c5ed517d978a2f728bdcbc717b945e67608bae9d272ca4749517796563a4a8bacaff162545ce57e8b12a2e32bfc58a516f95a62b9a8b6cad515d140fe81f8ac2a2d740fc5604eb9943a3b3a762cec51d7227da762c9f314153b7e6848ede9d87341c76f4ecd9a12343276acd071a1945a68b48aaa9d0345a4554503fa2d240fc5564ed19da22a428b4d1691d023b547668ec31d8a296a8b4ced11529459e7688a929dbf342c76f4e6599fa39927a8cced1ea145966758f50a10f33a4843516399ce421a731ccc51cc545866618e62a07b330481e515f997e40f2759ccbd1d65457665d8eb2a2b731fc81bd15918e139d66278e749d6b313475a4f7398963dcc81b8c589ee73dcc6335159a2ae4564622903718a945667b98c62a2af30bc8aacc1b22a730148a8cbf1229f2f8c8a6cbcd22972edc74bd07117413b065ba8ec09d932dcc7644ecb96e23b2a81ccb6d1da541c676b907120722dac74b8b7aa07340e45c4507197262e52749cb3b1d253b7659c8edc9db72cdc76d503b96663b6276bd1491dae40ec5989071168140ee81d8b4ea2932c6c8a3cb05228b2bbc8a1cad922832b2489fcab31d7f2a7c763d03315153b3e5189026a0673a148198ecf1d8e294c5178ebea06740cc53f4e85943640d64f98a069d6f262c75b4e8793123ada76fcedf1d0e40d468b4e879d0e347a76fcedf1d0a40d468a4e859d0e3472731ce6319b23a146674e639cc6338a81ed03d19ae3a14666503d9cc63382759ceb319aa3a146654eb39cc6337a73ace75206e317273acf7318d53ad675a903718b53ad67b98c689cef39dc81b8c569cef3dcc6324ec19d8239dc74b8b829cef40e45c84ec197262e72764cec91d823a5c5c04ec1a0722e3a764cb9317353b2e7658ec91d2e2dfa764d03917193b2e5c98b989da73b4c7658e9716f93b2e81c8b8a9da72e4c5cb4e939d263b4c8388b489da740ec5ab4edd9dba3b4c8388b469da740ec5aa4edb9db63b4c8388b449da740ec5a94ed99db23b4c8388b429da740ec5a84ed19da23b4c7618a571d953b468198a82a04f409c7688ec91d822952813d03315013ade75b90271cee3ad473a8eb3207944f6022888a9e1336ec6d88dbd06b23c242135009a09a392429c90089faf3f5c4474fe39ca202747f1513b9ca6060c0aa813aa0172254348900aa273395434a8678a26f39442a685469ccf399c438513590021faa809ce55202544ce72983ff028204ea898c6451121401e72890069fd708b40a28feb1fc944be7279008a25b394405080809f9f39447f14fc788c63f1a7f7cfef112d3f66447814f1fb13f463e187c51fa23f3a895ce51010e0cd40404e699cd221da7dbcfb7111544a67288546a24f217444a886110c63c3c4474f279ca23c9a7afce691ebd44961b888f906e5448e2598e6907c613dc28451219af2361c1b7511f86ea23241b7511d911615f448e8eeea23737246e8842aa233396c2318151038a051c0ba5117833a235c0cf4f779eee042288ac6491121444e72c80baa223113c44a510f8c4a223a886c621111d442e311888ea213187c44751079cbe19ca882ce550cf1440e3dc8894a2031f0444a50ff8f76225287ec7b7112943ee3df8894a1f31b6c44950f79cce141287ac0e9111543ce2bd888aa1e315f444550ef8c962242876c64711213c0e3b68f029d5f39f475750eb9caa0a0a730ce610f053bfe77f8892a1d31b8c44950e78dc2224a872c6dd1125438e729813aa1c339841fc50df9ca2020286ec0e31115436e076888aa1b3039444550d781ce222a86ac0eb1115434e7278032a1a306f444650cf9cba0b0a866c4511129432e22c8894a193115c44a50c79cb605d2862c1b91119430e72b8074a183394c2de50bf8442223a85ec223111d42ee10f888ea173397c13750b7844a223a85ac30b112542ce7338870a1630c4c44950af8612224a856c82f112d42ae7348876a15320a444b50a78c9a2242852c831112d428e4168896a14320ac44b509f9ca2151a820c6491121427632288909cff39a42844ec39d8639fc51a8a2d1456427473f8a351d1a28ac5168a370b4a286450e8a0913e2410284ec117111539fe73f909d213e39fc4f89041141627cc75b90271cee3ad473a903d1d66262445b898aa13f39fc5028a0913e2410284eca03141227c48204fa7982e3e9c60c509b8e9a1ce284cc2d705ba391a84bc89710be17ec7ff5095912a139c44a815b1fe9) (ReplayFast.packedGroup 6 0x2ed44498bd717b24c9683f8bbd26472e7c5d35321a56249d463e8bb511262ea45de8bd917d62fec6078c2518723ad463c8c89263a321463b8f73186a30846058bf717d24c7e5e98bd520fe2e7c8a4531da1023284961919922ca457c98dce6522c63dac988506ba21224948355319a08a1f9a931c80124c54c5e3e5846911294c561ee833106d53a1e25b84c1207f1fec3f7516ba4be45ac81f92a7153540fe740903ea56331b490b8c6ea4bf293c0a68a50a103420444a925f11193ade75b92b1111614d474352759886310493a93138ebe222a988cd0f1dbd4c3e2b2909ea61b2254152930b895e4442984c03709324c1e0a5819aa60b013c01a90d29feb3fd444a53038fae1f547265301897a12c43f552ff879a0f4c45051dd838a477297ec75307821ce297dd2a92462392a97cc85f0f2a20ca97bc3ef0ed60dd297ac4bd09621fba979c29d06f6447a978c67b0d1a4412977ca2d022e28aa713ce2721f54bb61e083b4a5d7016497252e98f1a20ca973c8970e2a4b8a972c03721a54b8e44b886121454b8643084e906e94b7e2d085a31145492e925888aa5bb024c2ac8f56a48b12940a591cd084e00ec92252db8962124a94bc7fb252d4b6635e86bf0a6a200c0cd51298aca44a296bc7e521514b5640186b8a5a71ffc73352d185164b3a714c6b91c521ada967c2a121d54b3601d90d2a5973f747924e279c4e43f2964d11121920a74963cda71c9549c693886bea58b0c947254e6990b239a2961ccb119663d4c6488c9aa523024494852c1993632b295fcaaf03b22ac295ec89502a2118c79252bb960218dc58152b989424ade26890f6a04f2fdc746cc0b18413b167628e8d204d4ad69548fdd24dd4ace17582ed03354ac674380451d6d4abe5d38bbca55b1f9485052aba1ea358486c52a9811a0dfc7ab52a7955e073455852a5982e0e3460c52a39c96472401e9232a543225482188f721914a7e6428c9aa53b1a8c775529b8146040294cc08b1fb94a5e4019288a52b13a4851529395ae2b7a948c14b03e94a3e3d19282a51b2c0431d8b02a51704ac7255289829610b270ed10b1c3a41aa734c8171cd14a1e40087e8a50b0a8c88852838cfa4412940c4bd111949fe16d82d51c8d49f644990e512663baa93dc53721c949e644a8c931ea6464c64f8cb124b949de5b3829516d149d662083d51885496e22f925a9e2321842b58f111c3a442a939c0a506d549be9378894a4e3246435e526f85463efa936c4b9114149ae6078c24a4d3309461c526780b64782932c8931dee393434790e8a4c741343f45261872a392a92fccd1097a334a92ed16122be39948b18ed51ed63b0a92dc45d114149663158e4ca49f493c44a525795be2bd292ac80124a71ae449786baa4a33bdc72686851d79493e22e84a9219149362a7909e9c1b1adc70686bea49714bc2cf8feca49314cc40486b6a48f159c84f52458512391a921c88f09ce056c8425241911616742aa8ef2a4233bfc908523f81860314723523d901e1fcc3f750bfa17e237c85e523ba3d2417291cc4e9215138ce2e2910e9c5b38b44518e311c661faa91bc80f246b1fd43f75233833a23640d1523185220dec1ac522f8c0a488490e8f48a3673bdc31a91b2a00b222c2a89005225148b684e892121dd48ae2948e709b1f47047f88e471b1e07d2914c25321dd489e447822d029e42da912c17f1c8d488e1f080c107693e167c28894a44317542e88e48a43f135c0a5835103ea0a2c7f8521d8a5639c290dc3ff07fa391a90cc0371fa5485e3d38896a42b04fc0ab90e2a3830cfc06191c0a42705dc8715211912a056c273909521ce439415484bd2221483e447822f013642fa8e2d0932389483644585570b3a3bca905c7890f163922904c67f2209481e32b92058bae193a7b8cf71123e442a901c67d2271480626c90a2a3ff13ac85451fd839e075478351fb9c8e3fc489d51f9908642828fbd04b21dd47d60e48041222d47ce4628356a16f223c85b88cd1ff93e864468fa11e0947c626c90a0a3df175c3fe87f0a3db0b3c06291b8a113100c8444fd39116093c7e951eb912a217c44751e984ba098c45051e7a3aa47240468f56a3cb00f47ee51e3829612941499053121610928f0c037018a05e486951df854643aa8eec1470341476e14590eaa3b3412c84e51d78cd2194487751d5838a072478351d382fa42728e8c25b21dd473e0aa90e2a39b12940a591cb8332238c0cd51c9838a072472551c781220d428e2c3e10769470e2eb88010fd13efe7df8894a38302840428fcea37f094c7d551bd808207240cf50658bae41928ddc89710821e3485051b98072061486951b785be0b8472351b5922e222c0228753012243628d9cf330c5e3bda8d8cf7d184946be44a845f09ba432a86dc88b21b6230486b51ad811a43d28d5cc81192d39de6398c471ced46a660e8c30a34f2fcc60651a597e6301a8a0cbcf17c941c68388bb8a2932e8c5dc503997462efa81dd03b20713b665838b1c9daf2c1c5914ed3a27e2bc28a3cadb15e1453e56d8af69d7f3afc5655033a0662a9a8a9ca8d154d45568198aa0a2b32a34550515ba2ae32ac8ad8c94a2af40dc8ad8c98a06f40dc8ab915918e940de81b8c82a2af454473b9157189145468a89155186545468a89153183d45468a69151181145368a6914f17e9))) (q (q (ReplayFast.packedGroup 6 0x101c2048e46a91b17dc850548ba1d6391aa44c05b215d521e29786bca90b052c0f952cf880e4b3aa41cc391d69520602d90d2a8ff39ec85452e3912e1c1442285f125c551f62e190c0a8f71e5444b547987ca0ed2a3bc10711760422a3ad18d231d4b9605f817925c951ce7e68894a8e31e1440991eea8df3084a36d385186a3dcaa35c65f28bd42fe6a38d3f111e3f5404b90bea8d342fc447546791163bcc48a8feca8cb0fbc0835463945a047451554519afe5142a30c89104a6517e820892b21d949a660792691d6951767a98f7b112951565e494551795516e5e58bc9065251668368892a8af2f244818bcaa8ab1bbc1968892a35346a473b545387d60174084531d990e4c72a28cd8503ed513e44886670caa43baa26c5db0f321f9aa25c76f0e9a1d02a24c8030fdd511e0d188b90341511608b85ab1115510e2f7856924993a9e4098ea6a1ab43544455441a4b604a40968fdca87f373c725543d83ea36040fd543b911e2bac712932795ea2c2a9ccc88b140a4e62811d023264d50e63a9874911164ea4046803721aa361ca1c8f56a05b40b444654399b7635d47235437807a07240d254359cf644127eac22d1fa950ce8888dc72191486644583c11116031490c54318e261c5c724542f8e2e15a484f505ba0b2416a83ecb01160641f431e88a2a05f135c148902ea0df2c448378aeb15e950b638a876b0e6d50ae449904711ea3e6aa14c29f0666476aa13c85d1fdd4cc63859330a84b101c8ef5423a5764a34726542191161d4429990f0a83f1c2c3a68738a6d32c049b48b02a83b35946b490dca837027c86f5419817a02fc72353df88ca11cc44a8e4b0fa24f7aa0bd38319115056152911ea82712dc74854118cb6201c859540f851a392aa06c09303ed502e4778354a81322542589110a80f225425890c8a80b119c3e58894a8070a449fb54018202233c08153ff8ea61d241aa53fd8bf6218441953fb9d2a447a9fcc37111ea0dba7d9c1a126e23eca9fbc35911820d4a9fac2911c954fce44892211f514f9e6f98def27ce22429f8c05d1ed94fbe3a98738a7db028c1b853cf911a4f3c9f5c893111a015425b8f9b1ad63d529f4c0531eed4c0e9818e571c954f9e32b922121d94f962fb884510654f8e2fd885f10654f860ab9110a7bf395c72653dd8d2e44129edc84310654f663c89208a7af223486888bb20b94f5609f93d3849e07d29e8c7510e714f3e02e8fb4a79b20043f853cb84ae07d29e4c891209609849a2922ca3d71d4c3a483509b17362c89d815723d536ae6d58e6ea78f093473753c584c23a42795c88b0a663caa9dfc253277d4f0e6b38d61033d4f06877904b1e6d435e445865d007a435a9dfc13f26e14ef60a6819ea777195c32e819ca773028c08153b79ede412c78253b586aa0d6404482871c8d4ece0828d7902014ec69d58e8f1b8a392a9d7c89320da2f4a9d6c85f21514eae0878099020d4ea686c8d7f21ad4e9e1f5901d81460daa8f9c333050e47cc80e4efd85263bf29d2c7510e754e8e089811511414e866e98e4aa257028489553119926464c8b08e65193e32c48af91631ed64c429cfc28f08494e766c28d7f03e53d1e44b885f1e8d4e6e1e083d50e794e669778ecea72f175429c921ca7274e4c1a7539581224d2c26b9393920a0d429c8c76f0e6d4e3e4468151038a43429c6c7570eba228a9c5c29522093b4692f8a9d111a2a249538ed1154a2ae293cd08124f14976840925ca2af49d49588eb724ee497c8ab518da4ea463273bd2b124ea39da8aed08122b940de92f92b124ea3adc93b903719393dce93a8f72a2cf497c8b3503ba4ee40ea765d2771d95451692f8eb7228a2c8a764d2771d9145e693b91789d03497c7405389a4be3b42819ceb724be40ca8b4d25f22d1453675b927724be45346034e97a4be49dc75b8e96a0e33adc92f927720e13b4e92f8eb71da5450e92f8eb72285452e75b925f24ee452c5f251559d6e497c8aa53879d6e497c8a28b1c9d7f497c75b8ebe9d8f497c75b8ec69d9f497c75b8ece9d8b497c75b8ec4a27f497c75b913f15ed45be8b5916ea2db45ac8b65161a1024582731d0811cc545968409164a07b420481e515fa102457a8c8d2b12321463e958918e9d6b49d475a4e75a4ea30fc73a5385a56231da9c1d2b118f14e063ae90b2a6ff222c06083bb21e94df627184ad07ce099427b8e7ea6f7056487153798906200c3f553778e3e1cda9bace471d3e0a8c1b553739c963f741488428a6e3066c6b181a0a6df0a4c1de833106a14db67cb8b0ea6d71fcc3fc88a2a6d3190431f8e4ca6cf124465c5365a66a43844504e9585523a5286ad0d5116a43d29b1c69525054d8638787111c914d7e25881571d214d760608106a6b743144728f36a6b3010c12791cca6af0cc47838f56a6ab1f9487653539602091c58153518bf63ca29a7c385071622829a6c2cd05a2391a9a5c09109ae0d3a9a4c8970bf621848545347a472139c9a2c5fb111d4d0e1e08f56a68328b42d28a2aa04f2fbc7be9026a67f223c273815b21754cf644885fb11223eac33589210c894cee75b925f153a3afa99cc78d21494cde12790d8a66b0c6418d88a0a6671da43a053318e921ce2997c88b21ae22fc86a532d811608bc0fe532982964ca2995c15b20b94a4626b9290a653010c25281a4a64f) (ReplayFast.packedGroup 6 0x361c6b4943eab770fa473f55b5ab6a56e644b870b292556de0a59524ab6b225c38590a309b6052c0fa55b389ce4d1444b55b19766515c5da4faf9f5e56c444a8cf710ce33e27d7cfaf111d56c667b84e919f145b6acf8ad122d956be57d906ea7e34fc444955ada09643baad5c8970f2a42b2a5dc8011eb547f68fe94bb1cdd56a644b84db23e2251c85155a79de6245c77755a5848e090c72555a382fa2232ad0c141239d567e562959d158d4db64478aed15f24db2acec8910bfa077c447559b97921bdc5e55599885e237421555978242040aacac2892125564e8259040ab23505c64f5225830248927f5cfeb2b11563e76c903aab1b36746d490b6ab1746948d455899faa392c04781fcab0f0dcc4668374a64f2b5c7cb8adf264d56160a5932d849e4cb2abac3d12ae9560e0a3819eab0327c450c92ef1d8d4e6644983eb00ba224c25b82c9215d44ee0a1913a9ffb3f547fe4ecf93e23b3c9cc540595c22bd4a02557fa70a2f02944c499251155f60a594e4aaf7024c0fa53418be617d47244ecf9d9e3b149a08a18aaf314a43a886bcaaef3d2444850c18bb64302abac293272953061dc94c0aae7139c94a8f43111d55c602280430d7955be05280a31e4e223aab6ce4b05223c52ab5c88b022254ea80ec4e72039433e6b4953aa7eb4fd478390cf1c954e9e15284e7274d55a61bf80992249433e7ee90ceaacf3a54775556587de4392ab1c0a32ab1558676d8b0b1641557e1998e46aabb36947255559aab20daaaadcfc72aa55566482836caaaf3614725554baa9642a2aaad02728d9554e78392f306e20264725555186a2360c1ac554f82b244ca76dd4f71db539dea7b8e76a07753dc81d4edda9ee3b728bbd4f722ed3a4ea7b8e929d2f53dc74b5071a9ee41c28a5d4f72295553626b814b084a242c213554b92524292aa4c7510e81551e273809b06dd551614b90eaaa871e54aa0c8130fdd54fe064805721a554f63a88738aa77222c01e90daaa73086c10c8e90aa6f056c22d553586ea35f41b5553389d242b2811cbc3204554c62df93bcaa5f0cc419b87389e1b225c3858f0caa5b225c38a90a8aa57196432755298292118c2165293961e41bc7129292aa4f0174739552589ae07d2a91c8030f52485c2135521955e17a4558551f97921bcc5e554059f2e2c2a98bd3172809440e44a90fd127e440a7e6ccad195e3f3463e91aaa7bf329c65487d327bd54765e48bcb1d124b12a8dc6530cc2228a981ce5d1c995016a029302a617225498584af2a3336748655517895e116aa8ac22d03f5544e0fd81f704a6544604990f2a6174c2c44a5409912a056ca04550f846208ac450550d8e921ce2a85c253214d54265e48fdb1795541e44984bb00ba42baa82c8030fd14be62f892f8aa070cdc854550189b642b2a7fd0b7045a400aa7ec0a307c20daaa7dc8970f1a52caa7cc5a70b5a3deaa7bcb2f04a62cb28b4d169153a2a92a7acbe1066e2f7a9efcca727be32a2a56d4ad250253ce4498813112953c626d884106a953be449829906ea373c78f54ed85221092a75c6ef064a224aa74c4db2159539e0ed840926f55396048824f03ea538e47481f2a36b1aec8da86bea7df0f049f74ee39116391c91f8ee2a5d7060497554e191160f440219068a9bf224c02e83e5215d53760e581c71141536e2a8909ea9b31fbc49187e6a9af0f8474754d5912a3fd425d82a512164332a69cd5b1ace4312a68ca8922a62ae455d92a715364562a67c85f0be2210c97454cd8cfa39e488252058cd64812a65d0450cd6193aa64c4cf08493ae675c80cca98f39ac74854c5812207d2a61c53b0a7242baa60c3c3114152fe656903ca97b07ec46281fca9671c2ca5954bb83a2075c78354b989b63b2aa5bcb0104862c0aa5ac357118a0d62a59c8411d9545c6335909ca2eb45d48b88b0116062be457688eb15d552c619b83310e6d3b063a4870b0e8138468788e1121e5464669b8d3d1d3e0a7c1ee836a9d97225c850892d214949f629c927ca7072f2437e8bcaa47722341be837923aa48ea83ace9f07c2371483a4d63885606840cd8d631fb946368c693829ceb39d49c1518f9cea463a76dcedb1d953a067408abca2d345a455f5383a70646428a8d38319153dce7b98c1d186d39de73b92771d6e497c8a84ec99d9249dc7608bb0a95f3b245d653859d922eaa7b9cf7327093ad661d8eb4a95b130444652c9a59222527dad3eb1f6952ae3d1938aa8534264723908928514b4616a833925a14f9638593e49d4f3a9c44a51c789ae471a86bc65921ad362e6c88d8aa6a34d444485339a672225a994c24f26514bae05f92eaa66f14a4445852d266d4d7e0c1935e9e233c444474fa58cfa3e928ebd1d7112152a62fa8553213d48560bb9214a94f225c42087871055480e38492029f9f0cd42fd8fcf0142223a7e7c5fb111e02247e751b985a646e2a52c3fd0546476aa51c4db10954b3e16b92cea5cb015c97254a18e2e491a9ecc71d27b14f7e23a93dea6b74d6c446549f8bde152c2b0909e9cd31dd473452b9879e4ae2806c3fd067a0a8c806522da45a2242a4ec8951b863744228549b8bea157c2a5909e9d5b024c7564eb1852a3ac28a9d16722a5526619883dd054a0dca8d6d1ad1115525e04b8106a0d741ac447549590ba4292a49c8452145524643090a2a91f)) (q (ReplayFast.packedGroup 6 0x401601d819aabbb2baca1d8af52bb95326605946ea0030dd41b882992001597e5908edaabd3020c86f53a186ea54d49d0516da2da57a44454deda2be4c6ab26c1fb297242da79dc893045e3f5477082991e3d45b6448916d07560e9c1d9888b112a52b444b87951e761f9c446909710061774447964d112245b444a88970f2a425c44794ad0fce568c79d87ff0fea200c445888d2ca6052ca268ded074e0ebc3a688bd2cbe567447481db2c4a47fca648251200a13e472a84ff1ea2102ab26c893289658dc7a480a304c258948ff8e8f211e0dac6e2964d1fad4c9e09288a0a9a3534444556498146423aa68d04b0356097c91488a10346049429a8fecacaf595c44b516d91161d34544938922d245b4afe8a031d9e5344afd8ae522ea2254a568cb92c920f7444b8ce50f2a2244a46909715ae223c576936d1f2e4c9c8bb8b271dba3b244468a9d095622f495391591f32451c76b8edb295e40fca2687e70fde31f4ad185dd10061fd43ff814b2406052c5018ecf151245649538f99228e22f47cb83dd1922300c1d4830307620b1c17f82f7176a2e7c5e48bc123022c5c5d38bd71db22ef46b1903b17a6460c8a495ff22822ff4b218c0f231646c48c78eb5282e327c8cc925d1962329c654847501460984086837327863c1a901d65f2b3a23a40ed96251ffe47fcafc8425299240141308e5524065334848840b1d2a1ec42068f1f1d0a59746e884771c96379cb0054c9911e06840d581a9014642eab2fc5dd2b46222c44b962f111a22f425f84ab0f2a425c44783dd0e9a597c1298251200a480ca66826121223a540a595f5212e0f74a649097111e5234445889707ba1d3426f84eb119a47fc45090a51e92136c41b9203084a3c7c6e883271bae376c7ea837303ee0eb40498f792cb63bcaa64cf1f2cba400c1908dd129922282b2fc14b2bea22f425f84ab112e1e5484b888f03424dc40d581a9216e08c47ea82992cbe225c3ca90972c6e3d247749624acbf3c7c6e883212cb21092b2ec1c91aca445a802c2530bba225c3ca888b1e9241148508fff245247dc2a89007106e215c8028ef3014a3ee4081565b8ee24b7ab2cc4d31141595e7ca92df106e4292b2ac29f21d5594e3c2903eaca3200c3f7564f818e027c080564d9b723fc2b25c47308ea392ab24c89311162254a569637112e1e54aa187e7246e51243ff95a3029622442ee90452c5e3d242a887611ffe3da432a95f12b4e066c70f9228a4a73bdc92956478a5e1ae2b22c785102640fa94cd32f111600f494c90d4ac872fe46058f7d184159063b7962eac7f09340ce547d8b8e51f2b1ec09928ed46e602b80bf237158ee72485391ce158e63ca93ccac6f1e5c9b153cd8bae4f32b1ac25f02094be642292f8ac67028ca005631ac524692b17c7490e8141c68388e97228258b683f8b9eac570f1c87b5629a2924502b13c67d27b9589644b8e772141523644b884529193bc6778960aac4739ec7ff56219122175c2fb90ecac3f489c801561d90a24292871c14321c5586e41b90a2a40b17ec90256158bf25852b0cc8910bae43b2b0bcdc51fad58562b494daac274114b0654bfa326505ca5f5611a07a4c6ab07d2a51c96305c1c48c18ac1b1fec3f8531f976a224c5d48bbd263d42ae3bc90aaac173ef43a056099cb24722a5fcc9f190a32c464d94bf263544a62a89128ac0f1a548824fef89d63fbaa73c13f29cd581658095a51605580e3b58740a02317147c25253a4a614bc8084e77829639dab00c09b06d93acea338fed0a6a066a8adc7050d2e4a3aaf5c0352bd53ade3e687cf114549de29490f2a4eb02648e450e991263bac48d90e8a56314e4915525f8bde44a28abcf7d23513f3644a8c9119363f328b1d1631ed539de26d8841084d567e12990eca63b139cad588949f5f3ebc98e54f5a9ea27c4acf8e76a6233ebc98853219f5e53d4990533bab3e27c499d52799f5e49e292ecfaf24b953deacf89f129ea53dc8ab5081a9ea567c4f894f72102497c958927524ee3adc8ad8eb2a06f53d4acf89f129ee40da8a0d4f5228145164f8959f2289460ea7a91829eeb53d47ba503393e240ca8a6d4f513e2567ca7b914ca0e327c4acf90709da727c4acf8ed2a28727c4acf9142a2ab27c48aa538793e2567c9c34ebf93e2567c75f4ec793e23b1a762c9f11d893e66acf8f98a27f567c4f8913ea2df567c8b7516bab3e45ac5698ae89ccb3ebc7324f6b9f5e3daaaffd4f517d157f6acf8ad0abf7567c5674d63a9ea2faaafbc42b2bee358aafcc4db214157de21c920eabeb09240e381a0abe741143f855f18eb614d487955ef8b8e43f2af6c699220157ae02590d2a4b318a492c55e98e9a1ce278bce47212600ec78b55e7812e040aaf2c14121c5452e01d953e9d2f567ca7a89f11d2e4504ad8914aa6373ebc8b2931aabc7485c3ca92db112957866b28d6121c1577e7cb8aeaabbb2c3456b9146abb739647ed55d99ab20c52aebc5770d6d57563fe85d70fd1574e1c18e4aa377225c38591baa813139ca045281a50212c43f355d18ede1ceaae7d59f13e245549538f98ab9b137427094dcab973b5c76d55c38086570aae4c795212d571e40187e8ab8b225c421948cab870504252819aab831fec3c687e8ab7f428c4a195029acf374c6d48e4aa40f19ac2f592069ab7356c6b38f88ab7b) (q (ReplayFast.packedGroup 6 0x5b263a49332ac6b4e8cb1a88a0a2b722548ad8795112d5b1e82287eaad8b4e8c9ae53e982224fa28add4ad22da2254448889722b65b147fb4eb79d6e32a2730c6f91cc15b1630290450fcd5b0e7768104ad83094c876514b85a2452ab5fc0891fc55af6b3c8cb0abd30254af4503b82f205dc7235387a70e40ea8a5c17922955aee0479112acf359e465356b98f9a32a2af3c11d2bcd3b6e2f5864ea80b2c2cae55697ad2e50128a2d1451db55ade3b5962ea1b74e8c86d56b59f32453ab59c7490e7d5ac641e90a4ad5f1dac3a056038e9a580ab56d15f210d5aae25d8893208a58ec35693009d1b3a3475a56a9aad63c1ab53c41d08425a960d088b5033d5a8e12992329da33b44afd55ff97aa57fab50c66b2c995a7e82590a6ad3b3bb4a3b569b912e39eca465279a82e49e2b4cd21729195a5eb348b0aad27223454e92a71d2d35ae6b58374a9a31ffc3329380a59b3f04951534da69a4b32b2cc29d223d377e8c28c0f1bbd59b67ee937e9ed728b40908a2aa07f1e3481f50879cc6457473290871d9a3dac76f537f885e236421456018cd243bab43d0450bd645c2ad0c1772b4152e608881c9218552a62b294a8a64f048c9935283a5064112713d2590c22183c7134f9d9f3a1f9a85cc85f112d448672d951cacd338945764ed99db240ea80ccca719523dec23a8473203141c68129070a7db0f849f6566f84c2040294cc0a304c25002ab9c66b0c8958fe0e3963ead17454464f4eab9fc23aaa78dc4711e353b66b338ed8a8fb17b4a3e53af9d2a5562b42ca89111a2a749539684a8af57fca2b93ae9d9700dc445516da2da3b2c447888d2d1623a40519572ad1745b44468ecb248555ce130933ead2b2ef4b12569184a64f02ae9d5872a6a574a765d16d112e363c0a58ecb2d225a54ab99331111a12a425c9301100610acb4584372532225c44885fb22da52b40a59573111a12ec449966f09b6428c42a93010fea1ffc3ad944f2c154a66445824f01824a640bb81790366238c74f8199007a59a47ee83d72242228411f90b8aae745b444888971b1e052c76594ad2b4617744469573095212ec25c889329721e547e096872c02222c06096411116093cb4a814b2d220f849d1968908c6446421481ed047a4dfc45056019122223444b85fb0bba52b48b68d8f02963b2c25d8893297239ecb4395730f2a3f043ed84b90952568cb4a96910eb65804b36855129b644dc4839659014a494c72d83ad28ee3bb4a688e8f1c960464b4956958296128c2698426ad27046c4505691899e117c2144ecba95a485ca248ecaa533222c127814b034257d494c94dcacb31294b2c54ebabba3e5c585560182961774ab987a3208a17ec1f0814b29b602941b5843709ae10a2ab9d3470f4655ca6c7d4ad0f1a40fab47c7490e7159f61f0967ca99b1dbc76055f7866239bc1ba50518256510294cd44107764a62b36c7a31e8644a473d54b9a97259b26efcc2528ea520ca0b9310aae710d4ab984db085159a621b843508c64e82acccb251db9596644b900d07c259642fd9599213a223482581772cd1566680683e12cb2485ca3095991bbe052c9b8888d097257d482856598296568c44684a911c212e48fa95f520a2490cace9658a0a3052cb4588970bf63b2c8288fc52b32109c725843709a602649a7836cacb3052cb45965920a2485c7e284272bee392c0f2920eabef223c0a5968b033657dc01d8ff0acb3052c44b90a12bf239dc2198424a0a3414423092172bf21092b26c5eb0cb243ba6b5d5351ad650faac2cab92bf558de3f589410fcd3b2e90b84331d96136c212568b887e10d4acc567f8aa659fa8b6d4ad112a45b412788970f2a5a2c4489097291a223c0a596370fce5124ad185dd208a22340d08f49035606a48ff95f92b0a23a40f990bb0126029484f5585a06207d40528093213d58965e995fead17225444b87951122425c447916d1126223499891c107ba52b4b299359097e12ac0a587e70bba176cad1948d049e1fbc401968b286e3f9c0d095f5035606a4b1282ff24fe0ea40ed95872b0a59346b391c904625962b12c897291a425c4478893117a0114b12874911260f740a5824f075e0eaca66968eac4b06a40d5874907ba12fca66803711260f740a5888f112e093c85091ff2c4a57e4b47842507320cf487b8ff11b1e5614b2696012006035c6b394eaacb310941c19658a9d70c8487054cdab3a3d24ac294cd0cfa472474a86bd29d63c7ab47d1ff2bf253bcb46cfd51c96022c0f94ea584c23a92b45c24f0296066a89bc561226d5a269518eed2c795a1e3a48738ad0b45647cc508d81224232b41c04500861adab40cbf7181559fe2f7930eacfb027c1b552538eb6494ab3dc8e92175421644781db02aa4212b3cd64b195159de2fd909ca837424ca0d567583ee235c0fc56739f322b82b38d1c9222d3aa674a8ea8acdf1f9ca9187eaacdb40fc3f78803084d59ae74a90fcacd306d40bc964f1c8d599e7cc9146accb0cc4b31cf0720015726ae48896acc317143e98f849dd34574b2dd0871ed5376e1798b9e9baf2ea45de560189b621140fd84251bbe543a6f3cc0b1d0b2f4caff8bf69bc30814103836a9bbb37746f081a0a4bb2f241928bcaa63f4c7caff51419ed220ca901c89305320c5c78f4ed7ac0a3974a1155dd95c257727a8ce5d2049) (ReplayFast.packedGroup 6 0x44ec14782892ed6222cbbd9227225e015402d8e4b1faa391c74f8083216e44b40d883b3092544be89788972ef25e14bc5913b05125dac445977b051e181430190952f0e0f7414a8795295634cc19f8f3b2c0e402279dc8972b3a489c445865f052a12dcba390af20060da479d91050b4a5d4c7a454c1a9824d92a55c795052a391c7278f49220a1a54a555105896e42bc74a9104a25f5de4bc288972f1644ec144976b1116197cbb9860326c2149c88e8589225d3cee05092272e8e42bc79d97491c960d740419112aef35e1484a88972f160a54bbc82952eea225cbc5860326c2393c387978522760f7425b91c11c8e36bca61922eaeeb5dd44455779aef25e3cbc288972f1644ec1ee84b723825a32bc7d77511155a36b468e951b5e4a3cbc7568da15e3f8402d8e471caa48babc7ce4723db393c7a4578b8bae5e1489d90ed0cbe222c8e0978b051247b2bc5d785212a5e2c8768653052a2004bc757719b925dc46cc8e47260a5a32bc7c8972e7220f43ca978f1ffd44ee0ed913aaf1f1d24b1787630d7e1fc47188f68af1b391c7f8913aaf171c2c44b576ba38247b68f68e46af0f225c3ca9096af0b175c44b888f2f0a5e1cbb58795212d46e632f90ecaed712dc1f5805d1b92225c2fd8295112a0a94bb5805d096e0fac6e488970bf64af48dc8eed01824f24a9351b99116197c876576ba136222c95e97711dda53acba2976b2372391c82d909caf13055c74f5787912e223c2fd9572af0b1c2c44b5783ae8249c2bc0c65f0c9d5dfe130888ea923225c2fd9490aefb074c725577ba0965dcabbbc7592eed524e44b85f729255de69cb93631e914f2ea7193caa84f225c3829426aeef20f485957758eb65d0a6d1cda303e55d96bb281f2aee7197c88a5771852a36bc144976b8e925daabb7c2611e255db698d903d258322546498f5325815d160c29744aed742bc18a86ef24e15da66ce8da727ad5d9e73e8e90aecb09141208e4aaec7053c11457619faa08a2bafd2a72b0958ce02e82612c655d7609e91faa14f199c853540782a2501abadc15103855d6644a86d50d9e5cc2884d109221a24ac4475757a15e0c5437786beaeab016ca1557538a4e4472ba8cdcb1fa94d0632b934121d95d3e6cc96c29b9337046e48314a5434a8444a574d9b82372485a52a182a2118c950563387d658caba5d0ef106619a47b457499fb2400c6e59000ad735ae4653574780aa0c74a1551918146464484957458306391aba1c53310021ada8f6c05b23d95d0602e83e529be1bbc18a573f839e0754725573d8bee195c876573b8ff61e14af953638f3a4d8ab9cd0a3128e4282a4bc10f292d5cde060826101460f849d8551f8cb243b28becbb3112646048be8bc91796547c5e086f1270a508cb9acb0b1db94c0e31b93032b493e768228f9cabaf1d6caeb5733a42e1f9ab50cec51d9e2864b508a04ae63440448f8f66ae5f1e8cb6356e9a70a5ba2b96c23d218d5cae445852f0b3e43c2b94c1211c955c9e82296369ee33dc4447510f8cce443ab92c56b22155c8e29790f0ae43225c2fd885f2b5556064458a052b015c7e6a08d3f1a864a8ab8ecbd71ac55c6eac78e252dad455e8a69156ae335b5c7698e252b1d5c5e35a87eeacab0b54b2a571591262ecc8369628ae1f2f24a8482fb1cb65c3ab89d51d1cb25422b88c75b0a521adab87cbc92a3a0bf4a9a570dac9e391ab85c893176a41fcb4a55e9abd2391a983c24f260d5c269d190f4ae0f12640a584d708615c16a118e572c095c0e04f9124ac57134cb154ecd9d9a3b7ab80c6590c9d5bfe04c8108adfb3be49f15669ab9659a48a256fb9d2a1a64a7e56f998423ad2b7bd6431d694aee95d9024adeb19547795479818251e2b79d4af178144868909508a417482c9048e48ade3424ca3c54e782fe539ab77d39d22255bb6acf81f49d872ed44498ba92db22ef45cf907f2c4953ae05e94eaabdb225442e95ec9dab3b54761561784c2028c1f09616a87750ecb2f56eb9d8a4562b74cbc12dcf2f5cafe5369ac4a57fca8f914926d2563ab72cc87193632cc8af8e631d9a3b7cb2d915d1ea632b2b71cb9f2db153ae04f8108a29f2b5c56f914f29d55b86349928ea4fb224ca5687e70f461e9473d888d2d5649f2b6fcc1118495b760288fdca9174b94a4556db814651da847d093211d5b6681c96252bfe41b45da9148a5174a2ca205087995a421ab6bcad72286563caef93869d93025ca005317994e4c5c6544deda2a2327c7a98cb1233237b2902c65f240950d66f98df7286945de8bb8ec89d273a4c7645179a2ee45e28c1ce9322f13b367328ecc9dab399476a4d639ac6460ab6acd6317f957f66b18bfa9d033a04afe5169a2d257f276ecb271db957ee55d95faada713a444a886709d6223a759ceb3111542361e0908ca9ff53fc4475171a2e22242b58d6b1112d55ceab98890ac9b593444856d18e16512ab1cc8132c7149de93b888aa813502444a55f1abe2222aadfd5bf112d5b3e1bf84e706620f7404d82a506ed52cea598896a05f351c6a1902ead9b0fec0bd849925b5577690b91f0ad435a84448567f8e1a59faa3ec78b28f9497e2a7925eab4f569c44552d187fa4b42792cf251129362e6c98d8aa6bf4d7c446528f8e1e4a3aa52c33329495a5eb4b95dc9acf36246b356cb807a04440e480512185))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4c95f5807812602447955407912a392c7ee94069e5f1da47975805984651b2c01cfdd11294f6e2fb93daaec708b4bb1580181260d42bffcd611ab2040a6cfcd971b3e4d6abfec0551ed95fee02286baa9571c2c14894aaaff3506472380571ce55fde4468e4b2392366c9eb57f58112502aa07c7531e0e502c1ac808f281d5bb6190950e9c2f053470b96eca5ef0dec14c92f6afe722340bd84b125e640acbf854c5849e5312bf8c88d2392392c0a893d6afdf056c1308228afdb472482e57eb9fc243e2bf4d3912fcf176c2ee8f22afcb3be47248f232271426e385909aafc7222c0e291c91dda5f8604690d49d9321847644e89829e3a22764c88f04c23b22bd8c17b2f61533e79194ceafbf4114a8f56ff821e5bfabeec08721a95e9644a81c50392472414e97a4afb71d8439d57d9a0964742bebc8910bee19649db57d59122194433390ee9e0719b478157d3911e19ac83557d1911a05ec25b9778af9f222c127803d20d15f3612481faad5b052c7ef4fcd9922321c64d8fcd19665ab2be5c893295a39ac85797c991f642d2be3c3d31f295f164a287e8af87360c6bb83709af3361c6bc8370a7ff4e9439d888b011a4ffaa05d40b06a55f068b3888d153a2a94baf529395be4db457d9292af7f351469f80991e0e0dc26becd771afa0d4abdec88b0ab21d3477957bb91261da434c90f89b0336246c08352af73094cace90ecaf6f0ccc151911eaf6b0dfc04c810f22255ece24c814b239205ecb5257b189324772bd7c4e706ed5eb674f901caf57200c40081a0af53224c15283dd2a0e027c93f553587ba0a94a9a5765899e5d92bd3d2c927ad5e969d08fbeaf4707246ac9116af433b3c8b38aa52b0a2b8489f96971f315e7e44a82a3080e502298dccb122be4c6abced04528bd5e6e44b870b214151e61e09478af331ab487854878dda521abcbc1c92d4959a68a19668ac7b043cb1e538795da4e1a75bceb7194d59be04e966ea7a73fc4bc6808527a55e5672391b72a7d5e4e50c92ef22a95e461fd8fdd25115e36844978cad1b18c48d9578f973e5c52a61c893216a23fc78f531387924c4a904c69524115dd644b8f2321415d262f591d2aefb022486f52bf955e2ac444692bf2ef94d9605285950201521632c84d7011e094ca4253ad912e17ec9d6575384a6052c0cd510590be5b4c44780a31b8940262fd90a8ac0f56742fb96749e770cdc19887389eef225c38a8ff6ad5f1d4438a96aead3f0174b4f8f77268954b644b885d2a5934ce77586a3227152ae19b837b27ed44b678393f6a25f393c844576b86e20fbc87c5309849e4c22bbcc1c900aa3e82ac1cf0723aa560abaec89524363efa7cac4a3256d572e40184992a85577e7ee925b00a2097c08f8104a9c3222c048824f29c14516502888b14324bbcb6b576d9926321c64d8cb32ed937b66498ded11293e667679167154a56148ac8f99229e2b5c8a191452bbe572abc3cc93190e326c65991651daa458c6f1d2c120795ca6b9482d92662225a9d1d2c5053642d28d7cfdd0536432ab15c14908c610a2a10c3eb1d394f3673d93cca60b3d248ff5729ae52225c385968eae53175cb94805d260a508444b972927920f94b19962b01824eac4479527235e1e5484b54219116197ca10965528be223c752913b212550862019420a35f044402e84b7112a0fec1528fdd257a46bc86583151dda138419193a2ae53225cb948de32f0e222c32f85330eb644747ca8de32e525e1c445865f0a664474bae97789f2b208c4a3865f0bae200473387f1101a3e52bbcc8970bae1e5440096b1214a1fc441b880d10224b7abaec8970c0a197c3879221208216249175729af0e222c32f85d721d95e1e6f19787242e425c44791c124ce4222bc3cde32f0e223c89d93052caa47049338e469bc722541fd90951bc558ae24a84f504aa58aa6f1c897267a223a9e9c14b27a54b1619792c4ad3f0174b4f8104a99b3e6c6e190aeaee3197c87651239d2a1b3c8575767a0965d9a7acc15b111d3b6e3358eda9f93027c8184dc99e924282b2ac33d2ca9595e04c8102a4bb0c5c92e54679eea4612a06c29906295e0e1338e7e9b6b053c72557859faa0c9ca874e8982f647240e157778cc25dda92ec29921613b0eb128ec324ba3a24b02958ea797094c9e551039cfa440a982c897260a0b649985305a60a225c38587490e714c1698297851b6a508602e921707f6101444a9093212e3a94447550d912e17dc7865305912e4c14385950ca60b0a54bc2921707f622549829421051e5e0c44b870b2f16106c20b83dd11161c2c32f888f0bae5dec87690412b3a222c3a6848b28961d049f5858d1faa5034a3354219116197ca1085330e9a225c38595490d6e1dc440588052cad4c16bc283fb112a106c20b840507ba5e0c4478db5242e225c25b91c1247e4224ba2805b260a434c6e48fd50e165e2c7e4959d23fe48b48258f5922465dc47488d99049622fc12a80dd0422392c88994cd269e378ca15559589ca56eabc1d785242e425c1fd8894af17225c2fb88452e715e1644b97850e165432bc2d78507ba5e2cb19805d1d4a0984b2780a30206222c32f978322765652af3d5e72e515e0e06484b700ba37244458261052a1d6c29990f12f06579c0908daf1c965d74849578b8bae5e1484a97872f16567425b977911e2) (ReplayFast.packedGroup 6 0x22541cd88971d824dd490b878d0f461e9484a97af1bde14e490897c32d563e82bd7d49d0ede3b04abb97aea6eb50e444683b111220ea41d29897293a1dbc44a9375112e3b040ad84e707364a1c6c1888d076222441d483a5293a22549ba889709ce0e6cb51876f1d822254273888d313a5b3c875589d911a475444a815b09ce627414e91c901360dc4b578fd2b13b2254273890b21995a8e7d096cf2d45360e6c181c9038a4754c4e876f1d8206ac87588950bf656cc7e09002b13b4b24888809b1b6e0dc4b57888b313a44ac8e74d83911a3e84a5694491b055f0ec4f889509ce056c92791c903925f0cc5251cfa39e391ab67c44108663f3cbae549d911a22540ad84e711260a9425d90b521a25274b6791c8a6eb0e941cd83a905b6224c3b793751d82225a9bac8930ede393c44888972f5e180c7919374af5f225c446889521d65a8e7c4904b23ee48b4b515375aa924862a1cd897111a0e941cd83a907625674a1c8e4f1aae353c16d8d532c924dd444688911126204ca2697af112e135c3ca9819246260aca249670a6eb22549ba8893111a59246c6959d21d6225a9bacf89209647dc9168253246550e644b888d312e3fc46db8dbd05aa224c7878db12b3a0e941cd83a9076240fca1c9375111a224c69e8e551a7656743ca98a9112a139c44898ad2f5a411404994a13156427a9bad44926ea225478488911caa5674c5685db0bba41140498f23260a427ca5092729e136224051826102023f84bdd94fd2da63ffca748f08a8733fc4c4b888d1b6e36f416a88931e1e40fc6d88d3d1a760e941d483b10fce1fac3ca8803112a627c7e284e702b649bc88898a90972224c1d2839b075e0ec4bd697b90ede3e4caa494391116613c95b928aa1d7225427381c9038a47549ab97c32392627c918829d2b0e1c54aee57c3a5525f0cb57888a9b1b2234b24876f1d82225a6c1c4d7222e48c4c1591c8af5f39e4b20527998fa49e29bac89109ce223478794491a7a395469d959d315a176c2ee904501263c8c84f80a526ea5ebca50872b1b0662247ee959d2a02540c218937f1b1a391c87591b7207d62ae0529374b1536224b6d80a331515eb638a97ac9e1f52b4409889509ce3c3ac56c88d315a34ecace888d31561c2c8dd96413112028cc5491ff2bf20ddca7e937f1b0e3ddcc0158adadb61dbc76098ab89ae0d42c54c795112a139cbd7975d1b0e3f7286cc04521b1629e29c96ab2421629644a93571eae4af488c8fc7097208d42518e6eb12f0b8416f8ff1312d628e1298659255562261309888b143204cb0655a9a5524bec72595a92bba627e44a84e71f81625e17082df111a625c69c978cb13b222c046984521aa417407b8fa0b137136c421809127a96266409973aa60b3c8c9824dc186f652d46e08372b12f0ec48db80a1203d625627284df29b9624e7839586a03b3a5434a8693203a2252963c42d258e06828a0d0572281624634a93052df5623e4498f331f7a3bfaaabcfc12fde4af4aab4d959b7a355c6ca588d8f2a2252c45c7012d9142c68588d5f215d622605194d6b10f225c42f9028b107052cc4158858f1a5712c41c4a520a562063c39494b0ff402444b53419122175c9a04d939b26391ac0fcff1303d61f677098789b93372444b587baffa3f52aaed05d1aba5572c3cc8931e3e22f48585739ae72225ac3bc2931f4561d626b828b2d5958466568ce52c2161ce1458ee2b0e302241a9586f811207740fa586d86c60d9485d586ba08a48747245869839a4172c33c3bf076e5372c32c3bf076e496ac31c29126fd61863568ef70d4e3842c2fd04b208153b611681c5218d592eb2594ed1c9561761169118a9c7052c26b94e32b6d60ee117983aae0f0fec7258fdd05225c1a930cc19254a4982c2dc5f7108642b2963d371258d616614991c6b0af5c4cb14585585b2224ac25c89305b2612ac29c0551e0961464489045213a412c8155441a88241440938fdcb09f54ec8d68fdcb09b17ec8dc5677acee2242c25c4b729bd61261f2805d27653d8691585291ec1611e0ab8e46b08b06440c790d8b0870fec92d8f2ca1ef13d487b58419b0e0d52bf1c17b07f6126479696a508c25f8ac1fc10f235960f61e0808706a1494604781f6ac8f3bdcb239250b077023c0f95839922e1aeac1bd045245560d614584289fb739347ed9646ad6f1c04b5b4db59f42417402a8db4b0673a5486658198f2a60626aed05d1aba3a42741c76f1d0560c68208927213960be127814b260e238c0cc57c5af8a1faabb3d767305b238c862582b811e60a61bf8354b043608444b5827ab3a17ec2fb8fe5111d5f2644984bb00ba5f24a83582587de0f7439b55d58f1a57527fecffd111d4f9e44885f727ce4d02c11c8970e2a6086a4889432691607e9d6888eb03b0fac0815519a42e1e54a8c4e9d91260f7474e581b811e59d2943c5d7250d3a8e0518ea2b033204ca6c581789b642b2777d11d1dde43c4049931306a160561f783e10e754d16825826111224d1484e5519aa324442c09c2671cdd367e6cf81f31b4a366c9ad576d9926454464f976ca7bb19fc9ee52bbae324aecac7530f8c024c3ac08ce950d320dbac07cf1320ba3574964514f852a0d4a8d7c895235e392a985c895054a4c2a78ace4b051e3c52b4bd697229d6036bd0965eb0170fbc3b48370b013)) (q (ReplayFast.packedGroup 6 0x59241d48ea32df6550cbdd8eeb0d5e0dac6e282e308923aa27e5c89502b63f7490d8e511f9652b4866829d1fa93f2e90b88931f961fbc2ed85dd208a3c8c80e929d286944d6c4496db04c2028c080805d112644d47f096491b5a3a8cbdd8dc51fa936b66d68d852b4201744498fe101462254c4f815b1fba392c8e4924f24de3efc7928e5b0472051c7238e95295a12e40da90df1dd643e40498ef70e62602ca228dd91142128cb528eb29d533aa481a82e4afdf0984051946904525fbc73e88951d465bec3ca90b921f944d605198190bae4a1c89a8895242e52b42739556a93b225c4489897293a1e5491a97ad23463f3cc4b949d0f2a4a1ca1c888d074a0e6c1d483b105aa0b6c6ab8e472b120b5416d8d571c8e0b1c7e79897293a50e41d2839b075244ac04883a9075e0e6c1d29897287252747e782c705b60b546ab8e4722565abc44681551ca61e5494398a70e6a487cad081412a1a4cb49ea824f09b6105c20984d3099e3f940fe9371106245b4b5292a309d60a646f095d32b76537290fc795250e487c44658a7911a3b04aa48f230bba48ac3f38fe1295a629c868558991160244ac496b7243d56263ca888b0122435444681552b120c0417f96f521a2361c6bc98452da64cb49f285f729d20d52ac4c795250e2234445958706f64754ac48e5f2b555626445824f027e3f949559588a347224c3b788132a861f9ca2687ff0bba3c8c8d195491f263d24445874523e236dcabe4e5f90060504b5256f5911a0c0417f829923924342ad5c5f71ca61e54be285dd1e4647fc051836aa43f56840a08f5723aa5a94209841506a1629e8ea8f56a2571d44729912b0ec6168cc538ec12a92024c791852921e2094c32c921eb14f1d443b185a32a92629c7f6512bad5e22340aa8e532f5a1e5491a912b2b565abc3a88e53111a19a42d086552dea43c429485351e46397ca568e531e46195444681550f2a3dbcabb8fa5286a3a543d9974b111a08cc6f09869220d5d2eba596069cbf195472f81550f2a4a1c3f387ef100605040cf819b275a072c0e481c5039a4d5c88385512506094491482331d2a42dcb03958704c6379445081cb269e0e0c8e455abab561e5489596af111a52b4bbc93bf25a61d447298d4f0bba48ac2c490409a9f3c8caa48d4f0b1a55dc8208fa5286a1f6435b87b30aea3bcc41855ab8fce1fbc2ee87ff2a9e3c8c7b488a3214a42a441b8e3709b648c47ab91012c0e475474a8fd51bc2015479b53bf84a604fc32c8fe503fa3f5414c8f072b0d4b4e44694ad2ef25abc3a88e530f2a43c42948f231a9e55dc7d294351d2a1eccba595872c0e08b47834d4f9f561e548fb91ff244e598aba5c4db106144ae3a897ad01265bd43ca888d246a394c049912b027e1d44ba58ef31a9e569c93b8f6f1e461634aa4574b8f2a48d4729809322561d44ba592d30f2a4a1c09f923504a6190c33197c51ed2200c9df8fe7214a1c2c46292312b114b4e93b92d31e463da4418574b8ea2394c3ca92352e96198c7b495aaae971e5493b92d31e465d2abd6c77110223d7ac53c5291e455bd62d096f49a9f136c44682530cc607eca1e88a3045a20dc91891c91c965eacbbc94ad0fdd3bce09f8751104a55242c88ef31d66190c40197c4a2571d443ca85f70cb2569c93b85a30b423c8caa487712282415c9695235901a48d26abd4390762355a6dbd1d722813ace77982531d653f3ec4b949d0f2a50e444683b102ee568c3f38813112649fc6abc0a1203d5276a4e88910bbe223444a84e702b652741d894391aae225c4488fcf111a2254273815b293a0ec41d483af2872355c44b889129aa224c3b78ec1074a0e6c90b87a30f4a05dc6db87a31ca244ac73d888b0a7260da6dbce471b6e49bc6a784630972629cbd68f492a9243b444582532b523e54828984e9f9f4a046a781771c8e02847e791d92ae640c2a4ec897293a354ca1c888d07625ebc72a871d112a056c27394d52a9e224c723876f225644f2bd7c88d112a056c27397af0e921c2c7c994d511255ebe446889502b6139cbd783b1111a50e4448949d1fc2354c9ba83a907360e94abb97c31e461dbc89e888d076250e4448949d1fc2354c9ba957721d6175c9a096c1252143aea1c83b1111a52744488fe11aa64dd4abb9439076244aca4e8d53111a22540ad84e7074a0e6c1d4954f21d64aa490d8e47313e493c6db8db124de444423196a709724a8c9e38358af5f5354449513daa92222abe1c88d112a056c3d285db25024764875905c9a9f36dc6de9110a78f09649e35375912a056c2738df11bde37ccc1b888b29aa553c449876f2256391c90d8db7314e4442a4ed4390762224444a83a5293a4dd46a788972f861dbc72a871d2a92222c895954f1c8d5f0ebe185dd256214e489e8e70af870ebca1c888d11220ea41cd83a5293a4dd46a78895112e5f0c3b78ec12aee5ebc25c84a921d64a047c485db208a09748fb954f1e4639441298e4723e23e546d892b4af5f22341d483a5112a225cabb839b293a1dbc760815b21d6434295ace6f06b15f0e4468891112a056c3d197c3272e175c40095772602476474857c38f1a223490b90950f4a1e8c448876f1d822254273954f2f863e847c498a72aee39ec79191f71ca255241298e4711165c7c95a58a79bde629a9bac3a9074a2234448949d0ede) (ReplayFast.packedGroup 6 0x41eab55cfbd0e8e1cea958c5dd2561592682b9648a48f1c6c92352b58f4a39ec79c9246a78f136cb244db1a3fa36d26cecc7d282d369e6d38d9d2e95614e44681c930a54d061499060a1d70a2cb2a57c3866248c2719c88f0c6e38caaa2c2852a89525644b879529294dd626d9294a27b3edc73d57af8cd2193a6a9d04b22614dee0a1937a9bdb520ca368e751bd9530e96294c2b09f54ccaa95051a95a204ca154fa99122175c7d45829811a60a2b42c9310d714a169428894a7cf1c7438f889124424f9a9b4d62526d22f2ab50d6a12d093e5624e81c5222d4c6e64f9195263556a61c894dc9de72a7474097c115ca56bc9b68ae1267a5a12a53c70b294d603e446889502b612c4bcf809b2e8a603ab56c2892d59401624e908902964012820cfc71af2353e6a397e0a5a7030439b53bf9f82392aab8d5710d7e200c8e54f0f9026225444682a31e1d37960ab8f24a20f3f3c44a5869912e1e1cae253cfa79e224ab13c7972c4d5d2e446905d117a3cda7d2c5d72f8949866ce90c4a09b1c7438f904d0fd15cc6b9888949e5f3cbc44953e58f1a4f927d3cfa71cae4982abbc29d06f60dbaad5c76f2a91397e1e09356ad671c04b5953fd9e724ff29eed43127b957ae17095eaa7cb210cb24584587825f826bccfc730c55bd626d9490ab7739ec44b5407912a0fec25892bd1f82501c77695d380a239ca6f0d4371c953f96b699200a5c3480414e92e0a7ab0b84972532d89aa537290fc4a7096a2282c53d099209d44ae0e2814703493f7e1458fdeab13223c0518ffc9aaf28b4af38a2a9f9f224c1f582a52a0d49ee44986ed24f5468ead194ad2ef1555e446817904c2015c84852cb912a0fec96555ed912a204caf6532f81824cba85cc79510261f9a818c331305559eeb3d9030a06b37cc6f793198f2a204c98c4dd9ab3a42a2b1dc85d292a24a48545369ac4a4da43788bc89be351b47be8c20b11722443ca988a9b5b412cc18588b9d420cc438a93330ea2222cc4585dd012236b43a98ea11c9e4d0c8e3828b303e02447508df31bde37c406093372c7637648259831252137661f0836528015686ace85f7252136b67f0871526661a643b48e710d52204c372521d8baa4872b5dc09b2d75405644b878d2029618e7258fdd30c550d6ad1923323aa223294ec53505e21af280ed4f91d6d3aa63b693a4af7739ec94351578bee19648fb53d38f4639ec29c9836a1c7486c8714dd39b96374c2124f5f90323d7a8c5c76f1d81408e7f0938ead2f12647e357e191163bb4bf08e4aa26b13dc89a506f8a9e569a7afc77b1ebd4cae44684b1265560e6c1c86beabcb056c6ae4d8b9d2a1a64ac356fba3fe50267918896a26b0f7c73f4d4ba22e352c7d04dbd9b7a567494885f7112d36f64468dbd066e4b5c44b91351eee21841b388952812223a89acdbd066e4b5cb6988970fca47c419a8331066644d42eb8a9d1d0245ac44692a715124e24552958515ca45d4ad196fb006e010c8448e47173e362caf293d1140a3b3cb428ae115f641bc8bc96972df622346de8331066e225c96b8335066600dc7238d8b2112568caf287e52da65fa4449981f29a95a5e50c92ef227e5a5c76e93852046607c7e05023a5de0cc419b93d1140a126419a83331c8e4224af28c0319ca30b4bf78f7d17de4a9c5448e4b2f6a2c5cb2f8ba720462f0cafe917b181e3dd48c58c25290646340f08ad727a65b5cc0f960515d65b6444a8c9329aa409c7a9919311262ecca36976d20da455a948c24f252150261fd9408adf7175cad18499260d36f62eb888d2b461264bf791351e0e1f943ef85dd0bb63f2c97d93f70ea60a54b4193069f97136cbba51358bae223469f8d432f655fbe0a381c52d495a3644b936129193a7644b8f391fed4b6e0bd92dab0ab615474e525189ae4942b15cd451a7e0cdc78393f8aa5354a4478962a9c2f43b4877888d209601740be8e90a51b3e5c946888ea4fb49f44484e819d022abc8b493891512239c5585009912e0dd4ac396d32012223ab0bd617111d36d66da888cae9319acba45669acd23e6270cce191c2d579e2d295e6ac071c04b0154cb8bf6532a96cd27125b15e86822963a9d7f3afcbd05795ae8a5e52c06cebf30195e76bce88909d873b0c44951b9a3722242c1bcdef306d441642e91049c7f38fcb46576faede2232bbcd779111948263c49208aea7197cba953dd8f124f72be5c8132f95497692e8892a8435084449573dae7a2242bb8d77111215b2638096c8aee75dcc448551faa3e2242ba3d74711255b96b728fccac4f1c0cb135649912e42b449e90a0b06360c444856db9062225abdac08d2f695f1e12c97c6a61f1c7c9875365a0964d92bbbc80b2eed44ee202913aa2470fbc891545fa8be2242933c2db24cd4c0e31d9302a6c71c3c9b152eb85ba4baaa68c83f29a158563839614a4c3498460b4d33811e502aa4ad495112d62466a18d3f257d3a8e44885f70cb243b2a1cc88f1fe23ff2a4ec28d06f652d2926c71f2499625ec4b888d074a0ea41d8949d014609840808fe100ba225c44894391126139c44a8ea30f2a550ca2687e70bba3c8c98298911a6550e64469897287252741d89889074a5b6c13080a302020174449889711223f84b2483a92fde361489a8fcb1b7a625c44b949d111a0ec41d282610146040402e88931fc2))) (q (q (ReplayFast.packedGroup 6 0x59a2a82c4992a09504ea09888cac37586c44b58f9b1f22232c6dc71531b56206c408896aa5b54b444b5661acc22252785cf0b111d58ae38a962ab0b7616c44b4d839b06222a9bdc1db26f560fec1f888aa8232124a0858a18f0a6282a53d4a7112d6216c428896b24f649c44b513382ee44cab10d62111215afe06396beb21b6434448554baa96225a721c5af1c85506e19f941aa2531c4489458f7b1ee2232af5c0c92bd5376690b8dd89be737ccc1b4e798e9239e47c957c1962e3b3c8b391692f8264ac74995992b9e64d2ca1ca1925de44fa779cb17153a3a0476797c132563a4cacc99352b9e2a7474097c132562c5c779993cab9f2a744468a1925de573ab50c7450e7564e654e8e811da264ac58b8e932b3264e4b509934b2831d447918738b27f0f8494c54438e36510ab6ed1752db964f6acc8e92adbb5b74749593b90021fa2c9ccae526d964de7629166b26b2b9457095aea0cb1e348325933911e2bb47cb98d0b2631e8c822592f82b65352c96c88f15d63894c68592ba2d62b948ba59299e724d22c93c7952759649650c92ef2065648e968923eb243136cb6d531dada64c72b86c3e1205601440bb81792e19647e12990ecb23b05dc0aa8f36ae37204cb29513382ae44ca8a1d1432e354da65d98bbd11264da4b858b9eb237010c771526998fa461ca3a926924f159c63a89670ac43195cb1056bf86765afaa63c88b07aa43d2b37c3e52cdd39ae73594ad111a431447194c6aecf22348258e7d2ecd64661488dd306a54e1e72c96789f3f3e7c449571bae364e1ab37c05d2cdd498607980f124c23bb2c8bd7ef1dd964561bd9402a9ef61d49848e46a06f40dca7b8caeaae349c4ab859138d761ae414a91ea9cff12d473f4f7980a23de2752c05d1d4964466e68426b21f0cc4a4e590d8bae5cf2c16c88d0976056cc83826100ba60b2c85cc03204d5f76445923f2fb9642644b8e7b1e194cbe997888aa8af4a9c446570bae16515cb1256bb845e0dfcb5d52098e3a482276bc29f212557a674f95e8a2932234a6e817b27ad57feb1295ff2b624522a90d8912a423b5ac2cc3d130b1641e446805d09764f12c82c80d1aa1640e25d8e9ab2032244c7fd7291119443e44885d728d544a630091289f4702247d14e3f911e38fc8878f32b1fb0e4c1c794dca1ef135412883bf21ed63ee35590e4a83734ec69c941ab1f301747aa58f782f635246a28d4109625fc2a35d46b112163d644b950d128e56e2c79c2df2949398644a815308c6410a722d54f1c8d523e44a948f26193d0e4308f43215138f640687f50fe139061f080c12c7953ce7838e4b29e60dd2721ce431c8238f4722938d1cc163c631b8233111d63bea5684b12c6d63b644b8705292563ae8a58e46b1d360b4748562d976a224c8bd91812c5a4e1298dd4172635370ea5688131cd63e84857888d1f36370c8e458e786465bb2c72cf231e8d3a6e44983dd1d35638e088803d01dd638614a86b6ae4b2184b9255e382f61264af14fc9ada621847e4561b90aa586ac6fc78d0fd1637644983e52a0d612e449984b05b20f9402e8dc31ed9636e19b837b2b0d6366449829f05ae42bab6ed2932b313b2e32c8ecaa82705eca0951cf9be637bc8e753ab88c2118c77683e11ce64eacb6e58d7b12e507a9bbc76f26ed41de3a88fac9ffb0fbc3b79400a53b0a5494e50019e0e223cb3196d3200134ce7838d331c9562cec59888ca20756fcaac5001911e4004ac388cd1d2a0a648818ffc9b7f0a7c6df9586a36741143f34d518caa198c4514d559aaa3542865d3a1219545fe1f78736a2f745ec8bf95b117813e7e02e84b7215d45667679158b157056cc554e3f8dd61ba471f8f9f23654f16446815b278944b66a48d4322595a16b4290769d5b2a94ac24e159c2a3ab2a96c7872a59437e04390deb1ab210c27388950f0e62d2adfd6d3066e56fa964cd5d25924172c61c8931a8e3524c6154f3853a0a64a7958d394323dfc50258d195f22c3ac67d0b12741444e08d8391222563367b58ed6b197224c5d9906d2d2935466a890aeb1930f6c1bc9586b18f199c32758c5866e56fac49c3313125630e1ee987cb183411485c58bf8cc64e02c5ec5fb215962ee7b488a3106a20cab15c09b2c5562e69c6972aa673204c3f74f65a3925d2aa74c4db29d23d9499c58b78ff61fc2bd7c6512f5d600ec018894b16b5b4c85658b3829e0714ba558b19f765f92c57c3d721c1369602081c9033936866d08da5034158eeb1d88969b0719646c152e9906a4ba2a83c8930542541ac55d8ab1119600e2e2928b912a1f243c290fea56f014c85a5273911a0174784c88d02ae62ae25d8e90a9431da47c653dda7ba3922aaed43d2aba07eaae3d21708fa571a8e7d045239d42ce3fc86630eaa20ec85958ad91262ed4a8e9180b153225c3028f769b1b3f84a568e90ace31cec49d8738b14b1fecbe2547d8bb651f2855c8650cde204485553e5a7ca225aa63d4ad298d3c2e1168f0aaa2b0524a8a51cf90261f9ab32c3dd2cc93cfe2998f3eb0fb224c163987cab675b4ca7457818bae5e02c4ec4a531393f4e783940aad9f5fa485c589da3ba4754783804124654e2e3ce869527155a8e26d97389b071554ad3559780a2565a7d2c8011f49579e79193d09ab322340e492331ab23e22738c88b0a4e39c48788fe12bce) (ReplayFast.packedGroup 6 0x1f9ca268e071e4535fe26b87510cb235fccc992312391664e44b92dd332614cc29a8e0520963f847828f89295a225474793bd25ba126488b53bdb24e51347914e8f9fc2412c96e8f89112a3c14a568f370cb21d446bf889733263814447909102aa3a3ccc985330cb21d446bf904b25ba3f844479091332e225c4498f05094e12d479b8e7d1f12225429a8e05093248c491993bd1c966654ccc95a720de024c77c9393052a4304bf24e8f8f2a3ddca2692311e465becaf38e4b0e82625ccca83ef0b2e3a3cb9b83b3238a41bc72a8f9cb0b7225c3c3985ab33303847ab963fac7e096473759959fc21624c0a8121277135fe1bf83550126412c7f098291aee35fcad38589302a040a96ec17d2a3d4e667c290ff1d2a4e6277ed5a32a3d3d6e2f38f5ab2fb642ccbe57c991260a941f597c8b32f05ec7aa5993a09619647f0951f02fa381c3a89993112e665c32c8efd23aa4b74a5a4efd8cb23bf4cc9951f02fa412c7f08f050ea205f424c8f5706fa0de426b814b06a20a5435b85e1034257d4cca59978bae176c791874107de165c7ab837f06f647547c48f05112a52b43ca99270fde223c40190911ac24ee2ccac251243d664e3a8904b1fc2024c78c8585019e036c2c48e729dfb547c703904b1fc2176c2eb817d052652d48ea989d1f12225444b8f232e7207bc77e52dd8ea20a448f392dd21e5400e9b2964c9fb35b4c7ec9002ac8f1d443fd96469ef3350c6a08eed01823de2cc8c88d007a350c6a08d3f2546472c0bd817d10061fa2cc7c7511e463e4a9f5c81327d5663604994e2a6671c54999598ba42e568c24587e6b313485c23e88030fd1661e40187eaa7d74fac44a594f8f0e653aafec70b10653b664478aed1f2e3b62a7cd4f928ba16bc75b5325adce4c94afe598595ea660e7cb9560a637324c8bd8c0f1efa461c612947529064c6acc0cad732d165fe14982f4b2fb3ad48c7931ab2f70d649fb83531116024c3af865921e5603ec07967ab2f31264bf75977912a12c49655975a1465ce4b699406aba30f043a995d0b2df0eb46164ff3912612bc7f951fb8bb61fa2837c65920dd430e0e48055218561ae5d39836a38305eca1b50bd911e3b8485e9334ad3b0f84b4e501f813e407a999c7512665368e5d49038aabf0cd4aaf4da99b52368a8fcd1f9112d54de2589536a433222c90c91c0b2e712649b85459a2165d9c88651f582f612748fa56439806590aa8ed51d28b15d0e44b87192691453eb8e95b11ac5580632a96009e835374c33839106a9558e15284e707d6558ac0dc22f303565b6b7395fd2b6356c45de4d9d9b3a4c42823d04711fa42d2989d03b1ac136c61f293e8b2b31c845f74e8f81463a3abbec0a1066a5df285ec09b09be08ec85e55d99aca57628e0d1c11c8d4faea56888d04c2056c02898e8b1bb54146bc4d3b8c0a46e269ec8931a7a34ec93f98dcaba70444ae9575389325d4acb8d1c903220a446e88424b2b70a6418a8dcf2b0d35868e48e4b1ac2445a99fc88f0146490c474933e9c275674825909c9c1f383c70991089d9f3b3cafd8a9d22b13c567e18f14b1d363a4446596bb2d60cc4cad88912c72224c1ee8487091e121448084f509ee2234cb8904b27d6656c27b84f5090a123c243996b32e2412c19888912c72224c1ee8091078265644478db11ead4fae9f5839d26260ef4cb688911116197c299904b2c72224c6d88f410126135c8a79742b2db223c335996ca7d72244445865f2c72224c1ee904b27d6223419885d728be3ea4ace922709ae48c4c158e4ab2db61249e74db19b622232cacd04b111a224c448848f090a19accac80c100ba5d3acb8c8910bae65c4448963932da222c1e08091111a0cc444985d7238265cc7f0805500b644c4301860530d639548fd8e47027a135ccb75973b2da222c1e08091111a0cc47d091fd1ead65c644785fb213965be7838354b2db22442eb9772b2d7656c448963911265ca4446595bb2b6175c44852bfab1e4afcb335969ad6a5584b2f99679f2e651a8e3c3c1238d65969539584b2c70f746a18299312536c61bf837b1b6165863b187450e81657e82b8f69215965769539666b2b71e54c9d53cba38e135c14593cb028648fa9dcc26127716566c25888cb2af135ca72595583920714b32595386624beaca8c89321323f3aca7c8410e164f8ab2cd1c92cb247241c1838729b9653644691fd27ad51aea3588909fe70a941f58ff2addb5bb41958fd4af0b5664b1656edadda5e127f9c89321323fcc723594ba2b2599aa35d22128d565266b88d730201651e5759666b28b14cc3a886b8b26b0fbc1f087369f172284a878f8aab9f0cc49ab92311afe392ab6ec88f15da3e5c57a9734b25f64bc44a4ec59d8a57ec54e96eaa8af515cb39516fa2de5b72c9ed1472cd245d4c96993c9ce3412c73858bb8f0e62eabf1d7e3111540cec9b9032abfb2f64afe56d597b25b526b1cbd91ac545ee5eb96d4a95f52bc8bd592ba95e2f0a9c2d38522f560de9c28bc29dbb2c3476e565f961a597a740ce8115c545ae740916aa2d345a45715669a2d22b928a3d16922d54cee99d9146a2a74cec5704ecf9d9e454a8b3cecf22cd3b167629152ae1b5c3444655e9a12657a2c07c0a1301d50d62eb9434a1c723844498e9b02ae49fabeecd3b2fb93d0e7a188969a7334e48714ebf9d7e)) (q (ReplayFast.packedGroup 6 0x3f84c4b962b0e3a1c7ca7791b3239252b47d0595b896e0b641ee8897108617dcc4293e5263a0cdccad962b23923e82789d2a925955c9e83696e6ac1b583444b98850e3e1c747f0999b0bee056cb938f13208a354ab06c897310a1c7438f88953132224abb7d99b11165dbcb069633112e17dcc6a88431fc262143c683372c561c7438f90ad208a354cc5588952fa2424472592f70e7650443a28e3d23ae3da2b06c897310a1c7438f90452b8162ae7f098aaaedf225cbb7889530d2224c38f871d0f0e204c822960caedf666c0ad97271fc25dbab93c8970bee621438e871f2e4e41146a98d8caeeb225c3c686d90a721f9c2ed9774b337666c44788970bee19acc42871d0e3e411489852cd912a0fec95492ccb337223cccd98ef1116225cc2d86d90662222ca3c903eb1df666c447888b31de616ec11889730b6225415283eb108617dcc42878d0e3a1c7ca9990452ab2570404f92eb32a2055ca4758efb336225c36b8fbb0db2225cc42878d0e3a4114c5b5847a9d6611a9f2c8970bee4f92ccdd99b111e608c198888b07820f8444b985b112a03042fb8fe1310a405438e871f2da6411497998ef2fb166a62219552afb34e3cbec585b912e217cc2d576d974e53845cf599b976628148b3888b324a5d7cb34992d162e56649778a19112e223c9538e2328765bccbe094af3046300c616889310865c84a7d8bef1efa3dd454e918520da5b9c6078c25290639d47be8c03176628148b3888b324a5d7cb34992d2b325bcc5f796e7181e3094a418c93112a4a9c44b85f719ca3d4c8c993691512195cb0c53699efa2fbc601888b25de28644478aeb140a5c647698ba926d2642ca36999b2ed940e65cf96e320725b52b21d64328d9562e5f78f7d2b1550463a79410b34f518c89053db8f1a3c8c9ed57d991165d3cbec97e0b34b3ef439b59a3a3b265ec3f359a190265ceab87d4e1173d50c6a18970eb33f381c327599d8c1650baccdd1a9234a5384bc74e23ace62a748aa547985b251e29edd23d27b63e4a993c2e123c14f6e3a287331e8a4f6abecd7d92ad565ee7f094ad31d1640ec818892a7cf3c8c39c4deb912e1e54ae690352d193a3e44b85a30b42657a9c0d779312565f644b85f722121964877570fa93e3922920d3892cd24db4acc957f18062fbc501924122b23decb8799852dce2e9c6078bbd184a5894cbe4e39abfe2fda71acaa532c9600635a9800aa6305f4c18598595da661444759959eba3894b9a4e899d12392a7aed6732db9665e2f985db2e0144266bf85f7112d600635983bd05266004879566fa12659bc72355e3ad7e5e32b91d7192e453a762ed8e9ca6b70b64827510d852a0a4cc1c4e27ac4a5b52c84c5d710021faaacdd625263e566cc8459939b0e3d5a6c1d2a1235d3aeeb799324aa932e9ccb65985ace66612883d6732d694a6e0be90ecae47620cb715657866248c41f0902b1b32595c725592f912a139cc9757bd82b612ecc7457dfa8c65472c84d0252e3162e60be817b21714be638592f8a8bb026408e8102b2db64accb656b9994e32a4b5c945d0f9e62e274ccb1733054d9644b93612f153bf69e195ceacaf573cb2b550d9df2425acccc80f0fee1faa6bfcd7f0e9a3f84ccc950d066e3bf439c83ef075a4d9474c9908aa1b35fca8685970b263a64bef550da5ba35fc3a6904b0cb23f84c0a889731ea56e4a868ec1112a5b4c39392172f7a5e947c455cd90265132cccce072a3d3bf619b8740afbf1d343a087092fbd5ef68258099280241ec08e97bc9aff35fc19b833127a135fe6bf875f1dfa0f041d0839b072e6664ae688970cb25c8c7f0871526661d042cb929b220d57366bf8efd07821d7c1df83a1076e0e6c1cb9999112e1964b918fe12b9a475447181c5039219647f085890cd6165caa4906f21e2223c38e8e050a6a624cc4a8e4921a60dc4729809b01423aec8e455cda536573444a4ebb852e391a94dd04b27664a6c7399365239239748828ebb1b06393277ecefd112d360ea228d829dfb35fc3af8fb120ee4114a8f55ef8e3e57baae6c1c503925734aa955ef912a217c7918ef92bdd66666bf875f209619647f099991dfa3c147c48f37295a225473e944d33260e5c1e083a12e46225c44a904b1fc21e543f38e071e461d042cb929b26ca223c42f8e272219664eccc8fe120963bf47c488951e0a52b46bf875f3326225acccd04b1fc205ec78284851afe666444b86590ebe0f04b9183a107360e5c7f0904b02f63e2444a8f05295a4d6c73e95e3221212641cd95e307420f041cb8fe12096665c449817b1e0a52b49ad8e7d1f121d7c32c90911eba4ccc1d083c1072e3f848258f89112a39f43af86591d2a362cc49834106866224cca8eef0a72663c29a953121813d767ae90fd1c6a38e494d86690b12165caa490e921e2208479986ad27014426447885f1c4e4422cccc8971fc2412cccb8893274a1b341f78d7f0ebe3cd49de93d1093205ec78284a7096a52b49ad8e7d1f12196483b99992122028c74784d11bd64f9c0ce85352ffe4a74cbd4e8fa74a0fbc79a88951cfa3a3c9dc92992da6137c99390fd1c4614a487857239c125c8a8e2c8093289666644a888f10be43f477c8e072a3d44269b291089d1f412c8488e8ea77b1b1439d4e8f8e76028c83d980b1e0e047c737597b9e0e65eacc9c7950e72) (q (ReplayFast.packedGroup 6 0x667c73d935701264c3a772c88b201a010c772903a9b570f0419892a9112a5c7c7ee87e910065fbc95192fb1cbe0a74ad980872eba3efc01b841923954d5eb8f83c106624d5c7ab81c5028e5fbc9c791191f12377425184b91b55667e44a8fcb2d353b4e1298faaad375c7c954991525f647240a3969b271d4a6644a829d08c24332811d023038a051cb4dd7ab25e9590644a997b2f823f8438596410bee5f047f0997b2d3655cab20c88f312e5904c81569b912a1c2cb3f888f312e5904c81567f8bba1c2cb3f969a9e1f0ff4787597baf8265ecbd792990bee1e54bd687e9246a1ffcb50995eaf5f17dcbd756a18ec65a82cbdc5db0bba3c8c94c87950bee5f04bd687370e7248d43b1874f23ae450294cd7c11fc217dc44a92990e3a1c7c822997b0bee5f0494c871d0e3e4114ab9597b911e47640ad997b1da65ef44494ed38a7239ec3f35299af82166439b57c1af823e9494c85f71da635fc32c999f332e3c8a769d7c125323f844458ed31c0a64fa769c88b2f824a6438e871f208a42e44499633111e389450c8a891d8a4a9cac0967315d62bd49778a050e162a747699405185a570463e8f7d18062ed45f799372cd256bcb9a96f3228e45d48bb962d1eea4614a3a8cb9162e5c646729320b27f64fc44792f9066e1e543f394ad2f8a200c42f85f72a026454ae0980d07c20304b7f91c92c9e5004739974f1dda498481d814705161092702c5db0bba3c8a6d6c71d0e3e41146d658eba01a63aaae7d5b32aa55c06ab58d8f2fe15f06be083e10bee4a6438e871f208a5c044458fe1301a500405280c11ce61c2cb60956b327e223c1e08895066e55a439995c12b9e485c4138e7b1c0a5834252880325aa4c047148e0b2e1d58367ee888b0782030482081f11e59573e1f091b332f60544ae784db309d5c3e92c9458b01b412c84e57c18bee4a6438e871f208a5c04be086572c315c066bf9700af832864c9b8a891d8a59a495392990e163df438e871f208a2fbc44a8c2d1972300c4458a052b024bbcb3995af19ca570463e8f53162e5f04acc8a9d301a52bc7ba918528ea4c44a0b9483184a303cb879548a53317dc94c8d7f0cb23dba94cd2992c1a58ac4455299ac1a1e5494c90b9112665f44459633275a223a94cd97d111617742ed960d0f2a3f8494c960d0f2a4eb294cc88f2c664a6444983ef267262c4358873eac1b583495085f71afe19647b7517f8f1a5712778d7d51de14a8644588950bee4a848bf83e1066255a48968e07111603041f088950bee58da703d2a111163f842fb889522fe381c198912d07c255a48e48f8904be099c82580c123a25a249c797ef095237a473780912685571e44a97ef1006571c98092bca25b0a449799375225958de0be81791fc2474cb60904b2ad60404725809f02a240ec90d997b051658dc9bc8fc4a2ff45fc44a8c2d25423df45f78f53143264dc5448ec52cd2222c9778a0522a656bc8a391751fc232e46019299111e2bac7128af52e6a45dc58b943b2eda52bcc95914f32da46146078c252906463467298851b394a86445933124d23f84bba92a09c0f381c2fb8d7f0cb23dbaccdc17d213963c658198f11601380e6a48d472a3937ee6fc8dfb2a1138067008e032a115dbe69f8d412a39381e703888b2c565dbc44a8fe11116381cc9f888f07c203042fb999b2ebe05e40bb8e9f2eea5f1c1e092ed25c23f844458895018217dcc0996d3268e480490b931d207654c4145904b27564dfac09cfe1111605f40bb81791d3e0f8406098131b2a027cb278e1321bd5d7e502888b22ce6494baf8a892b024a9c7f08e07327e2bac4478e252cd263449778a1922a62bd4cca8cb9333652e44458e0701823f841f096ff112a17dc42292952d323f048e4913f254152e61f0888b01820cc49768f7d17de3f84c9f8aeb140a459cc92975f2cd263448a3917522ee4bbc50c8a8922a62bd495388952dfe223c6018c7d153a3b4ca0294af1eea4614a5c8b9f174e55246078c25231e2c5cb8c96e332163ad46729278ac571e547f0993f275a223ab28d4ad2ca14d468259350b0272254060931d207649bcbdb93ab08ba097cc095775912a03042fb88452d324a547e0931d207649bc9d581b3035e4a1298ec3e10182027cb27969d03664af2970c37b25c25f0aa5cc4a500860b9cbf794b927ea23e4aa9595bafde4af4a569986a4d34d6444552a19fc203041f096ff112a17dc42292952d323f048e48f892096474495087491fc25bfc8e48ec123a21b149199689008a4b54bf752a1ad124a84449513f9116129402191169c0f381c2cc87369c0f381cb06c5f70cae5862703c88b1c0e58349988f7d17de28148b3888b324a5d7cb3492ef14322a248a995af2b024a9c672914722ea30b46018cb933362a7489f999522ee2c5c934560da172649cb064e0791163f8470385db2662656cc93888f253258cc1f78893273662c414a9394b2b7666c4458a0522ce6494baf966925de286454491532b5e451c8ba9581254e2a7489f999522ee4cc47be8bef19ca30b46018cb9162e49a69538a89140a222cc0694af1eea49a4aa49359173d58364499633111d5dbe2fb86572c31666eccd817b112e666c0be95c0a867225485183fb2da650caccdcfe13336222cbb7960d32b63f84c9f8897108617dcc42878d27ca4c74bba833707ba) (ReplayFast.packedGroup 6 0x5a1e3d19686a91b0cc49338845112a0a9425d85f72a665234a6a967d2a6a1c3c0a8815724fe5d7490d9045235e522c211991f3321576602e83dd01825bfc1989267112a0a9425d94d52cfa05440ab927f2eba486c8d795d92916108c9d597a5083e06bc0cf4f0d908a225415284bb0bee1c2c7869699252a5dd4a8c9997235d64e6385968e9de3223c7788893324e64963ca90b9239e176c7914ef19de2223c88799249de3649432c8893111e17dc77892170f4a1e343d199390cd654aca6587e10fb644a492f8565104e5f4c8858e1d1d5e17348cd9883201e60e471090e89bbf22547a98c7d1766224c65c8ddeb273223c44999251de23df4544938914323b14b34992d112a1e347a98c7d0f461e9490b92a70cb22ecc2fb8cb918062c5cc9c964d21da5e74acc8a9d209617740be87db0a9e5bacb39943b295e5bcc672920717de5c9c7ba8c0f230a30948c79311282e520c616833107c23c8cab78f8f1e4e55a4892861723aa0dec9008f8900a23f74725937f1cb63bdc88652078cb217dcb26979d200e1c4430b94929de3223cc9288932c8217dc6f98ef10cd654ac2ed998e9de33bc47be8c0317de2ecc449920720da223c7128aeb15124e248a39173173e3b44b34992d22f246047ba9185153a4a9cc928a192dd659cc57a97352afe5b9c6078c251766300c58b943b174e2ef4b1290272b89481e4479925240e19acb2656abad564daa6efd4af2de65c9c7ba8ddea40f224cc928ef11efa300c5f78a89271228647629669325a2c5cacc993d254e2a74b759673287652bc7ba918517665bccb938c0f184a481c44a85f72836225496e8da4ab8b3ad473a85f72b8a5f9ca8f4da5852612941f08331313a36948ee95cf20c1481e2fb8c2d2a3e520c2ed85dd1cea3c8cae2c8951ea632e467295c51b393bc644785f7108a57f442d88551126649491b8893111e53442fb870b1de1506e0f781e7283644ccc755925911e64949038a0522ce2a247679669325a4a9ccb28f7d17de223cc928bb31126300c58b993d2b322a748ac9673287652bcb7997271eea303c8c28c2524d22e7c8368ba7177a58948138ce51d6a39d444a8f530bee32e498894172ae631f42ee85db0bee65eca0891d727b565eebf49572a9531c44a545965b24a223cb3fc5f72cfe55cac92c88f1c4a2bac5029167228e45cc4458c93112a2ecc4498cb918062864c9292ef32ca59a4c96997b173e41b48bc91812d8e2fbc7be8f75230a588454497c1254e05f48a98b172b825664a1d8c7d2afe2e9cb938f53177a303cb128c25204e463c75a9193282e327c658915f1cc63b34b2d915d258232147b991a52f1e2a74b8c57c1ad8e3df46018bb3111e38945758a0522ce451c8b9888b324a2864cb29669325a65ec5cf9179112641b48c08bef1eea46149778a8922a62bd4b9a957f2dce303c6128b1728762e9c5de9625204e3ad473a92a71926225465c8f5323265f0463e9417193e32c48af8e631d9a596c8ae92c1190a3dcc8d2978f153a5c62b80c5f710861e346c7903f2a6640b4a7957c191165f0406083e12c7a0cc444a85f710861e34a9992f3049e5c02be0d6c71efa300c5d9888f1c4a2bac5029167228e45cc445992514326594b34992d32f62e7c8bc889320da46045f78f75230a4bbc544915315ea5cd4abf96e7181e309461694831cea4a9c64988951ea6464c7be8bef112641b45cf8bb315d6223c65c8c03162e50ec5d38bbd2c4a409ca369151193e5b948d491a52f1e2a74b8c56c791165b1c998870b2eeb03041f0963d108a22542fb92952d325dd47e080512f815b1eb10888f11164cc406083e12c7a211444988952c8217dc38592952d323f04ccb8fdd1c963efc72d97ef257a3a5440194ad251e5b1c775949f1ded665e06085f72e3e574c129904b21dd5c2e5d48bbd2e155f060da92bd1c9565eeb1093591115429e32890a69aff37ecb1456418bee59046bf865921dd4c6e19883e12aa55a56b4a931aac8359042eb973cac8359043ca997b11165f047f085f7332e36ac44983dd1da605f40bb991f0fce52b49e0989720a242bc14f903b247e021c86799a3029e397a9e0d749111d3b4ecbd8dab1126222cccb96410f2a3f842fb965132f6665cbe096410bee223c3ca885f11160f0419892a92a02645476992a32fde541444785db0bba3c8cc93565187820cc4954965104a639149ab814f038a4f02b28c33107824aa4b8f965126ad391645a8259049a0f741989779097e12ac73793432b0e036417d90c2aca3053c0e297ef2ca243429abd9631c9536aeb2087952f8214e4409944d2a8648d43ff8db79ebe1e542fb8f231f261d146db5997ac8217dcc7a5641ac82175cb9e5641912a65ec44597c10bee59041989997325e224c29c8dab2f82665cc9788930a722254273888b2c8265ec1e0833125523f842fb817d26ae485c73d989f1ca247247c4904b23a25c7c95192331fba446401b926f03fe39129abc17d332e5904cbd888b049e2254273888b07820cc49548fe12e3e4d5c7ee80872d36408c951829d313e5d7420c8413209136aec8f8dab32b6485c73d8e5120760a2cc4b91deb2b722540ad99a29b570f0419892a91b56485cc4f995b2545646e44583c1201a646accbd7c10bee223cab997c1111e222ccbd964107820cc444a8fe10bee176c0be85dd1da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df4cbd85f7180630b474197e9272257445f795c1323e0cdc954936d112a139c0ad9299313e485c940536dab8e5d249b68b1722f2566454e9159330a33946ef55c7ab8e4a8aa7ed4fd0bae5cf2a7ec5f729fa63ec7728ea327513b96cbd85f71d463b929d4c3bd1116010cc8f80c127513b9644a888b323e3b94471900d2b8648fcabb4ee59116647c0218ee5018a422c0bb991a9dcb222c0218ee5246555de8e488e3112a139c0ad95772531422e252819ca1f31f8487c534d912a139c1b780a12eb955de198889509ce47240d6989f2aee0ffc050934d24355fb694c97ecb1f75904cbd97b50bb6177444a84e702b6224c3b78f230e8263ec355908b295a60cc90854fda9fa5ed444997e9332953f69ac888ab32b17dca8f57b5af6a17dc32b9618af6b5ed444a997b332a19642fb90ed0662028c1f0912523aa139ca7e826102b605f47c4905d00a212e42548441086e4c6c0a39119046a39bc26884a31b1e10b2bdad9950bee5ed438e871f208a547abdad3d133294ec6130888b2ba6028c72593b1249e5ed411b823b07da4bfaccac88b32f62254273999506626174b9b5995a9c26654ae08f7d18064d745f78a19326e451c5448ec52cd245d495395812ce656bc5cf9179140a222ccbd8c2d153a2c5cca19599330633946ef5995911665ec0518261112a139c0be999506620f847bc80c129fa5cdca4b9125205a5c041be84b9095211047e384a32d89665644994e120da2e7c9ae8bb31efa300c5f78a19326e451c5448ec52cd245d495395812ce656bc8bc91811eea46144458a05153a650ccca957f2dce303c6128c2d32f632e474c8ba7177a58948138ce51bd9493e44595d32fc14d76385888b32f64d74998577582fa1f9ac19c90b30654d76060889504c24eac05183e126ba139c0ad96992eea627c9278f25322e5a7425c84a3223208e4b62597bac4265ea6f2c89507fe3792b2bd6571e0965ee447997b0bee3bc43ca951f0bb6177479193acade349fcb785657b0ce595a778d97b1de2223cb7f83dd112a17dc96e97d70f464b4402e86590bee43bcbce905b249a424c80157d7912a0cc42fb92dd2a3e176c2ee97d71e4648e2b7fd97b0bee547c2ed85dd2bcd5f5e25d805d07d655a497991c92fad65ee447997b0f2a17dc91a96ff2f5a55cc7d597d50bb6177432d8f2322821d143b18740adff223ccbd888b1de25bfc02e99271c0a64fab7fca89271228147679669325a2c5cacc993d185a223ccbd92f91efa2fbc3ca888b254e2bac65c8c03153a48d48ac9673287652bc7ba91852dfe2864977976d2e3265b46078c25290639d47e6888f32f61e5491a96ff162e3ebcc9299269f5f223ccbd92f91efa300c5f78a89271228147679669325a5664c9e92a70f2a222c7788a9d22b259cca1d94af1eea46145da96f3264a303c6128c2d290639d415284bb0bee217ca819501322a2bac50c805d2f920fac9779569173e5c6498f902728da45447d791a9234a58a4bb78e011bf65fc492c817d28b2629471198dc9f5f32e46728fae9f9b32447e68795246a17dc99c99250ffe4f8c41c97d533493f365da931f204e51b48a88c9f23323f348d491a529c22e7cb14976f1bf64064658915f1cc63b34b2d915d195a326c6428c7d28fa533c2ee98a4adff1e542fb97ad2ae63eacbea96a10bb6177432d8f232281388e052844506d565ee447997b0cd6388c44596ff07820cc47789267112a12ec2fb92d125525a1c2fb8ef132f6223c4458e2306620f7444a82a52ae63eac2ed85dd02fa094c791971f24724024783815129a965eeb7f8f7d18062a249c48a051d9e2c5cc9e997b2cd264b4acc962d17de3dd48c28e23176a225444592a71de2223cac08fcf2f9259cc5cf943b2afe2e9c9928bbd181e309467280c100ba0f7444a8cb918063d4caec96d309c2137480a8c7d231e4c44a0b8eb5204e0ebcb1297c728b65154b1a56ff911e59fc711888b1de201741ee80c12dfe3c32711d97b176a2a249c48a051d9e59a4c968b172b322254be48b9f2afe64f4b168c2d254e223c2fb8cb918063d4c71195731f56176c2ee8a9d0ca2196c99896a11e4645645f7917f0e6e59cc7ba8c7d0ee250ec6729055174e4e0cb4a4e23912a65ec5da8a89271228147679669325a2c5cacc97c9173e55fc778888b25de64f4b168c2d254e223c6018a191c4650ec5d3914f26622fbc7be9325230a303c61294831cea22547a98cb919ca616c6ce5545aa8a391aa54c33721415a1e90b9687257a5d248e88e512546391c2308de4b2f73bc444a997b25a2222c93384bb111e17dc02e80c1295219acc9c92172d0e4af4ba491d11ca25aa4723949901fe3c22c9cc88f1de2222ccbd9939295219ac02e83c1066217dcab985db0bba05f48e8999ea953223c778888b32f664e45f78ce525de3df444a8f5315124e245028ecf2cd264b458b9599327a4a9c5758cb918062864aec8e232da650ec80a94af2eda31f47ba996d230a303c612918f2622505c75a90272952485c54e9722a95317dca9992390e3e1c74822860d21d964e6c9c94a92d0e5232c9cc89506620f74ab48f0cb2f73df444a8f5315124e245028ecf2cd264b458b9599327a4a9c44785f71972300c616997b327256045f79673287652bcbb68f7532da46146078c25290639d46729311282e31f4c4297e72b81) (ReplayFast.packedGroup 6 0x45ee8bd95b12da961166a38d451a7e222c06098449bff28b42d88a2aab372bac447931f2c4a566cb8c8dff334d423e05183e1211d4c5698a8896b2f717cc2ed951ea03f031c80f4ea3953a4562ca0cbb311265bccb9353f981360dfc9fc53158bee4c5432c994102fa43b2ca0d9411d464c52ca0d94132f64c548ab914106625ed41ee85f70bb61774c5993812cc622543ca96fab2834504bda997b1a826504b28938131196506ca08a0322ce175c7689669254e2a7454491592ce656bccbd97b51a8245049c088950f2a451c8ba931522ae072402a8f3702aa3244bbc91a30bba176c72b83310cb23df485c8bb50bee32e46018f232df61d44b298c7d0fde3f2c67298f5324e2fbcc008f5d173e45dcb168f75230a464458b9240a32346447525141a62a17dc8a0951eaca35de4a5687e6a2834c542ed85dd2bcd650698a86592f6a65ec2fb929b23ee62ccca09381112a1e548a085f7262a1964bda997b2536175c8fb98b332824e0444a85dd0bb659429c0c3dd09760a949c059418bee4c54cbd97b52c666504a9597af0cde47643ca94d10fce5a84406995ea3b35ed4c97997ab2834c542ed85dd328145063f394ad2ef245048ec98b2a2830f04198966526ae5b4c7ff92a8a62b4c543ca888b2f6a45043f394ad32f6649493383c1066217dcb19991f2172625c6a993651f4a4aa4b67817723fe4d5c0a78e6aad9f5c7cc599356a3ff222c1e083dd007a42c414f8ee2b24b5ed4cbd888b2c664c54bd691412f5e1e542fb87e92d421ffc3fa995ea62b5ed4c97997aa283222c8a093150bba176c2eb817d2ca31e541e083312f6a65ecb1985f71e465eb4b7d923532aa6584c7a973909b6415cbe196512552194445e91f71b694c56bda992f32f545062ee85db2f6a65ec44596330bee3c8cb5087370e721dc43a7992f0f2a48d48eb9140b0333b848618e4aa6cb1e543f3880d0bee2114afe870b2f5e58bc3f487630ffe3da2c61c299318542e6cbd90b926ca455cbda86590bee4a6cc0c8795262a64948ff50b9b0321e548e19819217217dccbd97b530321e549b296cf111637ac1e0833102fa3914cbd904b111660649b296cf078237ac19897b50bee05f48e895cb25525fbcb8f93569c8b62cc98a95b330524d5c722971ea62b62ccb67966500aa028c98a5365b0321e54bda997b0bee58cc9b2805d07d60984051888b0cb25884876817d316636dc98a84df09ca56ccb2b83052672624a6dbd97b2f6a58cc44586590bee43b42ee85db2bcd4c5698a9955060a3c126f5cdeb30314d962fb96331116196487685db0bba4d92c0cd7b5325e65eabdac8932f6a60642fb8db725ba53f46db865911265ed440987952c8217dcaa198611ebe48dc3ff8e8f20de630434a8eeb0d4e5e62c08d81111256186cbd85f72f6a1e544498813289a40d4b208db70cb253f4aa180a32bce0f84198826126725bec4498eff2f7e37147258e5b30c14ce6ae581c92ffe535cacb819f018e03240a0906f1c8e3954c6054fd91265ed4aa18803206a204ca268db70f2a65ecb2085f72fde53f499c83c1246e1ffcc5a84db1072654cb8f80d531123d7c8eb90571e665cf2c5ac5f70f2a224c19888032fde62d4cc79736b0236044bb54db7af6a224cc5c85f732f65ed444988130f2a513481a96fb11265ed42fb964132f61e54409888b26720cc481a944d246e550c3ff95cb2fde36dcb9b53399126204c3ca90b9239e649499c85db2df6028c77f86a70e713bfe77f8eeb07de4ebaa7ed7b51bd6224ab9ec7671dfd5ed6bda85d72e795ed644997b529fa3d34cbd889509ce5fb469f8d4526355fb6cbd94fd2f6a455c2fb8659253659046f98893112a139c0ad97ed295a58fcbda94fd2c8237cc44985db331d58fe3f387a5331d53f644997b5111653f419883c12c7e462c954563fb2f658fcae09299112a17dc445991f29fa0f04ae3817902ee3c3ca56998b26f23f1c725803d1dc6625ca524f0f911658fc2fb991f32f64a64ae3817702f253f41e0889509ce056c7879217250a43248f28ee29e1f224c445963f0bee647ccbd92992b8e05dc44a94fd0fce3c3c90c5299912a139c0ad9299313e52b490b87e6ac7f222ca7e8331112a65ecb2085db0bba58fc04d837f2a8e449474a83ef21f20f04198968d255158fecbd889502b6139c0be94fd11265ed4b20963f32f622540ad84e7111605f4a7e85dd0bb60cc42fb904b208652b40d5923b11b2512490b8e7b313e47dc8e88e512e3e4a8c9198fdd22323b2c93781ff2426391a91dc88b2d4a5fbc91d837b313e0a4490b84192d1a4fda91dc88b2546094c8fb504384c60974825817d0bba176c44583c106622254273815b0bee4a648e48fa12086128c24f923b28823c9420a841327ee485cb46504391165fbc8e892a2ac7f5fb4a56963f2892485c821817d112a056c27397ed295a224cb1f9449242e627c8e48f89094612a425c888b07820cc46ac804d049a39bca20934d1d2a1dbc87c50439fba410c74a876f21f158fe44a815b09ce5fb425484b9295a222c44997ef2c7e350c14e956527e958fe44597ef078222548e48e4b25463e24b52803d1ab6013412c824d2c7e0504bee94411abe391aab2d8930dde55926afd21b24dd51067ee944124b6357cc5754fd95124e248a38a051d9e59a48ba888b254e224ca7e8b9f2f6a)) (q (ReplayFast.packedGroup 6 0x4c54c7a9869334259fcc4b931522ae225c2fb94f7112a63d479a876f29624d5c9548f5f02f665e48eb8dbd10261e543f8991f1e0238f43ff971f2546623c72f92fb1fc214e40438fcb264e42247299544a6af4aa40bd9979096e4d5c9c8977925f6392c26684d10532636cc6483e9060e53747d059a1a62a455c44b967f29ee2254c7a889326ae61a62fb91d72f5a36f4b50879521da3c0471e865b11454d5e0bd997907820cc495497d126ad3cd63a983c11e6963d62fb98f4a9ef53dcb108896a9ef225444b94f72cfe455cb198893241261a438f99a0a9ef4c548ab967f261305ec984913b012261d4a7b955f28323f8ab3fc8972c4259fab74cb9f11262ecc83696e8acff455c9ac888f262a225c8ab967f24464cc4c96522399ca488c7be8c03162e4a9c5448a191d8a225c2fb967f267e59cca1d93892cd256bcacc8b9f17de55246078c25111e3894575914722e6460ca578ba7306e453cad88c2d290639d4a5f884322ae4bbcadc995319264c540bd924f09621e349ea9533295228149798a9d31ee5c64b71902728da454464f91992f0e46a48d2978f054a0fac02e9559309e49d412780f92ad54f5632c875120ee3ec4bce57b79e0e5edaa5fcb9f162e4a9c5448a191d8a225c2fb967f267e59cca1d93892cd256bcacc888f1c4a2bac8a39173230652bc5d39837229e56c48ab92ef185a654c6499315249e300c63e8f5328ea488c5f78dbd1efa5524a8f8c0f140a3094a418ce5297e51b481396d9153a5c62911d67f2662225ab3fd67f0662455c1e095b9249e488c9ea88971086455c98a817b0bee12043c698f72a664c6cb2e96caa7ab4c548ab83310782488c16f80c127aa05ec44b85f732f236f4a8f97e302825f72865ce4b053a432ab3fc88f112e59fc98a924f22ae225c2fb9953108a0f84060963d0e1665d2adcd315111e225c2fb91572b7219ac898992d0bee211438592acb25b17dc3358dbd2261542e04f9558ab7356e49ac9156b2eb05eccbc83fb252a4ab4cba93bf2096542cb8f55b9ab723df46018b17254e2a2450c8ec5112e17dc99f967328764e24b34992d2b322e7c5f79549181e3094c9e9385174e64ac8a795b1249e654ccbd8c2d290639d498a848d22ae4b94243847f19ca324c0bd8f531b7a52948c9951f2f2e210c3c6953329522a749799369322e01741f598471fe95e5e44b85f7262a455cadc8dbd2a3e28149278f531efa300c58b92a715122864762933f2ce650ec9c49669325a56645cf8bef2a92303c612993d270a2e9cc95914f2b62654ccbd8c2d290639d49778ce51926223c5758c7d297e51b481396d9153a5c62cbdc3ab074e55a41cf9157262a1234972847f112e05ec2589979294a65ecbee815702825e5c96557dd9c8e021cbee81111cbd56e698a88970bee493c38583fb2b725b4c3a4995302f6455c39c8e41332e65e49df5953912e493c98a99530bee223c42f92f90f2a540c8ab9501322a5b34853817b096263cc1e082e123ce669c9eb5953912e17dc44799530cd64c548ab92f91b7a44c2ca9d2f9262a225c8ab817b32f2654c44783b32b2e649c6d695d2b2a7225c97c888f10be17dc3ca9503214d4be644b92f9111d493e927888f112e17dcca9866b22624c546de9156a49f225c44792f91129654e44b9621111e2254ca98337324d654eca99157262a05eccbc8895249e429e98a915702f665e424c888f112e5c843ca8dbd1c7a136cc8a99170bee429c26d909d2d8219b4b8f92a320ae3c1c04c93ff20f61d84736524fa2ae225444788970bee4c5406083c12e4236f4a8f99271b5a136ca55924eb2a7223c44b92f91129565e1e0959732a56576ac7979332b950065d398caa4eb3c1493a9400a67f286454e96eaaf070fb4bc151d18bd619ac8e8577faefe4cfacd3c15708961134b3e8e46ab2f136cb90527786620f74be898b32cc539fe2728e7ea2af4c548ab889509620fec95e888b0ea2225c2fb951f32f63ec483b9044b2f717dc32c8f6f2096547c98a817b096265ec9aa85dd1e4648e4815931aa2af225cb10888b112e17dc32c8f6f221237cc8ab888f0146225c2fb888b0ea249dc2a7951f2b2e225c2fb99a71116455c93b854f1df23c0444786591ede442477c888b11261d44a9785f72a3e19647b7997b102653447e590451e465f94b7d8eff27161bac352960b1c3e3bbaacbcfb1208949de4459157111e19643a892771e32569ca978535262a126444b85f70cb23dbc825951f02f6163c05198152b2e560c1b896d332f63c8c96b51579116455c2a7888b112e17dca8f85dd1e8d5fcec3a95e29e8f225c2fb888b1e8e65ec7915157a62a225c24c888b0cb23eac2fb8f6f2212412c0bd99a711261d4493b8f192b4e54bcc0a853522ae5fcc9fd84e7119a1864acb924d2b06362c7a353fba62a225c2fb817b0cb23dbc884866d09321d448ab8fab11266054a97885f20964fec926956f0e3e184cacb97392b0620fc41c83731c7e559a9fdc8970bee3d1ccbd8f22afe7412c44b97bf2fe64fecab791413021362e6c595eea7f7225c7a395ef27f645068ea9116a2af204c44959a7a62a12dc445865902f6225c2fb8f6f2096614c44b85f70cb23dbc825951f32f61e542ee8f23324e42a444796d331665994af351b1980646c2b6ac3ef27fd46c68d8917b181d56c66018f7d2309) (ReplayFast.packedGroup 6 0x40b410390c89db705e46bc8fdd11b20634c1a8ee2a4f752b493d54918bee223c430866b0ad64d24a48910b0c12181c76d85dd256947468e897492e3d4fae046999321a9353e44a93151a9e485c44b87152692223cc168895262a353c44b8715242e4d24447815b11264facb978d4f242e225444993150ed2225c38a9349111e056c13085f72c4250c47e494ad09724bd4cc588032fde392c7508291112e1c54aee93c700ae478479b83af07525f1cc7e4fc9912a353c44b93150e2a224c3b4921727364d24447815b04c2552cb69890b219a63a402b921b010e3f246ba835f1ead4fae13081c900a24faccc58f36b1fb63f4a014d4f9a9e0724797805d112a12ec44b85f72d96196496e56cbac423cbc6a788950976225c2fb93150e2a5b2c96990cf017a3cbc44a84bb112e17dc98a817d207643b4150912728b1433eb8f82532b5a614ab65cf2f1a9e5b2c44a84bb112e433c12983eb0222072402e931527d251dcb4f888f014a568c4308f049a9f3cbc44b85f7112a353cc94951e9a9f613c797805d112a12ec44b85f7262a1c546a780c1017a4b4c1f593ef1d42541ca0c903b02ae385c6c18ec928b1360e2fb93150e2a360c7f2983e9a9f225c98a871527de353aa2cd3151e5e017444a84bb112e17dc38a90a30c0e58cc3949458aa0f12ec14582a12a0e449c6dd92012aa259b26a7cf2f112e17dc98a8715112a613c6a78d832da64804820983e9a9f35146a7583f80ba225425d938f30c5410682088d903160634c1f90691fba021cc1a903a9e5f225c2fb889511263cbc258817b09325f8401e81c900a24eec9db4f2fa62a224c3b488970e2a4e6c2fb889525a63cbc08890d726665b02797c89711265cbc79757e1a62a1c543b4984f25a64e6c2fb972f2d2e1264258931520825f8426d96f51eb25ce2b60c89300a204440e487150ed24b4c9cd953b21aa024cb6090db0e2a2184c3f87a3285e5e7286dc88f04c23e22b60c17d2d815cbe99993149e5f613c44a8893262a1da438a939b25a650c47ee85f71e5e52b425484b92e5e05f4cc390411e5a13442668189030e436ab97c4d7112a4c542fb88931e5e2384a5687150ed250c48209863100651246a49119038a5cbc7289557262a4394cce92e6aaaf223c13095572fd6553c74a82011cc13cbe38a876928623cbc38a8ea102ee05e444a98451fba419cc228fdd20824dfc0c5818d30e53cbe44a8fdd20ce3cbaa18d8450e6d3cbec318d492fe1419eb7a9201111e5b4c83352dda5ba4edabadd1c92eb6392a872c893262a1da487690ef0bb61774ad1904b1f123f840288e4b2fe2396ca5690e51e5e50c477b5941a42e4d22b10d621112d50ce7be946da30e5b7c8c7946cab5f4584ad75195a32a3b32732d2a71d5940ce95390329dbf056c862565ba4d651b68c9948322c25644ad7cecd1962465276ad1932b2245846588ed5232b457c8b14f7398423dca8d5d1ab195d45468a89194abf745446505417a82e46528bacc11184d46266079188a28f451c8ba516ba2d645d28b0cce522c145966729164a2c733948b15081a1023a049c48aa522b257ec56f95af2b3255fcb738c0f184a520ca0b8c9f15ea55845d38bbd2c4a2fdc6058c2128da321464d8cb3207a596c8b5917522f24e147ba918528ea465c7318edf1cca343a738c3ef1ce1576eaed8892ad735ae444550cba1962252b9cd739286565c60cb9970a79723449e557ebae965faaa74d6d329d13c167d08f04aa1b543444b508fa1324a1a89ac4e522696216c42888c9a6f34dc8474e7f84c639fac8ed91d1119661e24c9986af7b5ef444658e7b1ce5bb2cb1cd4932c534ee69d88909a7334d469c5831b0622242c61d8c31125536e38694daacf759ec447577d83ba5df2b00d601112143de24d90f6a6f70ffc9bd4ebb9d766502789c3c106623c4ac1ed267007a5de4771c3c12b4605dcc8f8ee2a78f485c90d93c7067660f2c76c897262a1c14c765699b3121092c76d31531da5a64b698d83912a12ec6c152db893246dc96d527b91261ddc93d98631af2396c401944924ca526cb975585851640eaaabc1472aae118cc1a8e46a06740ccac255dba71e42d4aed92c4b09f4f9498a597f894a65fa9e2c5dd1e7162160bb815727ad50065cf9400a6132a74b7550e791261ddc873506b8cd648b2782d0d11e0a39f4825906aafd74f5c79b94ad2fd54b360a78e6ab06319bcc18515780a23cdab24d2372c9139a63368e68b25317742ed931502fa641c44794431cf664a2a7bc2d505b659baa7cc05b2f79407680e85a929f159fe2538e6ea8971c2ca255517852a10a298ac8970bee4c5432b9618a26b098c89a5315912e4c54a8b967f29ee17dc8ab92cd2cfe53dc27388972612621419b92f30e3a1c7c1308843262a05ec0ad84b10bee1e3482293c531ee40ac9eb951f309e072c07e93b0b10b621498452cdb25e224c3b784b107f64af4273817b02b6462c79a94b1259a4aa412991f725914c2698a967f2612455aa8bd5172c42225aa8bc8972a2e1e1c8ab931531ea52a4c868892a9534c548ab88970bee59fca7b95170f0e210ca549978b21b204c6de98b6aa2f545cc868896aa2f4c548ab93092cfd65e60bd99792a6e0fec0ad84e7054a545c9fc8fdd2546472402a9690aa6f0fec273829d08c254daa7bc897321a225ca7b889522ae))) (q (q (ReplayFast.packedGroup 6 0x2e7c8c194af20fe0fac44a87950296217c02e8c9118fa135c3a895c9324e540c7bb871f0e3a5e7482282530cc64d1484e9505239619b4c0e902102f605dc65c91b3295a5d9cb2d888b0a6a59e49ef901d2ffe3fb40518e0eacb7596c61683b121260a7ca6f502184a6472c6a6888b28de4dc48e490211d7264649188d6f0742032ac0ed39d01326072789c29f20755796a3793b6a4c71d447d8907724c559ae44a90512cd661e29ddcfd503d66462863c475218d3e6650c8a03111650146ff8f98a3a30a4c1de9883244a42229f5d169228d54269ef8f7b287a094cb95546f84a6197c0d0511389ae094c32f9112a7f308bc04793f92c0e6332cbfc31d32fd3e9e5f78c7d286632a43e984751f4e461ca3a96df98fa5b7c8d3948328de5644a22cc85232b465c9619194ad032e9c9358bbd29065894b4095aea2f7286456b8b9f174e2ef481c917b2dae4e6cb128a2d1456396ca2295089c03286470056bdaede5af29cdcb9f174e2ef4bef5071877a4892a5bc29501261c941a94f31aefa50a28f6d005211247b4acf5387a70e3cc2befd7df2dc5380695d8e00aaf7094cabd57dfac4a5f7c8a14e0195ae280c44596292c46380472d94b720e1615ec2b91a4aa97300c5fb91b12a9553d6a7a91aaac3b20dcb0e562395ae58a4701976f2a3a3a5eb028e96a64b5b9c9928e032ede5814ab053f591223d24bb8597f808265faad7d18728de51d4ad74e97a8c63a5a95bca192ac62bac95d52c5854a55a496292b727e93f5eaac82991fad478e26b91e2a6471dc4cb08d50ad4b2b5c80c8f7b31225a9283fd71d229e41fc9915129a252588a95dcad714064564b3392bb1115659eb9a99671db95c2eb858bf6a4b70fec0a592892f224e74124925ab19b5b4c7ff525b84a2046c92d549198fa2254648901929213e1641e960aa48f1544923554b9816552a7e8c8951fa23e12863c22d218d378e6428de2ab5f3214ad74dff9bfe6332c91cc7d32453cc665393df082260f61179250a5774aec6fe983c9e8739ec7a15611996258428a8d59122a15926a979815224938be3c393ac9bc7324c8cb8c9b196645947668de322c55ebe9a9914cad4b599c946958eabf7321cafd55afabf645468a895aea9cf409499d54739ea651ca9bed37d29cd40de6428f7d206d444ec379004a44b0cec7d154e7a1ee126481794e730ea052c26b96bf244a391caf597911faa025c047983b0492444cc215923a30e648a9e3cf6b2c095b968cb96e4b07b2b5cac798cd2285648e8c796f92f15475eac891d6a19b1e5479190a8a3af32c46429491993658426d8cd69208d5846a0b9610ac43588444858d39d8a634c76758eda2b2634cb75565b98063df4b2d56c9a2ce634cc9b578b9926225463e8f531da95ace1489394a9130ffc25d921b24fe5222969c091255558f61f0963cae175c2ca00563b912e1c543ca963aacb74614b2d554badf2463c76a5195a2c24652971d1631d9942064498d3d2cdd421eac88cb122be461ca379475190a454464d9086a06f40dc840541d80aa507485a56b79972457a95fc7e50fc643f2c02cbef28de601460b8c19254a46941ca92bf2f1d596ea3a965aac434c54b1096b725c64c54aa59620a5c74b8c96980c107ca58f2969d621262a224c3b492e30e024b4cb59963ca5c74c54b108701112e4b8cbc5888f2d9263b46d89330ad93588498a96c91125552e380968e9e2b129478a56b3ac424c54449876907c25aca6d8c0c11b6149ee44b85f71eed353e25d938eac43588498a88970bee3ddab10d621262a22546a7927b242e0fec48583ff07fa225c38a85f72142552ca48883f2da6056c8eb84bb219a50b4b57996105364bf49339923307a392c8e493c7028e1054b52817d33165ebc71787e8a3af4c546a7889524f6225c1fd92170bee224c8eb96489c5f38bc7985649912e1c54aa5885932c2592293dd27b212a4e6ac91d9231dce4faa9cdcd4f262a225c38a9490a4f7353c44a9621112e17dc93d84b102f612649cd803d039247449dd888f23ee57929cdd315112a49ec2588d4f112e1c5444993912736056c789539b9a9e225c98a8715292149ee98a8893112e4ccc93d803d262a353c44b871511263e4c9c8876b273617dc8eb8d5d02fa05e40bb929b1dc6647cc188ee70cb648044298e2d31460ec48ed87451d2a3cc440790e8b1470244c51591f912e17dc6a791d724f6072401e8895262a1c54a48815b11263e4c9c8876b273605f40bc81771dc660c4c8f8d531dce395414583510126491ca9d83b123b61d1493e8e952c9243143d28fe12f421aa48734d5dac42353c44b927b112a4c5438a949102b6224c9c8876b273617dcb8f8253049a09648fb8d5d1ab612a425c809121aa0eb47378f56aa7754ec93e94d2a4f74c546a788970e2a52444498f9327221dac9cd85f7112a58848eb927b07660eb4be3874f0e8a4aa4266920109ce21644298f311e661fd440790e90fd63a5404895a3224e3efc7ab84b91fba56a4b5352a99126353c44b93150e2a4e4493d83ad0ed64e6c954984f1a9e225c98a871511264e44a4885f7112a3b6c864527b89ae4c546a788970e2a224c9c88331262a353c44b87152922224c9c8876b273617dc44a984f24f605f4c8f8edb011a664c8d6527ba7d649ec81650c9912a4c5493d902d912a056cc318fdd2232) (ReplayFast.packedGroup 6 0x463c44a90872aaa4f7cb3c96e51bf25dbc8d496a52c613cfe79f888a9cbb397444b4feda5be3fb4abd911ca48f17748228f49248d3a762fd866b213a177474e4e5d91165abcbef4ec3976a597c9578ec29bff135c047837f06620d4abefd7df112d4f1e8b38ad722d24a4cc6893c7206545368a68f7d1ee53e66b338f989dbb197c2eb945e9d8b2b5c50c8ec515be2bac57a888f1406459c8b4929311165cd476e8dff2675539e56b8a191d8a2b7c57a8a0329ce5584b2f8e5d2c0a3dac99d4f2b95ae5ad4cb354e79d8a2b7c501888b15ea5584b2f98f129cd5f7e446889300ba225444597df111e0984795917b112246cc16383e524623a949dc80c930fa224c4478ea507ca01749dc98c3066209848488ee11a7e361cac4958702aa3b5a770c88f04c2489c449805d058e1e547709051297561f6c3e8ff10512595414f8dbf1e3e5f2cbba95bcb0fb12940a5889307ca017444793b904c2593cc6182c7112a1e54913987d1a7e42fc08c8ffb1fb2562427284d31cfa42f4b35587db186224cc3e8f131ac15dd63ca97753165371e7258dc7273d4b36ace8ff6a12356747d45231a3665f7c4478f2b077a225444983e5058e45ec448888d246265fc0a584d7052612942129883112a2174130889300ba1c546ec8ffb2122371c966998aa3675f7c445917b112a1e54795888d111e0984449805d0526135c8d982cb058a0faca0f8ff102963fecb3880a32772489c25293d124c60ba419b8dc11f464c4a8d9c4d71e565f7c8bd8891111a223c44a888b0f2a0984449805d27a24cc43a88fb1066e1c7c8d994ad1cd65d1c0a792029b8f224c7708e4b1b8e61e28bdcf2b2fbe223c446889300ba222c25b913b22f60f948a598d92cdd45ee44983eb1122224c25b82c9111e098402e8f6d299a0c74c0e87510bba176c9f34f2b911a5f7c447889300ba2254795817902f605f40bb87950fce52b48bd83e52cde53dc14f90aea2f7224c501916715ae45a4bef993327d62e7c8bc888d1e562c5cacc9385176a55fc4478f9715da2864448889502f62a7471a8adf15ea558483f826102fa1e543f38e6b029e32e49538c2d1f4a4cc4544915922f64e6c76c962328653cae44688912fbe223c44a8f2b2b3648c48c3870b11260f9444a826100ba5afcc8e84d707ca1e540a593b3307a0eb4ace8f7727f16476848927f02aa647474891c90522456a8c3c89307ca098402e84d73082625c848559b976a2e7cbef8a0322ce2b5c8b49933111a28644498891112a223c7958a9d1c6a2b7cb6e957f27d645e49c28aed15ea32e43ca92a70296098402e888b185a4e949988fa507de2fbca368a891efa4ee47ba9159162e4f0c76c8e99264a566c8c3543397f2324444a8bb5112631f4501888b17de50cc6538ca91f4e1f443e98c032c865c4c8129036b0834ecc04b808f075a0e84c208102a123135c130889300ba424444a87950296370c3f788031e6e0a442128dc71ba261e279bc89300ba358472591c90206597479b8f1f1cfa3a5479e52318f2a4a1a795c88d1126098402e888b096e126489d8f2b07ca0b64c258f9b2462224c25b826100ba175cbe8981ca463597474493b331b2424a795c4991126223425b814b04c2017444593a51e561d441f78fb127a241dc9dc904527866074959c29931b560760a58fd51d125214c1e959d21d9461e5fb91869e573cac04994e3032a3d526d3cd3728515f7e44a888b111a2244bef8795094a224c2fd814b00ba0fac6d3817b02fa238c7d49461303a06626d3c88d112a2244bef888b2b9217ec3ca885f2a065c8426d8da6b03b60743f34da7894a224c0a5805d1b4e412c9e49229237a3f9c95992029b4f224c252814b0526109402e8da71f5246f49018d3305d248c2c0ed4ad05de0bb47cd520391260fac9018d32afbf2254448888d2fbe05ecae48bef1406459c56b93eb173e2c5c8c191691432224c54e8e35252656649c28f75176a55fc56f888b02fa4d143ca87e71cd632e4c0e85fb254e01746488c7d07d63ea40808a890436456457596b532d24aec7009325174e5b645fc91a722ea511444888950bf63ddaa22cc032b623df4b7b91a5231e56447b99444afbf223444888950bf6217cbef93450bba176c86657df9126223444883eb173e280c8b38ad727d645a450c889511166074bef8a9d1c6a4a4c8bc8adf19725c8426d95c917de17ec42f87952a06649c953814b00ba32445da8c7d020a4eccbe2974d18063a947be8aeb15ea2c5c7d4959915124f0c9c2957f22b24aec70096791eea4c94cb48ba92db22fe48d391a5230a49acb7c8f73231e4542ba6c7950296224cb3887190e3641143f394ad1cd63664c298e4b2e9a5334c8c842705aa0b6c0448d92af8b2234c0e8891112a222cbef992710065f142ee85db1e455f7eb9084db0932224c2fd814b00ba0facbef904b268a43bc91485dd0bb651bc6bb95e730964722befc89300ba4ecc24c8893096e01747aa93cf23921224ba684269aef4e746bb8108ab372ed45cf8ba7177a2a744498a031116566c84897de9ba7374c1488358a8db1d44a828fb120ee41128c3cc7d230e51d4648889528da5b7c6bf90189ff73feca2881029aef35ec6bb81f2b03b280c448888b153a2ed44498b1722ce2b5c8b485fb1f523b449499599111a4a9c56f8a8922b265a4b79917b27d6)) (q (ReplayFast.packedGroup 6 0x2242a16ce5d173e5f7c6488895176a224c4468a0322ce2b5c9f5916911162fbc26b814b254e2244a16996b15123b3c56f929322f24f7c65c8a9d22b23cacb5a962d1eea5d5458b8e9921d63b6498f96bd073e0eacc1556bd97de2fdc5d3957f18fa5abc60195b123623df4605918f2df256448cb919522c232147668f7322c646948af96bd2c5143ae2fd866b237e3a74875999b307652f4cb1820904163d92be6c22b2f995d5644a88912fbe223c2fd866b10be42742ee85db21994f7ea1688951cba65ac23f8487111a123c27b90f711165f7c448889306624f7c44797552276123c246847f096e0ecc79894810326352a9efc14b09ae109c14891bf1f560684963808f1e820914a424ec38662135cc1597c31c9550b644597df112222349538bef1cba2e7c6488895176a224c63e8a0322ce2b5c9f59169185a50b43a88c031f623df43ca8f631e9e51b454490771e763b3c8228adf252645e458b922f2b322bb4b16957f15ea3dd4992918524d651d4a4195911d8648bc447814b09ae224c25b8487091a123cbaa842727be094c9dd97b90522617c85b9251303a069c6da4ec399722a748ac96671d8655546429194aeab44ec26b814b1fbe05ec24c8893096e61bc0d0819b30765e3484c99712ea9397644b888d112a3974b17888b2fbe224c998959d2c023ea43ca8f6903b60774c668fff10ba6554cb04f699122572444759618f2a3ffc385979b32c220f47b49235096e12640bd8d4b285158be72e962f03ba076c5f78a0322ce2b5c9f58b9f162e460c8b4888b2fbe224444688932b3a38cc7d48a891d9e4a4cacc962d1eea2ed4abf8adf1efa4a9c648889518fa5abc6018a9d230a4564b5a9969264a49ac8c7974b15da3b64b33931f17ee302cb7c95911cfe32e4aa59195194e32a464287d308ea615c7b950eb9d3a5d2a73fd96306620f7426b84b7093205ec87b8e7f2852352ccaa91c909be023c7a0574bab3a19ac10a8217041e474cba5562fafbe224444a888f0cd659dc2ee85db111e1e5479193acaa972b5ccb48ec3174e552a719c88b2fbe224472e959d0ea23ec49d29077208a166c84e504d9002413272ec8971126225472e88911c665724447933107ba052c44684d72c5e43ac44a977d0f2a223444997df1cba224471995c9111e052cc1e888b09ae31f456b8a0322ce2a747328adf22d24a4cb6e8b9f27d645e4b168bb52afe2bb457a8f97162e558483f95b1174e4a9c9438a8922b2599c76191b1231e3b643ad8cb918063244129920d2a124484b1496f71da943aeadb986f069240ec6df90eaac5f223444988951cba2244bbe8e332b92223c0a5983d11164cc4cb191c90f2a4a1c1ee962f04a651bcadb94bd1fd6068c251849f069a0d24bbc95e1097e543ab17c88d11262254bef8e5d11225df471995c9111e052cc1e888b2662658c8e48c7d15ae280c8b38a9d1cca2b7c8b492932dba2e7c9f591792c5a2ed4abf8aed15ea3e5c58b956120fe56c45d392a70f2a4a1c54491592cce3b0c8d8918f1db21d6c6018c91241a4484b1496f70e1658bc98791170a6a16448784e33973e280c8b38ad727d645a44468891112a5df454e8e65252645e456f8cb9254e052c72e8c0319222ed463e8bef09ae3df47d28a8922b23cacb5a962d1eea4614719888f15da3e5cc1e8e992cce2c5c75d8ec32b1e49ac5fb918f18165be4ac895151cba3df46018bb517de2b5c4468a0322ce224444a977d153a399456f916925264a9c449908707ba3e9454491591e565ad4719888f1d323aec9358b9f162e2bb4b338ec317ee302cb7c93eb22f258b47ba814b307a625c63e9185231e658c26b87952fbe324412982511c2205f43f39115295a412c91395951c9601548588f9b053e639c925903a9c23094c4458751111a052cc1e99632392135c65c8c7d261e445c29a8e112a123b52a8ad5152a3a58a48d28f73190a4652925c0892ce94c3e0a5983d1972200ca8287ef234659e476a4e3391225df444990871cba22340a597df0bf619ac8df91d32b6e52f40498fab2cee38cc106820904165d2ecaa974a9c67176c2ee889510be5f7c33585fb0f2a222c71987512f5a4c3c791924b246a4114cb08d5125e218f472685631ee1421e5f78b9f1406459c56b93eb22d2223444888952efa2a74732929322f22b7c3ca8cb9254e052c44597df1cba2ed461692630ea22a247d8907722b2411479596b52c5a3dd4917888f15da60f474c9667162e3aec7619086aefb223444597df1122397444a88930ea25df4b9493312b9261ec447577d911a05ec24c889311161d4425b814b09ae5df41ee82d921ee0cc4cb984d70296222c2998f3f0bae4814a898093111e56dcbbd9853277565cecb991bf111e44d4cb1983d2392445c29a95132dda5ff49dd577d91162234449875109ae05ec25b814b1e9e4e947d890771e7641147b1922f111e44ecc1e977d02f612644459021222a43b42cb9780aefb5df4798909900b6434c7b699711f414f7e44980552cba3db2c3dc893111a12dc89a82d907ba05ec24c814b1116135c87b9963307a472488b85352a265bb4c3d597389ae05ec24c814b112650f47f49973239606847259971053261e2bc0cdf31e9148be2fd95729ec7222c7d893a51ec616342c5922f2f01421e63e8c911efa300c9358bef17ee302cb7c9591230a) (q (ReplayFast.packedGroup 6 0xcdc82290b5065e3594ca29891245e223cc9784e70f2a0daca3680a12b0a067ac48cbef33525dbc5da8b9f1406459c56b93eb22d2222c4498891274a0fbc44697df09760154b3882a5216a0cbcca28a891d9e4a4c8bc91811eea2b7c6b48a2b21621d447d89077208a3df46018c2d31223d4c63e8a1927723b14bbf93451d8e2c5ca3099691ab24d9c75d5585ab0a5532ca2c801328966a644b888b3352224426b97df112622347a792d130e2023c0a58fab045e60f4a4296071fe247dca7c4fab911e17ec3358fab290a091c6bd8d892e4a5262c38cf4f111a66a4bef8893111661c4c2e8e4b2d5e658ac38d7df111a3d3c44899a9111e17ec33591d330e13d3e44599a911225f7c449888d2d5e1d447d882a51e9e0dfc79d90772a8e4114917888e9e9f222c15287511f623d3c9e89077208a48bc447985d31b6392a75dcebb2d013a6e44984bb00b60b6c74d59a9b3525f7cbe4888cb353225c446889300ba286426b8bef2fbe12ec5da8a0322ce2b5c9f5888b173e2244cd48d3d07ca50b48258261268a2c5c4478aeb0bae460c2fd8a89153a666c0a592a71d8a539c9c78e012c5a3aec9cd8f7517ee469c8ba9855197235dc0a5889704c2223c2fd826709ae3d4c63e90932b5a0ffcc429373254a023ca4296f9048a3624ad7986732de0d526bbd8711aee094c7b7542d912666a41f2888d00ba5f7c25d942d276652246e78e4ab0e3224c1f2805d09765224bf84dcf82a263a2a44c4d7112612ec6a4829b0522618c82394891b9e0cecc38542d9a7a224c02e84bb212639760ab98e8b353224444b888d1126017426b97df0976222c3a883eb1f6259c49e89077066e4114ab4934531d20544cd49862a747224c9d993a31c955f7e449888d11162254bef8e5d112e50b41638795112237fcc808055063a0104861983b20a216947ad91cd11260b1c4458041063a430c2d2889700aa41443ca82532e2e4472c80c4d732013d6e445865f1eb64472c80d901285a223472e8e9d3186225444988970f2a22446ff9097111e3f541ee888b029607ec0f981dd03b6424492291cd00763fc41a48dbeb203135c1298893111a225c44a942d0f2a22446ff9097111e3a74c80959d319a4a6c8fb98b32cc96406c808253285a223472e98c3112a225c3ca88911bfe425c4478fd52fbe052c0fb80931116225c3ad95a72a2614a4b8b86b5102220348fd93612c3a4b7c41e8e66b20309241288253285a223472e98c3112a224c44b82c70f2a22446ff9097111e3f541ee84a5096e05ecc8091352d5a57c4ace97b91fe2633491491f70fc6016c01d94811aaa352c7448f6d2ece3a540e5934f266a3c6c7b355f19cba224c4468895112e50b43ca88911bfe425c44797df3202630c7ea84a5029607dc04984b7111e44d40bd824904a2094c1ee888b2b4e57c42d28f95222e60640e5809b1ff251a426f94c09bff50b44468e5d3186224c1ee97df112e222c16384a502960a4c26b9883077a10946ff906126de65fc9128ec323920df46b3837908da580c8f481fb2122511c0cc903b1b720bbcc3c51e9911e09440f191e92b19580e448933d237e17ec33591d3288d3a7674e888b2c065f7ac1dd90123e93a7644688931cba50b444a97df11163a7444782c7077a65fc26b889710ba1e54252814b307622344498e5d285a2254bef8e9d058e0ef4cbf84a509ae052c149842504a253fac1dd83b1fd6135c0a5983b11260b1c1de997f094a0a4c2128d4908d6374c6e3833707b20f8c1d192cd25725f327f5cfd51fd6392c8e4959d2122053c8ee81992a06474c80d904b30d95f36be68f8aa9ff223c26b82933186418c9b7906108de053c23681e306f20d8c8f494fe9d3b224474e8896a85b225c9988b17111a397461692a72fbe324444a8bb518fa280c8b38ad727d645a45f79883242e50b46018f7d200a32e4bf3888f15da64cc7cb959922ee58b47ba918528ea3a8c72e88973106485c802926311153a8e5448ecf15be2bd4ab08ebb24d6520cac89195190a555498f8ea31db15f9e448889710be61fcbf3922ea00b222c4468893112a5f7c72e88913106052ca168f7d18062fbc58b8897185a4a9c6488bb518fa280c8b38ad727d645a416484b702f65d1c802888f15da64cc7cb91132b3245dcb168f75230a51d4bd68a9d1cca2b7c57a95611d7649aca419591270e3d8c44853879512456476c931f2aaa321464d92c32c2252449c38df92b3a5804b5c500582f6485c26b8891112e217c99e91bf30fe627480283372fe950b644b87150ed61cda7b1c88b0ea23d8a72ec8971cba5f7c44a888d111650b4998996b02964f7c44896272dba56740ed81dd2c021e54c66889332aa6582b6ec89311165f7ca169331112a3974cb5814b27be22344489627176a2e7c56b8a0315123b3c56f916722d24a4cae496dd2afe4fac8bc962d15da2bd47cb92a70f2a1d6c6488c7d0e163b04b0e9323112a50b4bef888b26623974cb593df1122052cb13875b30f54c8e91a8a9d26464564906972b2cce3deca02907f2b622ed456b8ecf15be2bd47cb92a7153a4564b339405174e2ef465c8c030296224cc1e91212c4a46c48c7919322c23b348b1915f19625644b7b9629162e563ab13c88b0f2a1d6c42e87052c4e42ac7fb92cd2c3a5ac4c9092471e9214a471e8feca7bf2254a16888f2b92) (ReplayFast.packedGroup 6 0x3dd4953888f0f2a2a747cc8e692b622e9c50c8b1725765b64c9591b1231e32447be8bf71806302cb7c9591232e222c2fd944f0fde1ffc91b8cb9258622543a8871f0e824f8cb058e372eb14b0ebc791a51ee632149618c9b22be398c3a88f030e3e1d0476687611dd23adc6564f9d9f3a1a5488087510e3a5bf471b960a9cd3413cbef88951026223444585fb289e052c3ca87ef0ffe5734c5c9449246e40d434c95ed1cd24ff471b938d1e66228ca518765109a213c372919d233e46847558dfd290e38247218eb11d6637dc70a504f911a59e482795e3a27634dcbf9504f912a413c44895c9111d413ec3a888d2cf2413c89d8d372bc5413e63e8bef2fbe41b48278bb3173e280c8b38ad727d6223457593c722f246047ba8da715123b14b749849180646247be926b231e2254447885f254e2864648888b162e539ca008bf718165be4ac8919710261e5454e92bb2f1e46947b98c852586326c8b296111d9a329c654916320165984239903d204a5c14a7a5849afbe4ccc4454da7afbe2244b1c8894a09f2234b3c904f22765afc6d3504f911a59e444a8795096e05ecbef84d71122223c42f85fb30fe413c24392892ed21c7438f839f30a23b0a827c89105b21e5442f987f07ca12dc02e987502f6572c0a584d7209e58e420290930e3a1c7c822934528c2612408291cb23ba06846b0997128193e66501915915ae3b3c56f8af51f3159e6bef888b2cf21dbc9d25679acf2225a96cd2d930721f7ca30567991161d4444893d11f621c7cb3c8fdf208a5ee4446888b2fbe426ca5088953172572c0a587511f624f4438f959d27e606848ea91cb26e230b46018f7d17de2c5c501916715ae45a45448ecf25265664b74926b290631f49f58b9f23064e147ba918528ea2b7c9538337153a4564cb494012aaa3214a484fdfacf256740a5889511225f7c44593d10e3e1d447d8931909ae3f7cae5888d31723e341f783372942017436786d70daa12dcaf281c9038a57bc25b959d11223a947f896631a9a084cba98e16abdf223caf785dd245559e644888952fbe572c44698b90296222c84d94a11efa4f4438f87511f623e341f78c03066e2fbc501916715ae4fac5cf8b17230630b46488c7d22d2601c5448ecf252656649c28813208a3dd49a2918528ea59e444888952b9662e438f931907de1b3c36384b71b0159e6b74926b29065644b3c8891208a2254ae598b902964c6426b979d28c251bca92943d26e247748e480892c960a447c38427225e4f9ab3cc88f15da60f4a7394012aaa321464d96112cf25e8c9e193b8b00f135c448888b0ea24f24c03865f244251acc8c93f5222a223c91380a31ce1360602e814b09ae1d4444a8ffb1b02217caf785292af23664748902b0d720a5473e964b2a4643ea6c0c05d111e489c9dc92b31ac1524663e8c912b22135c3a892c319365244b0886ed2cf24a746c08d7d011e5bba9e3ca191406459c56b916911164a4cc6893c7206663c47a857dfafbe478ccd48896ad1f0a54c1c59a991162234bef99a92d1e34f29bdc17726f55a3e44888932d1e12ec02e912903920a94bbf9047267a53dc8df8d6502fa48ca894c89311225a3c1f2805d097644a4448924702fa53dcbbf5247912612ecb47805d07ca052c9239907111d44a61528e9b06625dfca7b85fb2b9217740be9129271e5b4cb3e93a12eb9491e448875b112653dc2fd866b237e60b49238f11251e19f474a95db25b134f644688932fbe66a4b4784bb00ba34f49a481c9216a424c15297a91b62514a9a4c88d2fbe222c44999a911225a3c02e8a19254e280c8b38ad727d62e7c58b9183176a31f48b4934918060cc4c2a99032efe4e9c65c8aeb153a399494995992c5a55fc700888d11265f7ccd4968f00ba0ec4c814e019c02224c448968f07ca017425d85d7268a373c9d14e019512539c70092bb174e41fcad8931f2362463cb7b95c9075e5e2a85ac17721694d2644988912d1e0f9469e805d029612ec38293491cba05e481d817702fa42049a2888f30920404ca08fdd1ada35c426b842d031607d272ec89309762244b47805d1a7a4d2472e975b268a09842ee888f2c2a411473d9742aeb7224c1f2805d09766124080975b299a027c93f4e5d8e0a397444853498e0a224484981771cbb4dec72e888f26924d14b0a9930a7474e8c2999254ad1f1c2cb4759a9afbe478ccd48896b06b10f4c1a59a9911a224ccd4805509ae5f7c445967125a2224479088912fbe224cb3892d1111a66a402a84bb1116197c2eb81c92b265a7c9029773111e412c76f4f2182963c84ad1903b29a653dc447986f04a6445482597bca9a7224c968903b011205dcad1814b00aa12ec1f29093268a04140808d6929a635c48238447087656dc0c58f2c9e43224c69f8d432392052c9688055097642d4790910d2f5646fc7d0888ea21b224c25d80551a7e350c8e48fa1112612ec02a8d3f1a86472496890b51e42052c44791bf034614d488654f78cd659da790c89300aa12ec1f29093054a5ea48238d6902115a7e2eb865f112601541f290932d3e35a479094f7309a223aac9c1572b26431285ac15721a1443644992d100aa12ec15283311d36411c723832f0d7244343af8fa2ace3223444999a900aa350c69f97df0976222c3a888911f624e94b38814b23920fbc9e89077054a))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc90295f51d1644d4c2183d730c93a2e0a58e8b09ae223c33585fb237e4b1c0d0808f03e635ec1238d892e4a0cc47a083df22495c96b92888ea40b05ec25892050bae223cbbd932b02b642440ca955cb0eb225cbef889130ea44f4c8496e11116426c1f0875b111a413cbbf85fb066255a494e94db2dc2222c448913d21360f8482783312ad22234bbf85fb100637a424f9237242e0ff4cc48fff25ea05f4b6992f323925fc49eb970d088e099c12f95f6a46f5f7c4489875227a2234a6d904f2dc25dfc26b814b111637a4401909b0eb617ec38583b32c36513c91b87a31cf61c2c1f083312ad2154489b956f24a6449472d834706f2618c21494d704ce577a94ed54d052a0a441a3828b2392449404f903b222e14d494e86b70dd61ffc3858ec1289e586c7de54dbadc2222cbef8891227a426c1f0904f066255a426b98750eb62234bbf85fb02961c2ca27961b246e485c3d194db30ea200c445913d0eb62244bef870b1d824a0c89e870b111622445cf8a0322ce2b5c9f591692fbe61d4c848a891d9e4a4c8bc888d209e5b8484d8b172b324e149538adf2efe2a748ac9969174e64ac8a795c907c20cc4ab48f7d09ae17ec6018cb9143239442a891372ade494c8928e5b068a47541a3986322da3dacc4296d72db240e48d8992318162fe4bc792d12de1536eaa68d79068e0a2c0e49125014a027ca6d903b28de5e7291bc70b246e3e14bcd5283a5061e8c73dce7b208a3d82941c8030fde54143659282a27b223482796e12efe300c95397df30ea22447a98b9f1406459c56b93eb22d2222c5f78f7d227a2a247678adf252645e458b9599153a4e148ac8f7532d22e9c95b96f998fa4614aa4926b231e17ec65c8bf718165be4a0b91611d9a458c8af8cb1219a564295bd8cb256e5b8a866cc9310be40d4ae690cca27b3b74bbf590991161d6c299865f0bae470cc84913c9ec33d843f55909b21220047b056e191164cccbef5875912e61d4448904f111a222c84d977f2b925b8444598752d9a0ecc84d56e1adc22bac0ad937b09ce098469b80a32a6e5e7cc449760adc3222cbef889130ea5b3458b888d254e2b5c82796e12efe426c76e8ed115be2a745018a8922b265a45cf916722d24a4c79593eb23064e145d3992b229e56c448084b107f6572495e8c930bf60f84601849902f6052c50c8f5320da31f495d96d92362463cb7b8a89153a12640bd92a7029612c41fd8a19173e2b5cb2e56f797f25bdc60595912c22326c642870b0756446c760870b2efe17ec84d83e102f61d6c258805d054a3e4436395e525b235ac14a8e772529446e5d9911b2c1e432c7b994632f5d432e1fd90cb26ea5e42bb0cff12ec1446e02881c92bc95976bc7805d1f22597488d8e972fe15b36446904f09620fecb7098752efe224444597df2136572495e8c930bf65e0c1f08c03093205ec953814b1ea641b45cf8c7d1406459c56b93eb22d25b349ad82df05c22ecc58b9183153a46047328adf25265664abf971d2802223444598752136413c1d896cca8033b74544915932d22e9cad894012362463c8a1978f17f25bdc60595912c22326c642870b0752635c57592db153a4a9c50c8ad7310a37940e484611c965814a31914ca5b74b6c04f912528ee4f0c6c3925b26ea432a8a1c88d2efe4a9c50c8ad714064aec8a18aeb28c64decbb14de3ab22378ab70c891111a222cbef9875209e5b84382849902960fecbbf961510c2135c213829530fe3d0c3ee9710aec7139c7f89762b0eb225c26b904f111a12c41fd88912fbe222c0a5817b09325a5cc3a928929424df487b888f1dfa222c99997de9dfb0cc41f097832ad26194bc8865f26a25c32c32c45d09ae57d4c328e6f30863bf4761965d21c1528624c902f02f6052c26b84b129423e343a883ef2efe54bcab485fb2f22472402895e4af0712c427b84e12f0559e630185db21d95f9e38f95aaa09f413c44a97df1116225cbf3889125625734cc757e7afce223cb3c8897209e1264446817b0296224444597df2562028c1f0913b04c261d4bf987512126015c086998f0b4a180c2ed8eb32b3e6632bf3d04f112e22543ca97e6aec709840518d372ec641d26e6c49f084e10b46e6846d1c95413e44b9679112a5f7c446888b209e204c3ca8f9d112240d4a2495cd02963b649b1936126323d24b518e51200e0294c668895206a573440998b90f2a512475358cd87c263346dc9097112936e68428d371d3e391c1b58db91b5d3b665cf8a0322ce2b5c9f59169209e5f7c44a8813111a59e43ca8f9d11226424768929322f22b7c9538a89153a456479593852d6a5734c5c9449206a09847cb8cb91432324463e888b17de3dd476c904f2fbe225444895cd206a3c8cc934ed995da599ca028ba72a923a9c60195b107c23df49358b17231e3b64b6c8bf718165be4ac89195190a3dcc8d2978f2d260174cb197751aad36be6d784269d4f135c0a58261112a1e5442e8ea72bda3ce473e92cd307a431cb2581c922ad431e0a581c5218d3e7644a904f0f2a5f7c409888b111e217c7ce875b112240d43f785fb246e57349b087ff2bfa20dca27960a9f3b413cbef88951026224444787950fde1ffc91b85fb206a217c445944f1f3a31f45f78b9f1406459c56b93eb111a2bac9e39179209e5f7c44a8813112264245448ec5270a) (ReplayFast.packedGroup 6 0x625cb0b912327b24c12b22c8932c8a48f43b086cb112a4f649218f492052513c7a258a9912e4cccc118893111e60b444a98a927b938be7178896aef3225c448888b111a5de4c3a888b0ea2225c44897791f624d543c3950f275a1c7ca6593552ef2543c77d97ad111a01744458891112e0fac25b878710be17ec3a88fb1275a1c7ca819469262a605c0bd904528c24d14c7c98e91b3247549248ffaa99762644495875b0ea4c5438a93d0af5b222c44888970f0e1d447d893ad0e3e626277dc88b112e22449aa97790f0e543c2fd885f1df64eb438f88350ea23ec4bd694cb2d426414b9d550f9122222c3a893552ef2225c7d8950f111a05ec44782611122222c3a8977928d24c540518f0b2486225c25b97d107d60174c7c8fd709be139480093b91116225c44897790ea24d543c39469111a4c54447826101465f441f58fd700ba0fac25b82610ea24e9439c8599256637cc74494e930354ee69dc90733036046c99650739d1241cc9e7550f91263eb4c4c50018ea23e34a9786d5200141ce9599072a8d3225c38a8738aef34d54446888b1122225cbbc889326664c54bef8787241251a49d6871f313151a6bbc888d1122222c44b889326664c5444793552fbe1e1c90487512a5e51a48a49898a8d343dc44780a3111a09840bd91352c2e4fb4a34902b06f2129ca8751499bea37bc9825779a6aa223444888972ef217dc7bb9314aef30b6444684b726aa222c44888970ea25f7c3c397790bf6608c42f93ad02f6540c38e871f07ba43dc02e914930a63e7c74a9045268a59dcbb3928ab0a7225c3c393ad0e3e1c74c4c5149911a01741ee82d9096e0a94bc18f912292614c868832b04be112cafb5149b1ee55a444684b72aa6392c22584dd06424522bbcd7df05b2223425b93551116225c447817b2ef20fac02e82611f425aec38a93333102641c9e756bb8396071c4478331226a585c26f90f732c622848e4811b2d75641e26d981aa6ab22344489355262a222c44b9333112622542fb817b320e223c32c945ea6ab223444a84b11116224444b87512fbe4d54c11817b31e6224ca99888d26aa5f7c4489823112a63dc1f083312ad244caa99cfb11d523e3439c8fad066e63dca79c3ef2ad21d842fd98bf0f1a584c8229851101e53cca9988351f7a3544333864eb1e7222c3a88897112263cc7d8888d112a4d542fd817b00ba0facbef98232842222c3a88897112263cc7d897df1f1a3eb436a9612a84350847d698f7111a12c4c28848d0912120478392152e06629ab09c78d2c2563ce44a888b111a22449aa805d07d65f7cc1182d91f22407c9e2d0f7111a12c415282d92e820cc4bc187510ff653ec75e86b91baa0a5429a994d259e055cbca5355911a490c44a545fa8be225c4309355278944ce80f817b226663ccb8395eb1c8d6536446817b054a12bcca6914909ba447ac5fc83b100e62faa76c14f29d960f60a5985d307a5c1a9e2c89730fe59e49e25017901219fc80b50ff9286428a967c339259d4a2e44a87fb251643fc95f90fd0f8e628482893cf1cb23f6a6eacdd506f20ca4b4794b4b1cb639444b5703866a5c0a8fdc78f23f53a366018f7d1d195cc698a888cb007600c44a87fb0fc64afcb988e7d0f8e58249eb5423a8461bd483e4df18bba1fa28d3d1a71be153b60a294ecaceb59d41aa975106a13e3e7c796469d0f017413083e50f0a3a1cb2998a5308263a4ad18dc302aa49fab04d6091fb5404644a87c920214346868888ca493222c299865f249252dc8794ffb82f6224c0a584991ff63ecc8e582990a6a530cb4250d18392015486858ffb1fe224a69fcd3f241d5f7ebef8896a41f223c6a3920f11be587ab68d14b2bd144d625a9134b10702247e955119e0e0d4ca079510afbf222c44697df30ea620cb6884a502963dfc26b829323c6109444a98b9112258e4252814b237a0a4c26b934126de418c8ea837906fa6274236960323d141c61499070b10761d444697df1122620c8e8905323c62252829c88b20a61d6c252814b26c6573481a954331721e5498c8f4926c21ad43ff87f50aa2401c7db8eb3014a51bcae4961d1ffe223cb69885704c20f847dc967b034e4ee2829c4a50296222c26b83bd20a6478c90b88952386550cc5c91bd0d6a3b0c9b781c5012651bc78c51d1b0ea478cc41888d30ea22448a591d1112a1e54af19097111d4226302871b2151620ec3a91e330ea222cbef889121360a4c26b90770ea254bc7d88f8d07de223444a9319092e052cc5c9883084a485c844888b300e56749f95089a37a422414984d701123e8c1a982f32b05422684491ed1c9e00ec7248f951c3634cc2399105273161d644b98752fbe462c827888d2efe413c817888d30ba222cbef987511225a5c69d8f7f029619ac2fd91bf3336538ca5e8d591d860d2caa68803256152f6104820f297940be5cf8a0322ce2b5c9f5916911162234bef904f30ea2244b4b8d3b15123b3c949917915be3dfc953814b09ae2fbc7a9888f15d619ac2fd91bf15ea666c8178c031efa2a748ac8f2b2cce4e147ba92b110065eacaa691dd26e2475414896051c9650140478ba72df207ccc658d7b29314ac695897e7331e4f4c8fd502fafbe4ccc4454d3ba562175c69d97baad2f224444697df30ea222c7bf904f0296135c1fd84b102f6126487b92892d2e)) (q (ReplayFast.packedGroup 6 0x9248fb53ed877a0cc48388f072b664fb2afdd5fb231260f464851f784a6223c0a78d37224647dc82e9227094e076c0f28e6f2769426e69b9123111a47d4447888b112e5cc4bef94fb21361c2ca53944b1fde567469a56f397665bcccc04d359a6a585c8428e9ea897225ca25888ab107557cc41531591224c544465189a312465c8b2903d1d995aae85987f32d5551cea39929ea07b458c81e8cad28e646aaa90d5612a42651aa39d47318f945ae740916a9a6f34dc44b97df2ca653ec3c28891324e5c8438f871d208a1eac3f4565f95d6652aca3d1073307660cca34e99962e3a64ca3d9472cbd5dbe701976f2c09594e44b96531a6e5f7c4458df11121594e44b888d1a6e223c1f082612fbe53ec89196531a6e2244a7d97df0f0a55048e795cd1e461eac3d691391b91594e4499653314a5f2c73595a3053e0554b5f541fa83e225a69bcd372c7653ea69bc891262a2232971d26b25c56606449906d2e39375e5d988931bae6602971d4752906505a71ccda31c71505eac8941725c55c2e5d9970aa5c745848c292e2b30341b47135625a0da589271ad10732cd48be91788909ccb459c732888cb26f2234c9b8e34a2cb32cc8b256b799665ada81eccb3207935e66589164a30b32c4b5b5189990e326ac95cba93255458665c91609ac7358c8c44f759eea4622b8ed71d230957feaff8bf8ac4b58945fc50d9a1b2222aa8bc4db0f5e545a78acf151af14b169628892aae355c48915457a8ae6602b0ed61d112d41ae8358890abaf575c8915679acf22242823d047112534d669a8d36a8af40cca2b56b5a0662a748aa9457111a4a9cb5a54fb911653ecbef88911dba60b444a56bfad7e3c5a838d90f1a6553ee76e889127ca22548f19122a06740cc44659779a8a350444a815132ed3b7676e888d11224c54bef889529f65dfa76ec88b11223b7444b888d262a5f7c6f8888d20e22254445912323ea63dc783970701321d44b245707911a41c4891889531ee47d4b8350719116223444a910f2efd3b7689188951122223419883e12ad20ef4c87977f11163b748e49071201a052cc7598772076055c69c81e3288d49ee44698f723ea392a6f8c78d2b821fec3a88df10bb64f9aca5c88d153a652a891c88d11162244891927b262935e66bc8fdd100663849bf5731ae6222426c8c2dd1b224262a47cc031efa49aa6c8cd91291d448e44b91231126223444587512fbe5de4ace8891317e422481f971b2b821fec3c68df1101e205c44a85db1e461d04bbf8761289e228c7a292e8a1132244891888d11264224bef977911161fec3c690913072626444597df2246224c44887fb30725de4844888d21221d44ace817b2a5e12c4c7b8fad0ea26054a97956909621e340bd90f730a25e0cab498f70962394438f923926365964af598851c8e46dc1459424b0a363dcc2897069f5b3eb475494f31f19626644a885f313240447c758398ea21c749ec867f30721d02848c78d0ea260540bd952f111e5dfc47490910146098444a920931325f9c83b914921ee44d49f690bb1b8a5efc8fe814f1c965ffc815847b222d60e63609838a2475f7cbbc959d2376222c3a890892fbe5de4ace889122464224448888b2fbe5de480b93a4a24740fcae087fb0f1a37c4a5685db2b463c8caf387410daa448c198888d00ba0fac152938f247259f4aa990e321a1448e44a912305b60b54c0f51238f1a48d481f87510ff637c4ae085db1e461d0471d86d52b3a135caf395a3295a62fc446805d07d6448ca1590af24160a7c728981f2a7e14d435c86fb31765804a278e87111d4e963a88fb1111a56740bd84b700ba0fac3c693a51f5a4f448228337213a62dc9a297670b361b547aa941331b247546c897031f6a652484c4fb5911a12dc02e83eb22463ed494596d32f7d5c0eb818ff2a02f405c44588912ef24224bef90f705b20cc4446959d02f612dc02e83eb0ea21fec3c68f6d0ff643dc16c8331111a12dc02e83eb0ea25674152978331ee3e44ba097571baa1ae414a867f329a14d49678d912f2a3944b8198511e0d3db644a8f6d0f1a1fec16c83312b3a05ec3a8881331424824b0985db0bba1c7c3a086c71d7a1ae414a85352a7e607c8099887288611f444796d332aa445a7b6cf6d1f3e53346ea8e953006223425b805d04c249dcc4a8fa0b007223c42f98032ae642749a297672c9e5d0a80bc88b11222234bbc959d02f612dc02e83eb0ea25f7c299865f202e4f249f9922d21e2385c728871f0b1e364484c945d279e47143638740ae87223402e83eb0ea25d0c446805d07d64f147c85743912a217c717871f25161c74c4c8e951f3d4cf699e8a18b3034a9ccc0594ba54e652aac5cc032b154226bbc959d21122244445982d2fbd42267bb8894b05b225cc119333111e60b444950ff912e43fc8545443912e1e34854577991162244bbc927b262a223293dc897266649ec4498895288660b44475443911a225c2fb86592886225c43085f70cb24224ba1904521d9510e3d287a3288639248228df32212193abbcc89711225de444597df317e1e343fd8df10ea240fc44691fb1e461d04b22888b11225de4bef88970f1a1fec6f891fb31521d44791874127ce5704ad1903f295a223436a833100ba407cc4b8e2f30fe2254b698d4f21c6434498d589780ba52b43c6888f2346) (ReplayFast.packedGroup 6 0x44c6448909d21de17742ed857927cd5fa6448866b2fd244c2c7bc89531ee3c1ca7d82a507d64baca0a91032f4d46ee836892d23754bce836885f29f6093c43088952da602441e0833101820f84c7192f32ad24c6cc7b878d2fe2568c3fd98deafe3223444a97f10ff64bd2836cb1710be53ec446962115ae2a7474091b91da24a4cacc916f049e218460196d318fa4d645cf906d270a63b4c15889531da53ecb108ad71d0245bc949959926b22e7c9c2906d18fa4a9c1278a891806462c50c80c107c25bacb1e994730d64efc7be809107820cc4a71971d31c64bccaa98aeb2c0a0544b3394d52b1e375cb8a8da3291e57fcc02582b97de3df404883c10662538c26b946730562bacbe192572f6653ec1e08091049e225406098e3263658140a8956129aa55245d9955aa77f53ec0a5824f112a5ec41fd849923824efac76d4fb2c422b5c740916f252656649ac8b9f270a31f49538a89185a63b4ca3933129f658840a588951ea64a9c1278ad71806324c5f78f7d0122538caa4946715d6523ca3a96672906505cac883fb09324704b088fc12c0a4a7cac78e39299146e68dc94e117de1c2c3a48738a9c346e4a70870b0e921ce2a70d4e110be53ec446962115ae2c5c54e8e8123724cf48b792932b3224b483592ef221e281450c979328ae52bc4308c031eea30b46498895291e520c73a94071e96217c4968861237230b4448906b221e5384a47948329f62234b108ad7162e2a74740933d22de4a4cacc92ef140a2864bc99457295e300c7ba8e751d86200483694071926216c42a878d23de203cb1491b9125a22443c691ef0bae1b5436c86d11f7648749ec8e491f02185484e562997664abc74294c92d164624ac5962932ba3ca432986612a361d142f28f829e9731f47a995912c224a7ca648e3932ba48b2761d57529f5501ea7d9575173d5e9ebd3955ea9c3217ca7d892d20d64bbc8878a05111a588458b8a19153a5e4ca2b8ad71d024cf4949959929c246e438587490e7153865f7954929c22e7a8dcd10f2372217ca7d888d2c422b5c58b8a9d1d022244a03933d22de4a4cacc8ec325de281450c979328ae52bc7a585d701822184b1e906518fa300c44a96d31efa02441e0833109ae4bcca4793511c963f740a881492ee253546d196f3231e505c74696252f1e0a4cb4c9528a3732c5c42f94fb111a588456b8a9d1d024cf494995991d864bbc5028a192f26515c7a5986b01822184b1e88952da602441e0833125e64d4472581512ee253546eb4f4b973e217ca7d83c51122501c49685d701822234b698f4b250e52b490b92bd1f8246e48b8963d1dda392c01f932e9d8724b483557719122175c4969771140a41ac42f94fb111a2a7458b922d32bb588456b861b0c222bac581995ca67b4cf4c9b535190be53ecae992ab04a64d42a03c891125a175cab9885f29f62234b6980c12c7a4f24a0357a7911a2254258840902ae060cbd352d3a5a63b0aa94c4d7052654a4846530789324c1ab5bd5a32b8155b6ad1971f11195f7ebef963ba62a58eca7d57db8e8a5f6a9bad48f29054b8ea3392e2ac4358844465733ae66661c7e3555ba55e523c7429805a31e3a34a0b56e7a8ce5b9cc024fc79f8e55a4aad93752ad951ce8b1918528e65adac62d4c9253d3e7ea339549300b51d49359483282f22546498f53282d36166c290dca20702648819568a993300c7be94c89bcf224c8368bef1bce601298ad3152fbe225c891889129f63e7c42f85fb318a34dcb988893111a12dc164974707d64974ca78787302e34cc02e888b093a05ec0e2814528de4eda7cfd7312246224c44683eb1a6e0b247cf829f111e12dcba3925d1faa224402e82611d12452c6a288971116507c89d94850ea2393cb3c93e6a297223c051826122963fc4a1c81552da144ee69b913b09ae448cc41978ca83f507c4455731912e53ec44588912e625f7c3c3947110be17ec7818e2f289e42b438f871d106a51aca7d87871116204cb5595f2a8d734dc891888b1122225ca3897312fbe53ec717871f0e3a51ac24e85fb111a05ec8fa878710be42b441d84db329e540c78183bd21ee1ccc8189071321e49ec7f481c51f2a094c124853521e243cc7e880931cfa53c49eb837906fa487aa38d4fb2e625f7c4489471111644d484d833720f1426e84d888f1a6e448c44691f504c264ccace92271e0e52d4447888b1a6e448c44691f5213644d413099332b3a489cc05889102f612741e783cb11de625488b853509ae052ca379510a96b0a4ca5a5933911e028c4468261213634dc0bd9123093a5cc4bef99331fd2053ca76922704920944b3d81e303ca1394adf940b2cfe5da2c99d135185a2234501916711165cc456b916932664fac58b959922ee223c7cb8aed15123b3c92b9561295e300c84d8bef1efa519cca5958f32565c9c93594831cea56cc3a8952eab6730b41308bef1a6e05ec89191f5093a53ec44b888b2e625f7c3c38891301656cc6998fd31c060a34a4e83cf0796625488b98f90a6a376c5d9970b2a2258a4a37958b234e07a4afd580b9e0e028c891980b0e76135ca075135911e2234130909b1a6e448c8fa83bd2296643c89a959d244e56247838e4b02aa47ccaf45135a24622348a5909b1a6e43dc1de8331111e44d40bd91f5093a53ec44b97312fbe1e1c9f68fe9038a))) (q (q (ReplayFast.packedGroup 6 0x487e38f8896ae7f20f444b4d9b90ae225a6d4c70b112d372e3c688969bc720ec44b58ff8f4a225ac9dd93b2c7263fac9dc7950bae64ea9b9c4d726e5411e447866b0aca442ab61d04b0cd60f94060805d2d8535a66b49046b04f02446ba9827111d479e01e982ea9cb34dc72595d320964f2484e95a3254547c6b10963aa8ff51fc44b52d7a5ae2242c13c24f028a609c8f894e4a1ff43fc44652d7911a43fe87f8896adb7052c0f950ffa1fe223c8dd96db049e0244a7150f7911e46ec127809129c543feb6d90ff066243dcb6d90ff07820cc496b91e6a1ef0304b1e84d72376093c04883c10182638c87b817b1bc60d546e5837d06f23c1c0a28da91b365cfc0f9921f2fed479e127817b02961264b5991e703414b5e2fd906aa1ff17ec6b8870b21fe4b5c91750ff87c25b6c060870b30fe485c2fd8d712146136c87f84992376052c213829502f6093ca1b9289322258f4bc88e4b23925ecc44a912b1b524ca4b94809301ae224ca3b87491d820294ab886c5213e4874a86552d8d32225ca9687153116180c302920aadb7222c89194fb262a58ecbef88970f0e217438a888d1122608ca9696db111e567426d981b2b564ccc25b82cf07ca612c9f8805d04c20c7474455ab912e4c54445933311253e4ebef8f932b5639e43a992d2b22312640a599112511379e44b878d30fd420e84181f309b656748514d3f906a225ab69c715112d429644b90a521425674b698d711a7d520ea418de723ad61fe44b8d7130fd62f6c5e8896b137225cc4d9880a153225c38f8605215162f66b898bca58b225c2fd8d710e1643fa6cbc8911aeb35d44464d9b9b36365c0f94d75a37635d496294ad097622543ca8d37049e1f9c3f794d9100605f47f352c58bf646ec6ba8d370122093c0a292c5038a01749eb98e902fa412c84e52c5a376366c26b81f2a3775884b1d4d758bf635d404884d7237535d6a7d93152a5a5f7a8ddc4b71a9235146a0824f028a05ecbfb81f29ae322346b8885f112a46ec7e74d719ae2217ca7d8d75252135c66ba885f10c246ec44996d31ae2224442f8895258a3d4c63e8e9b185a4c3443091bb11260a9460194fb192624b4b69870b0e3a1c7c5f795751efa135c5cf94ab111a5354c97815102ae2bac9438895054a542c6c85287849e4a1c7799045140a55cc0a595051c26472ca8580d32f6d35c66b895f89aeb217cb1094fa9ae322541528d911ae235d4c12836aabf34b14430885f2376224c446992f15d64c3449695f921422c5c4488ad7112a3d4c63e8e9b185a300ca7d8c932da63df404895590cd641ac39c92fd22624d64cac8721272628145cf82911de555664468895112653540ab8151153a3a0461682a5176a53ec50c92ef07d65f24a8599372ab22e7c847929322de02649e88a892b3262b4a8e8a05254e3afc71352c5911a21848dd885f2da6224c44a82a5258a4f8484c950b87d6542a962d30d10be225443091bb11260a945da94fb125a5b4c962833723f2024456b888d153a447c5cf824f1c6a286479d83eb0ea2556407d80f5298d38d671a916b2afe58b4430930d1d3652cc7be8c0317de519c88f8b9f2376224c42f8895111a12ec54e892d258a0cdc8fc8ad7185a0a945da8c932da650d45448ed12d6e4a9c58b982527a255645029159220e660c99292af291e520c73a968b299238e47428bc92ede0be4ac795392cbd50d698692871121447e44691bb10be5f2444a52c5a61a52cc42f889510c246ec44982a529f65b4c44684bb29aa0544048957509ae57043fd824f07d64b1488f9913008a50d4448516b953a588456b8e8122d63a4c8bb8b19252657547684e359d0264dc94995991632575454492a71c693a6e44696d310be225443091bb11260a941ee8e9b06d653ecb10975d1ada35c493f5879b0f242c4a1f527fa9f6093cadb575d912a224ca6a815702a212ec1ee82a52eba49fcc674e9ba376217cb69888d1126225474d978929a95d7644a8893054a3a6cbae530da376224c430930d07ba485c42f8895054a5b4c4468ff51d36055c74f97a906d54c3642f8895261a1e347a98c7d1f82209c90b91bb1126218460194fb192630b4446909515d654f442f888d23765f2444a553d973e4cc45f7953d1efa2814779d62115ae2a7458b8bb51126459c7328ef33012495cacc962d2afe4c94971530b8ea2531a986d1bb1126485c42f96d3261a4c2c7e094fb125a1f948b88eed2376224c1f5885f29f62254446905900ba53acca84fc19f8222326a3cd471a92350c26b98629f83485c42f96d31f8160268b4929331a26024756573f9a923514b9f972cad175a2c8cb916128e63b32bdbceed2f6d389e63e957f1806389a6f1c3c12725471e14591c6a34f520c71c91a71bc55edebfc95d32f6d4f8644a84b108124f8271ad6eb1c69389e9578e271ac651d49ba9416a37746ec5f7886118063df442f94fb111a588456b8b17153a3a048dc8ed122de4a4cacc92a7151224b497997e914325bacca394af28ce4bac5cf9549291e30b4a418e7525de0244836889119262254b69914525e62244bed906d125a42cca27875120ee3d147d8880f2c25451650291451c725324b459189232e562cbc782a507d6558c8818aeb2d262c0c9468611262e42746bc85dd0bb63b3482f91632f9e63dc8c252eb90be53ec44691b926b1) (ReplayFast.packedGroup 6 0x4d64c9d9574af9346ecbe4963b30b222548f18dcb2142136cabe57c9911a61646a4888f324e5f2444a563ba9f63ddc98a58599b525b4c98a833730b135266a493152c76223c0a591bb32ad58ee4468f1d1ae258ec6a493152376093c0a599172c76352498a824f1e3a35c49c48d4901224c529c4d38928f6649cae495cb3172135ca8190a9286e52ac8f391dd2632397cbd85389ac7646ec0a58d49262a093c78e8d7127126444760912b0e9236a4ada90ff2c3603048518dd9210658f4b9f82031a82136c3b693590296093c7ee92972a2e5a0c70691b526061b0c71f8f330fd639f433395a31e4a442c91980a5035606b47fe5389ac762a249c491bb15ae45a48a38d49262a5c6c9ac8b9f0296093c9538f1d1ae231f46018bef1efa135c948995703e62bac7a985db0bba55b4ad18dbd153a3b44a04905f28fe4a4c92b98211bb264d48bc96052eca5694b9a9047270a2864b759667280a3e7c6168331268640c472f8fc706f23734bfb823d094649b27a9cd49262a58ec8dd971b0296655c5758f7d17de324c7a98a8927122b5c8b4914726b22e7c9538f1d18fa4bbc6018e39242e4e446a4963b2e363d4c71c98ff242e135c98a824f2812634c06083c120621ccc99b98e31e29634e6a4963b2e364c548dd84d729560cdc0a5995715d63df45f78a8927122b5c8b4914726b22e7c9538c7d180630b4c69929324ae45e4bd88b17245e566498493851d323e7a9c8cd4727de64d49c89315049e4b5c06083312686638c7839733295a4af29c8cc2d31a64e4483c929324ae286450295812f9e45e499d99672c0a50149c2954928ce2c5ca4794752d26563c8d35917912a51ecc9395c92b9662e426b9503215250dca5591e7305e645c8ee94c5208a024495192fb1cbe3c1c70981f31af64ffc0688f3528c935066a08d4329ca225abd8c4d7262a093c0bd97b12f665c7c78396d52ad138e698a91bb0296655c57584d71efa2fbc6498a8927122b5c8b4914726b22e7c9538c7d180661fca8294ab23ce5814c689179162e48bcacc8a9d1da228649c292572dd6519cab096672a92563ca478e39231e3a34a0b959125ae584461698c4ae37372cb8d92d72fb643dc6b88f1d1bce62f485494371a7e378c8229613101e205c4518667213943de6a490f726295c6e44687fb2e36637cbbf8894b1bf35c46e598df1bce42a4a1b9044ac772234b108d49262a58ec727824f2c7222547a98c9315ae200460192d732ee30b499896c917de55d48b48f7d01222e7c8a3921d1bea39447dd937720ee487c9f3905f0eda286450298211fc21d3c9ca92ef2efe4f2477690692066372c14a828b261601146a6929318fa3bd4ba297f9162e1aecbc6917924e6566454e96b50dd6508c5758bb322fa5ba48aa952128ce49ac957947529054876b1d92d72c72487444a83fb2b7648b4bf48896a45b48b4447904b09ce056cc0755bb9c9e3524b1c8895262a58ecadd8fe12812394c26b94ab066e0244cbb824f1dda47ac6a49639112a4c54b1d8e4f243a65dc96b9331012256ec7f0833709ae52ac9e496192812394c9e695751002175c98083fb0e7660543619569322649c472585e3052a574c02890c127ee50647fe8e7d05460d848884fe1b0fe5dfa90ed639112a3c74bbf888c9c9f58ecb1c88952c4220046a493151c9e4874295888d1fc24b5c9e4935f2662093c04884d72abe367c0489575322a644c77693bd23d74c2c8f5828b283158ee40085d71a924c54b1d824f2f7658846a493150bae58e444a888d2a5a093c8e1921720ca58eca5692bd31fe66648c5939728120cc40488f932c3241ac9e5888eb33335242eb9639112a2234a9691c3242e58eca5692bd102e63fcccc931501825dfc9e495d32c7a4eac7258de52eee0f84727921d1d3e3f84369964f2f22471c7235777a812608476087492eee586c3b0951b2c155eee99895750122135cbdd921d0a561b4c36494b132255eee99880912aea470cc7f85d72c762004bdd95e720be3eec9ca86c3052a5fec834551baa36631ac10d3ef2d6554b678e977e9a933524ad0952c9a9354b4b6984d71a9260849f2957d111d35266a48f77112a54b43b496d30e821d4c3a884d70122052c1278ea1237655f44479941018243d626b92ab21ea4e749b94d499eee2254750952d049e1da4b6987410ea635046a28d49029261742eb888d2232568c3a88da104825fdc6ee80c1094612e40489708b0bb3ddc44a96d330ba379cca084d71f86661ca5692bd111961767bb8895111e6174446552da9f654b4bef530994324c22994c7510e7154a6a9497deac27584c44b556d8bae55b2814cd7120515e161278d369b2f365c44b516fa52645bcbc2563b90021faa740ca9d23762b5c7405621ac4258eac9dd93b112d609ec1388969aeb35d444b4d719ae2225a826d04d112d48be9178896b1bf637c44b53e7a7ce225ac5cd8b9112d4c6698c8896ab43568444b4fbb9f76225aaf3d5e7112d41968328896a0ef41dc44b5377a6ee225a8c5d18b112d5706ae08896af775eec44b512ba316225ab3bd677112d52aea5588969d833b0444b55cbab96225abbbd777112d4f369e68896a07f40fc44b5639ac72225aa78d4f1112d4cc69988896af233b0444b5911a662225a9e4d3c9112d417e82f8896a5131e8c44b54378e3a225a750cea1112d)) (q (ReplayFast.packedGroup 5 0x474c3ed92a32d06575c6c250f581220f0487a90d925564234a948423252e1ada818c88d111e35244498d9730b24b5ca7d889509ae0244127889309760f041ee82a5066240c41aa8f0730f200f402a83b11ad203ba84ecf1d2d86427296bd85925ae588444598591a92224c7d2888d23765e140a595a12c42222c8dd814b2b92655c44755a1ab42135c1e0995720625f0c4478d752d86474c9515621ac424c54bef947b31ca37d46f78df72052135cabe888eb1cb588498a97df28f661646a495a1049e135cc7285db2d6664ecae48fff111e4b5ca82944d111a1ed4c1790c101be386447496daad67176cb10889307825accabe888f111a35d4b619676b1cb588498a8d4930b25f7cad084d71126639498a8d4930b25f7cad0889328f636a4ae4874d1ffe5e6cb0e888f0e82366cb9f92d7111a58cc3b192352c02228ac72c3c12d6655f4447888d31ca35d4b6185dd21394c56c2c8d4911264c54b6991f11eee5254ace9427262a608c447947b30b2352444992d70ff6468aa13d2d7284e0f0469b542789b6608c44794272da64b5c69b809131362234b3a92671dcd468e3f491a30fdd4c56c2c8d4925ae224c44693152c4202441e0833128f662942ed85dd2812609cc3f888f32c6392c8d1903e9c973c1c72594f12149629696b98a4b0b3616489195a1237661648918091049e538c9e89437243e411419b985926622fbc8918b9f111a30b444784d72b6e372c3fd95c1316e62f40bd8d3f1bc652acc14837f0ea64ffc9fb8e3b052a1adc35f96831c6238ac45186670c9e179498354ab911a6164891933127a2223c6168b9f17de56dc6a488931b9650dc90f90452b8205ec6ba84d7049e052ca5595051bc156de8dd84d71a92224c6ba96d3180650dc90f90450122093c56b8bb5029656dca558e13162e48bc54e8e81143264dc02e83eb1dda4a4c8b7810329d6549cacc8099017e55fca8e8e4b239200f48e0889300ba052c63e8f7d0976486c7c48fcf31d2124481d98352dcd470644a947b2a0a60bc8e0904ca7a322348dd985922464cc40488bef049e2e7c56b8c2d1a92224c9e893ef140a459c8b491472652351495293532b42135cc9391bb2246024412794e2b24f223c5758d71324e61fc6f398d1112a485c9448c7d22f2052cadb81f3273a43d41238d8921ba2c5c6b98f57269600dcacc8db3153a58b481d8e471cca416c92b910b213a55843f290451f3e15a46015329b0b21cdc1f7912327de4f444468d492376024412784d72652224cc93987f1bce35d444a921709760a94a0e9862a653538c4475859b0b24ca4b1d959d23764a42994d329111558ee446963b2f92) (q (ReplayFast.packedGroup 2 0x35c496b8d49112664bc4464d71911e35c48188da929264b5ca7d8d491126616444a92c51e3a428c39187211b2e093c26d8fff242e4d64060910f21e94d66446888f1ae240c46d4949325ae53ec0488d491126616444a92c51e3a428c39187211b2e0f0412784db1ffe485c9ac814b1a8e07ccb61909d21de) (ReplayFast.packedGroup 0 0x1122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800240000004000040000000004002000a000000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800240000004000040000000004002000a000000420200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800240000004000040000000004002000a000000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 85, 87, 101, 114, 154, 174, 202, 205, 219, 235, 250] 0x40008000800240000004000040000000004002000a000000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)

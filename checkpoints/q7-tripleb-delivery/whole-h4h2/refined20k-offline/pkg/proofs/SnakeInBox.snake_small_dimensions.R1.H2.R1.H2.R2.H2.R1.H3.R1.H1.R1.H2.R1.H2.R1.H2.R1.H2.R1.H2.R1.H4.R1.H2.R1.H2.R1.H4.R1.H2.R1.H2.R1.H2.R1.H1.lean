import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c15d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a473869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe3dc037e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11318d) (leaf 0x141852))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe0dba372)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb4561234)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x101dfc260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeb5cf252)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1005f925e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10a163) (leaf 0xeedd63aa)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd5da4346)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d452825) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xce595242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4781f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63d479873)) (.fork (leaf 0x16224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb2362)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1318b2)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c428831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe45c1380)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43a839) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10114b) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2444788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1121ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x112a23)) (.fork (leaf 0x1422744681d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xee5d5254)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452825) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b1360)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d86d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc3d802fe)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf025c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x106605262)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2f45682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe65c5250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x130830)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf3de0258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd219c32863)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c43786d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102151) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x124818)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a5) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x129822)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc05792f0)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e460881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12681c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615428)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x15629c51883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x131832)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622b44682d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x12622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x120810)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a869) (leaf 0x13a844))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10f1ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x16e2d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645488))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbdd742e6)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d875) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f2fc)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef3dc)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a824)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63bc758ab)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10c16f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10c163) (leaf 0x12b826)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd65a5348)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10e615266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1141d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeadce252)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1962ac45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394668c5)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e434859) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10914b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10716f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12f82e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x107163) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x102dfe260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb224a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10de14266)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43d85d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc4581300)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6d05a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfbdf03de)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4d88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1101a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2744681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124898)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1298a2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x14e29451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x103e00260)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10215d) (leaf 0x12689c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134838)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x32fc4f38cb6844b24b431a891e84471c243b442218d1e1a340ae421f8f3e267a10ec77f0f12139c10880b30f2e267a10dc0a9016508663c48783013e139c05942118f2a084210bc65f131908564438872842736a41e08daa84231e6c059420f8a82133c264420d8f6e1424281409d8a7e15040574083931214642c480830d0902664c6892f0cb5023e04e8099041902364c6808f011a196a106c7cf146e1f5a105c2070d3605fa104c6571319081e34e86a102b9080e68c88011a35080648b8a37123d03ee14f80fa83ff0abc4c741fd9312162c03881fb8b2e02ca0fcc569130d07ce3a4874b015d012e025898a83d3208c4c440719312162c038858683c3214c4c841df9b5221f46d541dd8ffa200c05941d783de04640b241d18b7616f44cf41c59be224c46f941c3908220fc05741c197662f220dfc5190d0903060608988837b0f0c4ce41bb90da28ac43841b9813e02ca0dbcddd0192377a0dac9d5039106ce0f58192836336a46d58887111202ca0d7c0b3035b1c243ec40818102149c4c441ab99de3402062cd5f018a35820d2cdfd034906a63878990834f263c15082e28197032c70341a5819638120d1c68d0d11068629f8502833f0b944c7419d9182290445f419b8ec228bc3af40cb9c02032c7014197832e26220ccc96512f5065e2c38a0f0b1105ee0bd8986832b27a417241938312071a0c6c083012602ca0c1c2e3131d05fe3c6878f133d05ee2b18a0f0ac105e6393899282ef0b9c4c7416b8c8e252c33f41698bce02ba0b3c0b90b9618142e2416583a2275c0e541638d3205720b0c78314561e1a0afc843108a02ba0aec7910f1602ca0adc567130d05563f7815482b30aac15680ac82af028c3ea81558fe602ca051c7d101461f520a9ce231c6503be0778c60829f03bc62f414d81de31720a5c0ef18b505260778c5881ab03545ba413981aa2dca09ac0d516e104ce06a8b6e826303545b640e181c22d9a096c0e116c9049e0708b62824703845b0412181c22d7a071c0e31691047e0718b46822b038c5a2411381c62d0a088c0e31681043e0058b3881d703ac573410d81d62b92085c0eb15c504260758ae080bb017456340e581ca2ada083c0e51569039e0738aa881b7039c55340d79532035c06d8a8a820b035c5434103925e144c33141018e4a21aa07ec7b9131e0c3417140fb854602b207acc790e4e31ea077cc550002315a076c68b0d1a1a3c34880b30f521eac4cf4013931202ec00980be81d3211c42480ae81c72cf405c8b3e81c32d6c5ae85e9132503765a589c7169903665bb812716f103565b480c316d5034e5948b2715fa270457f400b95d6002c06f80eb1646034c56b8ae715ee002c075805d1646034c5928b0b161a2bf457f8af315ca03b456a40d3962a2c4c56689bd159d002e07780f501d62ba406f8adb01d22b2c0728abd01c6035406c80dd01c2034c0058e311c5e2932005c00b14b5034e0698a6881c3038453940dd81ba2a0206cc0d91521035606a8aa081c7038c55740f595d62bea077c0eb01be01745878b1115fa2bfc5758af715ce2b64076cac7157e26e456040d781ae29d405a8a7681af035c53c40eb95ba02f456f40df80ba03a4564405d81d603b406f80db01ae2a6c54e8a9515122a2c5428a7900ba29da076c0e7155503ae0728ab881d303a407380e3155903a60728aba81cf2a8c0018aa481cb2ac405b8ab281c7035406f8a9e81ab036406a8a8e81b3037406c8a7e81bb038406e8a7081c303840718e2f1c5a292a071c00b14b103860698a6681bf035406d8a8c81ab036406a8a7c81b3037406c8a6e81bb037406f8e2d1c56292206fc00b14ad03760698a6481b7035406b8a7a81ab036406a8a6c81b3036406d8e2b1c52291a06dc00b14a903660698a6281af035453580d701b2389c7128a4281b3002c52840d781a6297a06ac0d501ae38a47138a4481af002c52940d594c2034e4c18a5c801725fc5274009801227ec00540cd801227e400540cb801227dc00540c9801227d400540c5801227ac00540078012276c0054005800a26bc00340c3800a26b400340bd800a26ac0034003800a26a400340018002269c00140b98002269400140b78002268c00140b58002268400140b3930a26044cd40b1930625fc4cc40af930226144cb40ad92fe260c4ca40a98e6e001a052c735000d028e398800681431cbc003409f8e5a001a04ec72b000d02663948006812f180400340958bfa001a049c5fb000d02462fc8006811f17dc003408d8be6001a045c5c3000502262e08002810f16fc00140858a76001a041c537000d01f6299800680ef14bc00340738a5a001a038c52b000d01b627e800680d713ec003406789f2001a031c4f7000d018627a800680bf1314001405d8976000a02dc0070972001202cc007096e001202bc007096a001202ac00709660012029c00709620012028c007095e0012027c003095a0002026c00309520002024c003094e0002022c003094a0002020c0030946000201fc49d001100f62318008806f107c004403186560022016c323001100a61218004804f08f4002402584260002011c211000100860898004803f0244002401d811a001200dc08b000900660448004802f0214002401580aa0012009c04f00090046002801d000d003e002801b000d00360028019000d) (ReplayFast.packedGroup 6 0x7160e282b7183507160a982b5180d054e0a982b317e1054e0a9824917b9054e0988231179504c609081311769048606c8121173d036608880d9171501be102806e81af035c16c40db81ae2c6406d822f165d044606b811102a62c6a0dbc1b703890b2e16581c485ab06dc16a431f85960b5218ecda71b710c6e6d28db88633369c6db43179b4a36da18acd7b1b210c4e6bd8d8e862334f40a742ff9a2e34b217acd151a590bc668a8d2a85db33bc68142eb998e3372174ccc919b90b9e6648cde85cb04d465940ef984a03ba171cc2701dd0b865fe8c1085bf2fec60842dd97fa304a005c00b17810b6e0058bbe85b32c6408840d785b2035c57842d995da2c12075ce0b01d504e670480ea825b382c707411f9c12383a072c0e5174d04160728ba4801703940058baa81cf04145c640e585b2047c09c812d01ce03945ab42d9820a2e4216bc105171d03ae70680ea819737fc06541c59bde071216acded038909b66f5826c859f37a413641b79b8e06da165cdc5036d08ae6e1822a84673704115421f9b7a087a0a7cd4f029d05366a6814c818b352c06282331ab103160628d66858f341c162ccf30583339415ecccf04af32e411ac005194904d663a8134826731c4099412798da049a07acc69024500160038235000a319c07a8c7c800b00146454235846a3262077cc3701dd044e61a8112821330cc0844149985e041a003c2bb0292001c61682571879001e0038c4a8577305c15bcc03056b2fb4159cbd904932f1c118cbb102632e6c090c0d9170d044659680da81b308bc06c813102422d3c595811081b303645bd422f962e054e5768b0080972a14025410d9506012a075c15301d6043470c40eb81d638820a9c153045e043470b422f81d6387a0dbc1b71bb608c46e841b7836e3792115c22b1bb208c46e7422b836e378a10fc21f1bae08c46e6421f836e37820a7c14f046635720a7c0c51ad505360a682331ab505360628d688297052c1198d56829703146b24135826a052c07a8c84829700146494135846a3282099c133026a03d46414135800a3242099c235193d049e093813301ea3202099c005191d049e11a8c9c8247048c09380f518fd049e0028c8c824708d464d40ef81de048c12b8c448247001c6294113829e044c12b8c428227001c6284109829a042412b8c408213001c62741078296041c12b8c3e820f001c6264105820a04d40738b53024d041606c8b7e81b7036c099812302262d4206dc0d916f9012e084822b045e041c06d8105009508762ec898c842b20ec2e7863f04f5083e411831d131104ae345868f0d221a3410e871b0166139c3c18211043d03c605c812b01fe03c2101cd191a36080c124420d93261c6c10a41e985d20c540f440b7816e08320ccc0b5041d002600481988563208c0d341a1816e0682157c1c913a20732156c98d0cc2282432f42a98cba2632153c65b1319000600086fa8547032447a429d90aa264214dc87313250a664358992852f21c44c9429585da263a149c2eb131d0a46174898e851f158c4c3428d8ac2261a145c565130d0a2605e853c850f0de44c84285817203c2032c0b700c902ae0558986805702d4015428387022642140c37d132109fe1bd899084fb0dfc4c8427b8172171213cc857132109de42c8990819b03344b942758cb22632139c58d131104562c789888217162c4c440e7822a042c5988b3316522c9c069827302162cc40698b2716522ccc2ce8b1516322c0c57580e684e7261c0678b1316322c0c57580e68217042c139827502162bac0738b0515da0424115822f020e036c0258105150626cc542427582162bfc5818aeb01cd09ce57e8b0315d6039a138c94b0c8e08020fbc9870d8e144c0ad40bb931207dc02180ba817f02fc4c4426f918628c445d404b80962a5a0e2c1c51bed09b60e28df48217042c58f422f845e2b0a115c22b15a109ae4c6851104d32634347865c84cf374c4728dd484cb332c1468ccc84c72ffc3498c0084bb34643fa8d1a84af30ec0fa8c3884a730345ff89d9180109366658793199909263fd899e848b0b8c4c7424391d6264a120c98d123a19a432e422382ba088c059423f88f6074a11ec2e913c20b8a11dc74709a61d8211cc6050c1602ba0fac1f50dde262211bc1d90391043e0c8818f0159038e306860f015d038605a84c881bf1cfc467876881bb26343308a150cb903564c6892d0b9e196202ec5e50d1a1a0a005c0dd046e035407080e516b2038c0058aeb00ba2bcc08780d3160d002e08780d301be2c2c590800b167508de06c8b8281bb2e545c9823701ba2e1211bc0e516aa04b409c811f81b22e02072c11f046e042c59080e501be2c3211bcb3702162c745898b15166a2ca44e18b26821703945848aeb01cf035c57740e581ae017457a40d7821608dc11c80e501ce012c06b4239845e2b1211bc22b15a5012e0258989152613ac54a404b9526012c54a4007988e001c6244005990e00146444235992a1d0c64b4233846626246a9831d1aa108ce6a888231aa508c66e488d91b95043670980cd1c2903ae70d80091c39037e02e8af901d608ac06f8ad680bb0434118822f00b908c61158ad4845f2afc4c68515158103d607a8992845b263449685d70cb108ae5668081159d08a65938b290b7216cc0594227998a336466d8ccb199a)) (q (ReplayFast.packedGroup 6 0x34a18fc10d063d06de08681b685ab043416a422b821a08aa119c10d04650c561b8831486270dc4189414d86f205320a7c3791a7e053a1dbc3711aed0ed61b88d78876715142a380ae819b204406640e98a8a151c0744015827e00540a243b1815e0eac38187d0875f1a8c34f80b2875b0c240c1436d8e420db21d5c7b50f6e02ba1d4c515131902b61258251015908f611e898e874f2ca42ce8b26874b038c45d43a38e7a1d0405743a18c6e26321cfc68f0a321a0a16dc48508f608020cac2f7032a05da082c8cf1189002e13382db001605d45cb400b820a002a1b8cd6d109635ba133cb4b04ce2d2c07c8b4c84cf264410e8b4c821b099c4c9404b80960dc44c384db02190e764098986873707bc1bd432382da0c8a0b4c9890a32020c33f84e902d10e664a5883d1245033e59480cf164d0a6614c829682cf02bc0e185e702cd0e5e4a68374872b261c2cb84d506820a2e502828a86a314641a843418682261a1c9c7110a261f421c8c993107a238c4a5871b053602a43c4432d842e281419641fd931202cc27381fc84e726242ca851904e50e3e184820f02ba0dac19742af932620f44a588e30bca0abc14b41a18a3e06821c6c991069a233c1a3835a8717261c36a84d902f50cb64c6868d0659085e4c6868d0ba6085a1c4c6d30db605fa050c76301421d821c3c6dd0232072a1c2c27501260aa20cbc98909ce065a1a5c98d011a0d2a035c06d00d60a320cbc9890a4a065a14cc09f05310e0e0ec812503950dfe4c7825906e70c24122436f89ce262c0f7898880430084058435b82ba02cc3858768866b252c19942af812e1a1a004c1d9001106fe6da8d931b39000637f800080130024157898a801300244ea837b13150026004892f1319036e4c682a714260aa206bc15d044206fa004c98f00120a441ae898d06b60cd44c940d381ae034c06d4335861a2624107836f066a0daa1b8c10d0076012a1adc35b1296264a1adc37506e1040e2e886d502050d5645b88b1123105d65d68175175d0b4e68c82d31a3502060588171006b00d40a04009810200244ea81d9039604644c5408183b20abc4c540779b0e3672004c009125e2632004c00900ee02044c542a3823e04e2040c1d9055d01de4c7830903060d7c1ba894b1325019e5eb8bde80130024497898c801300244718992801326344c581d9055e263c17b880f00121e441bd81ef1312139c3c1837f0f0a083c410881900ee0dd42198993107a1c9c49182b912c20204342867f0d161a44430899f1196019c3b141578f220d6a033c067054501de4a5899280130024497898c80130dcc004820f131e0bdc407815706ea0e1c219898d00ee1a141aa898a86e7252c4c9400982ae0e0c1c2800906e624bc4c64373931e0bdc4078375086626341c3807706e61a121c3c98d0666264a0eecd1903ba346a1c2c94b13250e0e4c7830d13120e0c4a58992870726341c1836f13250dce34883728013239c0044383931a0ccc4c9434d932220cc38788cf06990db6381800082af055c4a6898f041e0c344c4852506da26320abc291101e055c497898c82af25344c681570666264a12ac25b04aa02b21c0c185030e02b20f3c1e703950dfe3c18a290f090df6273878286f7076408c81ca86f335044078d4286ef318c3888c6486eb2474520891a86d7083c186816109ce26220d6c68b06d501de0408077057e02cc3fe81ac86ab2634348837310420d544c443738d1e1a2c05982230e12234c46587d90fee267a03bc51100ee1f52199c68d06650dc60c4898d0d1a1a1c2f2899281bf1c3c06f436f91c60ca419740ab8a2a144c055436d8d0a1a3c34681558166055438c87ea86d71a444cf412f9a22349a023c1ef025e071a017c047005d00de01b899c86d3057405987190f110d9e2e780ae86cb07640eb43638d1e02ca1b0c68f05110d7e12d8255021d0d764c7829113c6067a1adc4d706b3235c1abc763144a1d921aac1d903ad0d463478684869f0574059870b01bd0d360f0809504ed07360e389cf0399038626680e086971a343434349812e02443434347919e0d1638781af8ec201ac3b4415782ae055428881ae868313542cb81f8867f1c3c49c87d0867b261c40684d90677261c28986d5051d01f613a807d042d0cde4c8832504f10cd64a5832904420574199c5e50d0d051e0c48320828305044e281468663134407041bb8376264a121c243080e0cba0d1c5e503450cbe059815d0e361e2213cc99104ee09e438585d301650cb62e982a6865720b441780ae810b144415480850fa90ca628c868f064f1a2450b8684864b21e443d80b2805f00bc08d802a864703dc0a242858dce1afa07fc0ff050904f609e89cd027d05c60b6817101610bbe18682ee864307ac0ec811903a50b6612f826101590b1e6948d0d19e233e2162cd831b3d0b066c18d98829735cc6a3814a857b347c69942bb99ea343a15bccf51a110ad66688ce6800b001465d42b3994e32ea0a4cca7198103d60a480f484af301460c4249980a307a11acbdb17dd08c65ed8bf4826304c45e440d981b22e8a117cb891745081606c8b9c838b2e245ce412382460b1c690412382460b14685412382460b0467b4123820e0af46744107800e095c6694007800a08d465e4005800a041c091800718d500160028ca8820f071408382bb1861) (q (ReplayFast.packedGroup 6 0xb3c0d2402d87920f4c208803707ae00b41ea8543131203f40748967007a246401fc107131d00f635c802c806f0f8c4958286805b10441e983c907ae0f544c6863d0d8e144c4068073033200f40ed81d503b2067c0c1828f005a00fc268803701aa0eaa01ec07303321b1c31e83c907a6144c019892f070a09d44c783d707b20f5420980b706fe03f40cf8989014e0be439f8063027e087401e40738d8e18f44b383c907a6144c019892f070a01cc35f898f07ae0f5412081a7050a113205bc513067a090c09f4073925e263c31e83d707aa104c45c88b10c1e18341d5835513260a841b680e3016e01cc1c78244824311445758120809710545758451082e052c1bb804b04ce048c69942b5882a0ad2109c41505d906ae20a81aa81b32bac06c400595d61144002415395d611440a9420595d60812069caeb01a5070622881c0801711440058bd117d1032e10980ca834b084c0d24459882a33aa210c451179d10162288bcc86c71054676433f81c6231a121c80d09b60a3a105c80d067d05fe38d817f065d018e406898b080a264c031805500b21e2c38d817f0485018e4c785130d8e018c1b182450076189c181816f045905fe501878481bb2074274877e8067037401941638416058c0bf43638a8607ec2b642ad861e060a140c68d06c500ce15482ad07c61082015c0330055041e18681a6806f0a0401b803d850e00f4140400788a210545758007056a0fbc08340e189c60382124c2350492042222bc3f1027d0fbe1f78cb68427264c6fc89531bf507de5fc8212831b259c41e891e80c7194c0fb828f00c60632229c275031a0aa207fc0f301fd11465e183a11789113618689888897121423d892084ef0f746d04257932221e413b40f584ae03d2223c2b7057911160f681cc83ff263c14989e5052104460ff8182819f2bac08880ce88870ef46614441901a144c3e7443b8e8a1d1c05744399322233c13b41118222034c1d38b14886f14943f5427b8c1a09ea1b8c2cd0ffa0dc20c0ccd9044e332c666842519561e640c084358212302460e440984d21022216c5130859042620b810881eb105c07a4113882e044a171c41705c503be20b80ee800f105c0034005882e0012083c417020d10b649787d086e30dc405843ff907a238c46242b9931a144c1ff404383d6071a015c04300550066161801905710dbe0b0836f065d10ae49787af1235109e2a186c70d7d019e606821304c6019a1c9c1cb036a0e4a212cccb0f463332211cdaf1b62077c6bf82c0884303e4143441f8bce09ea20ec6350731106e03f830d057110664c385b709aa0a3220bcc2b03c630a2072c0e517322e8220acce3033233821d4cda9075236aa209c8e3132510464c6863d125e144c07c86c704e9103e2d185a9016505ce2a4854b015d05be0b9816f133910364c6892f0c6a036a1ffc98d125e1b5431f83fe88172e141178bb7177205d45cb81c4836b06d40e54409870a02ca1dac68f0d1a0e3a18ac1f503d61a1212ecd231a4a097468282b683330a944c7404980920662170c9870a1e16540fc41998472066216ec2e105ba2ffc6008bf713b22faa188cb1315d6034a0a7c3110629049e0a783148213042409340e581ca2ef218ac3b5062904d61da8d8c826704cc1bb8135196910060998cb0877b04cc657414d9a7605320f1c98d0dba078c4c3429d80a60a72042c08513190e1e406840084131ebc10441018202264a1b6c73d06d90cb6196898c86d71b1c1c3414786120daa027c47b028d0136027804c87530f1c1de4069875225fc034422f85ae08ba0b2c1f50dce0592050c8d70141101e38788cf0ec110062898400880713543b344018e1e24e43ed43ff8b9609d21fecd3902990a7614e899087f7235c26c8760872f1ebc4978635072d0a7619285d305390f462e7827a85b720f416d4209925e18d41e84167809a02ba060c98d041209d2026c04d008a18c40b340bf931202fc4da80c086270c44189413183be264a090c121026207040ba8b96876f348c062c3b71a6e03121fcc98702b627f40fc43f78dce1afa1f9c1b113250fbe66589e719990af615e814a87db11f44c743e98e7e236446243e3927626321d7c98903da02fa080c8e30201082650e820884a72fac1318bf31811033e4c38aff019d084e607825317d62fca0decda91b56084c0de418197fe0ebc600417d82fa06044ce43df80f601921dec3c5132602c444383bc87bb0ed46c543d1929a248a1e6c07f057d0f2e3638513051d0f0e31e892f12450f0600182cd01610efe4978274877b000c05943bb91ae231a1c9c1f50d0d087610e898c845b03e40a1421d8c7a08b207cc0f9043a26420d7c24d19a902963b481af014a02ca063c989018e01d405f438388fe0e0a0fdc59503f50de64c4810b14160452014c0290161033e0698111019e2c4a1b8c0c301650b2e497839281cf099c5cc898b170a05d40738ba1176d043608682ca86230de4188414b86e20de40a5421f821a087a062c37901890b5e13382d681eb0ddc07a412786ee049a099c37702650b961bb82e48773099c07340d98096099c06c40e584ce0392003c26706ee012c00340058096099c1bb800482a7099c0258152820f012c1338377020e339a102c04b04ce0812098c267009604c2090c26700960482088c26700960442069c2670096) (ReplayFast.packedGroup 6 0x8fa205c1ad0d0d0536682825d058e03140a6840a883b10746d444658f22051a19fc73f119e20a419f413997aa2f7c09c898c86db210c1b64441923a28fc48c43d7877a0f5a1e5c9870a8e0f2a181c2f3060607fa06dc68f02e2036a0c6c64712960632137c1d9046e0e841c9417d9226243c45d400f9226243c137400d801e0032040ca3508810046130817c801b0034008808088c733641094105921e0412230c73f0209117e07a8263131911760f181d688b3261c0f1851304e9115e0c581cc88ab06440e64451996e09341594447931e0b6401f419b901a13440cd425397be094a16dc94b05b5111639f8106885b0c340ff42e597d60b92075c80d0859032e06580ea884f261c0bd84d502fd1096087838882fb097c2114035850a05f401a42cd85420b32211c10f046d0b3618682cc884306440c782d887bf0f7c16c432f82ba0cbc2738160879b100466141d19652074459342cd88aa0f3209cc2310599047e08f8138882f094c084440f9652103c59343cb930e203426883ca8713076408c8388880b034c0e243d799860d8e66c83d0847f043c11f43558c5e109a172c98d17aa098c1aa42e3994605260a4824d0731069e4c78309034d062e4c789d707ad04ce4208639031503a63a0854101d104b6171813281df03bc17240cb819604b208fc0cb023d084e1b1821287b30d8c67f43d186c633f2072c0e50841044e611811286872ee4202413f827e261a141c283130d0c4615083d083ab105c4c740db81b6075215ac3d9131d01260208048853b015c14e42518622263a07fc34301fd079641782b481ab141c06a411b83ca36aa015c251005504464c985e7022100ae08d802a816302c46d4441d910236aa1eac98f05420f521e5c3cb130d037639280dc8513146c144441788f6063c1af8159048907060e08230882b083c11e43f988f60fe2031c233043e018a205c3dd1b0e36846ce8db31b5e069611981a487f306242224143828a26c40a140e781ce101201dc03b06ad0f8e205840487b3091c1b94311854211ec1bb42cd84c6302210ec98d014608741c282cc800f262c5cc8175000d06560ca898e819b258446986db01990a0e0fd809d03f109b618880cf07362bf20b1c7ff02c504164198104834b06dc10f80cb04da04b40d280ea84ff264414189c504fd0e260f781d285331c243c58766852f0a0433486650531058e4c6816307120aa204bc329066602ca04ac98d125e023414b8095012e02621ebc30906be069a08bca0b00b9027e4c9871b013e0a6a07fc11701fd0f56186829087a704d46d043d18a86113411e437786ee263a1e4cccb0f3a33321e0c1d713150ad631882b4816f332c6668425016d0eee0f1817a87232e144c58b9902ea0e42054c1d9015106be0d7845885a332fc1cc42c99a32346c16482d1133902a601c8456813f02a404f43b59842044a1d8c30d01f608f21d6cbb708090e6666a8458832b091c0ca4391838a07021b9c373131d05f668c8d1b050a0b44164817c820f203408340b1816236aa1c5c1c117c10de60e0823486df346468d82d306dd0dde186823c8377179444481ba86eb087c1b8c26d03490dbe401837086ab08d407a42439256090a161c70f0871042660e8108805307045f08bf280330b0c00c8028866320a408240b1878a0f1c058410782ba041a167c4d50ec5097667d8d0d19e2097215ac5e707a1075615482a703c6075213dc70f119e0b3a0c5c5c90bc609ea07fc18b01fd081e103816284cb24bc20e41e193221c3c467893903c100160028007056a099465142ed907a259c4a483c2859f174c42d42b385660ad206ec1f301b90b3604280b2833f33c42234177833e27a40bb40018e2e0002151c73f077504460888992833f204c0cf41fd841e0c340fe4177902605da105c5130415018e0db826d00c50a1616980b104e734641668d1a84cf20340ae80de83fb09cc0fe42579a32346c16983c103b9068628481a084871c3c3e8422383c6073a0b4c9910e1a095a04fc09f029504464a88100805b00b44c7410786ae13541114033925e2632016c107074200b41eb83d907aa104c08881990f6e1ed407e81830066078c0da81cb03ea05a2019c73f07ae04441ea819903062634289810707420f4c1e48413006626341da8992822326344978111045a264a0b4c73f041e264c157894b02d20e3a083c02d07b20f540e4898d0a2624bc0f181cd046e0f2408386351319041e13a880d020e262a120c199075908b631a894b06e904fe1fc81f909b604fa088c98f005a0f5c1ea822d074210fc121899312962634289892f07a60f241eb83d907aa104c12087b70f6a03f4088820f06121cfc1da839104cd09064c9894b131a144c497883d07a60f241eb83d907aa104c1cc80d5116a060c01f820f06120ed41c8803306da0902133c0330483078c1208392848700fc4c442418bce023404e80af03f613a41bc422d805a0f241ec83d5046e07340e4898d03c624bc289880d0182041c4c5417f82fe02ca10ec63f0c820ec20f3c005056907964408885133d075607c814482a305741b7414b8f0a280c3c4412399f63432083c1c903c6011c0a88989071605ec26d822c81d313a419840d58c66068205bc7990165029e0ea81e5039501ce0ea81e6809733c4025406381960694151403d9326364c6ce8422806f)))) (q (q (ReplayFast.packedGroup 6 0x5f4209405d80ba06440c580ad196e328c1268cc3195606045cc8391197e084c1728399073a0f6412e8d11018a0bfc1638d8706260ff44c983dd07fe368c18e81a5011e056407b833304ae067a047c26317aa05d460a898715fa0e9c289804b01821174589405d846e11640e44011931604644c7847b120e245451b805d0e86098412f8259049e0044236810f130e07340e4880d131a07d40f1851306a20d2c0bd815d020e135444f8409011e052a02ec98b0006241c48a8199131e11ec08c81b3131a060c04989930826179c1cf80238e7e0e3c2328019822e03fa001c98b049608e40cc87af0f6a1edc51b890f122a244c48383ab00ba04644c9843b022a046405a898f08f608dc2118159086610f4217818b131a0d4419984e911c605741f4838f08c203fc3c282451322000c0bc802301ee00640854115930e203404e84d105c2264c4c7847b131a05fc4c3809d131e2634289801f022905fe28981a70306007c107816503960abc4718150822b261c4c6851308f607240b28191031e0d2c056880d09a20a64141410b932609fc041c8e30661017612583ab131e241c4898915121e28dc3db87b50332264c02e898f08f6024a02ec05d024a11ec46c83ff0352261c1d181d90022238c158898d02ca042a02ec4e91326049405a898f08f6238c04181f514160e0c4c3898d013a144c02e811508f6097c08781cc822b00fc0f9809f03f604540d182fb02fe04fc26580f9052e0a9a08ac1fb013a0452041c125131e11ec041824f0022261c074880d09a2027417082af114e1112041c98f08f6264c47184e9007e07cc157809f03fa263c23d83830562020c0a841fd930e02740fe8182803f2034268801e8497263c23d898b023206ca11dc98d0a260a3a0d4c3eb11b20ffc0d4819a8473244c48787b70f6a08e420982a282a71f143e3823a8267054c22f40bf8ca21a1a00dc01b12ce1cfc35d8354804f203c1ea4015877e259c09983cf028a09f401380148037006c4c54027804e0a1a010c991125a20ac01080b3144e0a72030c0610efd01d60ba898a802f262403a8017017d09263d782ca8343192c0d041f992a210da0eac80d0805068e107829282ff0a2c0fc40cb823e120c065413387b600fa073c30d053e060a019c0330fa9019617382e907de330a017c02f1626034c1f1839100c900be0178b1501a60f8c1c88064805f00bc57f80cf07c60e44032402f805e039c0328391059a1b9c4c589930742263c4c689d7049600fc3a188e304920624194813302ba05fc26a81d510260f52099c8e30dce068c099851f0afe160c05787210efd0756471815d04b61d8c2c188191042232c4698326805f039c0328391019e2bf44c5898f061e00bc0ea41c5819e0712155c711050d092e0678afd05ee00ac08782ab04960bba167c15d059e0d6a038c4030f22135403842cd982a01f4084413997420eb2032c98d17aa04e40c48064858710b44c7429588fe03f2050c4d901410a265fb8c0c84f332dc12682d084eb264449582c284e32644414832501661c2c21c425b8e7e0cba0b5c4e702d5018603087888433143c10c425383e60d52124c60f01d100b61f2802d07c108662ca87f30511074e184829482e71344203415983ea1b9c1bd410b86a20db413c834901ae0862038ca270ec501b6038810b00da02ca0a1c987067a1b542898a0f08cd03fe194833301ae05fa078c64707ed01f60c48079931a2f54129406f931a24bc28982a880cb2fac1318248803b238447381ac8037264c35c86a9024a01bc23c801b03d606240e9832103b6261c2a18989131e05cc3a18261049e01f416c815900f20194078898f130e150c4c4898d04b60b340a1801d00d103c64c78989060a07fc01883ae80fb15142a3898d01720d4c07880ff076603e44c88705065624b403e829d04ea05742a6854f0ecd05ce03784790036062419089870a8600fc4c4416b8f220582049c98f04b2069a00dc83d129601bc23c86bd024a263c150801b00de263c150883d129611e435c86b30d760dfc0f48271131205cc2f3841f02d61a1c2b985750a32024c0ae873f02c1006e4c385430a8e0c440a18989007e097c130898d021e08fc1e181db075602e403d83df0062006c0344271931e11e401f8421071101be41e827080d30bf4034806f060109c635e827086db1e441be4355907a238c45d433f907a238c1d24225906608920b6c46f0ed1050e2a1844d03fd03de07b816d02850cde0f186c703910bf640782fc82bf01140af427b88f2111a06ec93904f5010602080dc86070c0c4c742ed8dce0d5212dc7af05d900be12d802e83d31ed41b640cd925203320adc2fb03d104fe0ad81e3027d0516471833e802b09f400a814480432644415892d066d005600a8020865b2634496832c84d309a44c6446f93fe1d92134c50d04d111a60f68381038d037647180dc864f06b43178326855b0ab44c743bf88ee263a0a6c31702990afe69280c4851f0efc4c641a59b2636246ce803d1b6a0692076c4690f4a03b200fc1e303b20a3a00bc01f002e0afa228cbdf17f2019a161c2c3132101ee4c4830d05b201ec05f44038f22100a08dc11b1b510e76651845085f70bec1ce446d8702010a1ffc73f11b20f9c1ff446b931a24b41534469835a1e9c0764467930e203426c828c82bf057c20f423f83de) (q (ReplayFast.packedGroup 6 0xe4471808f00360e6c4c4896112ca076449780ab045a03dc0cc8414801b24bc055822d033208f4107812b013209bc07c8087015204f41d583f509d205a40ce816100be01b2004c16b018e03fc678892f02ae08b40cc800902b6003406e8d7f17aa238c0628d05016e32dc1318beb002e002c65180ef05d606ac1788d2f0626055c5c2804100ce00441da811d025e0ff40ae8055081e2f7c20b80cf19f202e41db8d8702be06fc089811f006e08cc1158dbb1b5e22941628107057a2bfc00382b681af0e6c5898b850082067a004c991148207842e788cf04ea24bc1a6898f003618d400488ff07560d4406b84e9071a0d5c0ad84cd03721e1a0cfcbd517bd03764678345069e0d2406e40c5903a0312073c92f0c6a252c073418d996e328c22180cf02c9032e11580370195054e052883d125e235c116894b009a0eac100873f09a6054c4b2896106ae03b4206415391ae054a0b2ccab011601f40bc40f782561032061cd8702be06fc119818c814b059423d898e806b346468d803510061f0406180f711b202920b2c73f011e076408c819f000618d44c782a102ca002205cc26317d60aec15980b901e905ae0b58019065d0406232810081930b240648202834736ec11941a18dca1bb44cf41578e7e055a0cfc08f06ca262209cc1750271024e0ba809282e30c6c0b8418d806e047c0db81818636364a0bfc3b70466361c0df41599b0e05620beccb7049a0baa0bcc31307fa0c5c13b8171824236cc08f8233006d05be1608db0826b04d418c415f826a368a0aec3dd063105661ee8da2829b344c69441459a220bd20a0cd111a51002e00582de827f002c16e41219bce0c7a089cde705a900de6f38036821f0bec2428290818f0ca4089405d93fe031a024c10f131d011e02e804700910186030809f0165024e04983ac819f328c06740c586da0da201dcd931326341412e82b7018a361c6ce81bf046606dc08f8371043e36bc01e8da91b5600ec15e411d994632dc12683d6822b1e443b540cf995609e2027c04f073901f668282c700fa3442045cd0505ea3444678805680fb01f4067808a8177262403f830d017500ee44483c704ad003600682d304e60a141b7817101ee1e440a088d90075044e6d5841d03621e441b6814b10322174430840a821f0c341484109996e0f34084410b995a32fc0d7405b849a079a028c05100a602da02cc05900b602da084c24d06c5034e06980c4820b2524215408f932604140478992820b24bc0c64101929603fa079c1c1016902464c9872511c60a6c048810080af32ac02b40f187160702047c9670006099202bc07b011d0086029805700b60082073c2010006248a072c01117ae1142071c1f50dce071a070c22304d10366406824281a7341412e408988c6033c044408f86c6023c067c3ef197d013e02780f48027262403f8012818f2634289892f09aa134410e40c18542264c152898d125e08b2023c04706862e640e240bf83de071a05ac0b5131902e61bc8b99080902d61318434815b262458983a70409026e0ba8378808301041a18b99080901d603a838a81031c3c49c80810415024e00b80d8811f336c1e8408b99b60f62044ccdb042501f666c83d880cb1004032407b8802331203cc3bd00c901a60728be280cf03945f2400b81ca002a02ec1210461013e0908234809304845f04047819e08ba022c0cf05ad0106069822e8063039c4c740278f6e0682011c0450081006e242898e802b1d2c00a401781a60b5a00ac4e9009100465f582630511003e34782188007262c0cc87b50f6e08e400189890046005c22784490862003c1df8047121e28dc489899304a210a408e898f061a241c48a8145132200c400d83030586031c17c81d902de005400881408037038c4c988e30e7e231c46c8145077e009c00d898708220a1c13e8711037608340ea80b3017a143c00a813f03c6114a018c0230006262414a898e802303cc00840178f5e000c4c4800f00460efc023811d131e0c340cc8251052a07fc00b825f04c22634212823f021e0f2c0ed83ab017201ec1ef803100d1011e22a8047031e09ea011c00f04722e141dc80e50016000c58a80d307c62f9416e87af131e26241868915121e34bc6828a37033236ec01187b50f6e243c0274023982a0fe4011847b04a22fac65b81cd007e0a446518bf7086600bc03e874305f6093407780671956263408982eb197e0ef44c583910732089c1bd81d7002e0b941ec8213130e078c1ce8d1100de09a417f82c70d1a08841c683fd01be0ea40938d7f029a364a027c9930e7e0cfa011c98f08f6115a008c09b00f5003e001898903de262a001c9930006241c48a890f0f6e003c1d5898d0c1e094c1df88e303e6006c4c786e713160bb40498987009e038407f400f931a1edc48780030f6a038c00887b7121e245448380030f6a006c071800f131e013c4c5401185da261a007c6e701e2179c05f815e800701744c7847b034e264c4c6805d0022262c08c8003120e24540cc88e3001e022c471898f08f606cc0c1839f004501764c6874300220174082841280bb08e45c283b901ca263c23d898b04da0f8c5f28bd508a2002c16e8c15076a04b408c81b300f20424200806517be2fac5f980111b76000c05c8907122a243c69787af1a0a28dc4c88d7f00ba1d0c00880030112) (ReplayFast.packedGroup 6 0x19c09f80ef05d62f5422883b50886118c5ef8d05131201040a180f300f632ac067808b073a01f467d8d0d004226344c3800b074207a4406870f01be233c0cd80188027002c1d0898d1326261c4c78007030e06144ea898b125e144c40682d9002603f41b58441070a021402140138016261c1d0898d132620f4697898b02ea0464038824d196e30546518afd008a2e6409c8067027e03bc1758bd508a20ed4221846317be24bc28989890082050c079807b1956033c045839d00fa034c1fe81270026002c1d0898d1326261c4c481e9101a1c3c06f88cf03360062009c9911afe0f9c6c38d9302be06fc6ce80131b5236ac1e28889003e02f406d40198a26088401383670131001e00c898d132620f4073896500160e844978d2f045a01c4471873f130e03346dd824d196e30546518afd008a262c5cc813900ce04fc07782eb01ca0ed4221846304c62fac6828513101a017403681ef06d62f541c282a904d62f7c1108691088a109c20b805b11962c5465580cf01162e140e8807d000e048c010406d930e002c1d0898d003224bc4c9822d107a039c02e8d7f1a5e36ec60a8bd500d900664c9898b00e226344c3800b074224bc289883d045a039c45288b7010e252c00c80e9088a0eac2f3839e810f26240f7836b070a09ac222405f865a09a402f407b931605d45cc898713120e9c5898b85182a2bf45ea813280f314640434013826a004a038c98d011e01c4005898d1326061c0c283a10312263c12a892f045a0b6c1204071931e002c038835f13ae069a038c98f014226344c380cd125e0e5c60a8ca315fa01144c58b990272019c09f80ef01ca0ed403c826317d636ec0ba8513101a002c1d08d2f015a12144b289931b2608b402e8d7f013607bc39f836b17aa01bc1358bdf0d1603b420b805b19562e1403d8089038a0de407a82e302ca01c41f9409b930e002c1d0898d014202b44c9892f045a01746bf84851a5e0e5c60a8dbb17aa01b202eca41125e144c38788cf00ba173c0f2885b116621ec04d868f08d502b64c68993107a039a02ec80d0f6e0172050c00b03160284241898d00160e8449788af1326252c48d898f04b20902050c98d132620f4073407595fa261c0e2820501422e12005c00b131a023a005c00b131900364c481ed001901c620c811a8017002c41e8992803f1cfc07388a5020d002e038801f0c6a002a038c0710c6a263c16d899280e301c44c581eb039901c669780710162262c08c80bf1946305457e8045173204e44c3898900822c4c03a84171956019c00883b5196e110c067807d07fa35fc126813f01de01e4231808b06261cfc00f8635019a07340718bd50156361c0af81bf1326014c05688e302a22084063815d0226047c01b822b1b5e36746c940b19316263c4c38119017e26240588dbb04b2203419b82410a2602e2058cc151316046405f801f1afe34bc5ea806d95fa01144c58b990272019c00883b502ea01041c58417194604fc0778079195601ec044808b06262624589826317d601b407a814900fa0ff406180ab930e0e9c1318beb19462bf40698143170a001a038c98f00e211fc00d8083132501c64c3880d1316261c31a892d119e1cfc0388119066e085c055835a810f14342ca836080bb021c1d5401f803e259c0584043914a111200fc01f0232262a00fc98b003e02c41f68042803f02c41f6801f039a07bc4c5401f803e04644c5401f931a02c41f688f9122224044c4890f130e03040758513101a1c2402e8341003e02cc0e781f5069501764c3880d0a26283c19b805d051903061a881f501c1017e467805f059d007e0f18513101a000c497801f043902e602e817a80a718d44a5811706690066029873f0c6a252c4718018816326344c9883d01cd02b6071832881570cdc13440a98a260242041c73f0105029609b813b05560fea050c0a10451026e406870f119e0d1c10d816c8123000c06c4087887605ca03fc98713120e9c5898afd17be024c4c54001815e07cc000406d8082026a030c091022207cc030405f9026012202dc4d906b1015e4c780c105590156034813e80832bf40568986804335fc4c88d930042264a01cc10b19f100d626a811480430c4c1fe8277063605e40908da91b56047c1e38889006e095c0bf4017996e016a009c1131b5e032a006c07f037a0c1c1d7801301a202c2005c94d085500264c9883d01ce023c00481eb00360dea004c0a5011e18d400489931296002c4c8892d044a08b400d898f03320e6c15a837306f60c2408789890e8607d401088cf06520d14138400b932620f407380a51326252c41e80090c6a098c5f5808f03b2046460a801b0736263c697898916260c241bd8017014e06540fa81f10016328c678832901de24bc1cb8153045a34145c281990082043c1ae873f06fe019c17c82f31b76035c0088035037a105c1da806500ae06ac0a2812f07fa049c6c9863502e209dc06e8d7e8013029431a808f0012264c41e88e30e7e24bc073822d131e006c0cc837b073609140fa8101131100264c98009107a039a004c0a50c6a023c00d839b1312263c1bd81f513260cd419488e312962c4c08c8a4112c225943a181d902ea3054004808f014a006c4c7837b03ea18d44c9833507362624471894b148225844b2874303b2046401c824f05ee0034052898f05ee))) (q (ReplayFast.packedGroup 6 0x1415b83d30636005415e8d1b03ba1efc3e08034802f26344c9883d01cd0056020804f023e00dc0248daf02de04c46bf4003802a264400389870002263c23b824f024a0ce40168711131a000c0754015931a02a44c34001931a000404740138e4a238c011895103860182000c001072e0004009898f0f5e24bc4c9883d1292112c0038247034d004e4c58001072e001c0098993107a08244b086350f5e263c1cb847b12a21c944718119000e261c40e800f0a4a07e43f787ed0fe2094400a881d09ce065c3c0879f034100560aa828100a60c540c9401384a22622000c0170002001c4c78247132601344c3883d125e039c00d80571312005411687b503320eac04e8013007500564c78309000e091c15081828003264c00b804d000e261c41e892f01ce006c00f8993107a039c4b08965130e005c471804d000e0944001898901aa00540f9816700021c8400e814a803f08b40cc83ab06ee00544c4401d8c6a007449786d50a2609a4206801f0811005e4c78993000e005c41e892f01ce08b400d8025048e0902012c0171326009441e80e70036001c497822d03320ddc4c48987074e01ec589898b02ea2bf45cc805b008a019c5c281c5004e04fc60a83b5025a098c5f58029086a01946828d2f19e232dc0848039005e34340a083fd024e001402e8d7f03be04d4019811f006e010c1e98d92800b05d45c28c1515fa2f540024017931e005c23d8007048e0a841848182802f3414678898b02ea2bf45cc805b008a019c5c281c5004e04fc60a83b5025a098c0128beb005210d40328109005e34bc4c7800704a201ec01c8d0d02820ff40938cb7130e26241d38b1308f60464289899300a600ac1f880511afe2f5400b8005056e05640c08031057a095c0ee880d09aa0eec1914031807a012c0188d9302dd014604889868057261c04889908023264c4c38ccb199a014402c83c9016e1e8404b801100f100964c78993000e20f401282470612017c49780e7045a006c0cc8182804b262c0ba8afd1732016c0228067170a0714013813f182a0ed40968263131e2f54078843500ca264c41e81eb0232341469789870a2633c4003810911c600bc012898b131e07ac08c847b0325009649780e70c6a08b400d896512c206643db8025005601ec01c8d0d02820ff4093836b036a029c11e82a903b6083c185868b0cda04ac06488b303e60edc10a8d7f00b9017e4c581eb023211ec0c94025931e262405d805f030a009202fc98f131202ec05f81290049001668282bf056e098c002402b8232263c1bb802b053e11a2009c2fb002500e665b803880bb05640c08033023e00dc0258d9300ed00ee4c7824703a500c6018803b023d016e02281391315013e6da8112809736d40d140499b6a08aa021cdb3034501066c48d9c807b361c162403b9b760dd2019cdbb024100c66dd810c805f06ac0a24027871607da002c005002d00060e18000804b0ec44c74021825a05f200fc2110f3e06b2009c013130d007631a868d0205006600a82b90755004e267833a801b024c4c5400b97d6098c0f34007800e26340474007930e002c4c68007001a004c1d0894d0d1a275c4c581190a2601bc49781e3011a0e4a009c00d00e226340058007130e0064009844511b2234c289880d0e7e0e84217843d0f5e0924143803301f21fb44c58099047600740f180c503ae262200cc98700160e844c68007001a1a3c10c898900de078c0104013801a261c040898c80231ffc0d0400d8026007c697899300e2238c6dd8007121e23e44858901001610f421f842f049a32dc60a8ca315fa01145ea805501de0bac4c6818900d200441da844308c6098c5f589d70742261c00c8049102600344c88d7f004e2e140178cab019e022c03e851306260ff46c98025012a09dc58a818119e2028c01d8229009d009e39f80a50041009603888e30e7e002c003818913ae26341d0898700a6262c04f81ef06d609a412d80b30afa0e52006c73f001a078c1e0402183ae262a00cc013003e34bc4b28dbb000e243c47c8d0500e2093465b8c1519462bf4022800b17aa015407782eb131a06240348011076a110c231826317d6275c1d0898713122c4c03f83a7082e262c5cc8cab019e022c0ba807d01560ff40938019028635fc5c28d870096057c0df818100c600f200fc007132607a4009800b131a261c487890b120206240c78191074222dc13d898900a6035407480af0bce0e7c00f40198a262034066832d04ce037c0b18386802726344c9883d01cd0036496805e800f001c4c68993003620f40734007800e0e5c4c640079326262c0ba811900e2093465b8c1519462bf40228b990272019c09f80ef05d6002c0038bd508a20ed4221846317be06144ea898d125e261c289880d0742263c066873f1a5e004c6dd801900e606d41b581db070a0aa401389911afe00344c68071130e20344c980cd002624bc00580070742144c4ea898b06d60aa401383851b7634bc0ba824d196e30546518afd008a2e6409c8067027e03bc1758bd508a20ed4221846317be34140a1817b170a13540e281dd01e60bc465580cf00fa00846868cf119f1003658a80bb00ea0e0407d8d9301e600c4012818d0836116c00640278106037c4b282068033004c6dd898d132634bc4c5817500e2093465b8c1519462bf40228b990272) (q (ReplayFast.packedGroup 3 0x164c68005072e000a002c001000e11e4002898f049e069a002c0050f5e000a002c993130e000c4c68989103a003c06a801280070014001898d125e00044c98007131e093c14a822c800b000c00b801b131a24bc0008993000e263c1278005048208b2002cafd008a2f5402a80691626261c4c483a7001a11444c6898b011e30541da8021196e000400180171a5e258445288b51326238c41e8175003624bc2898d0519e2252c31a822d033200645c28047016a04240178b9900f600e4686814d07fa053c6c9809f012a00140038001131e093c4c3898d0a26264c0f5817706d608f4204806b028d00165f580110016) (ReplayFast.packedGroup 1 0x26340008009131500064c680010006264c41e8635020900064c780070002093c0028479007d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000420a000008040000000000000000040009000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000420a000008040000000000000000040009000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000420a000008040000000000000000040009000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 87, 102, 174, 183, 205, 207, 213, 218, 235, 243] 0x808000420a000008040000000000000000040009000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

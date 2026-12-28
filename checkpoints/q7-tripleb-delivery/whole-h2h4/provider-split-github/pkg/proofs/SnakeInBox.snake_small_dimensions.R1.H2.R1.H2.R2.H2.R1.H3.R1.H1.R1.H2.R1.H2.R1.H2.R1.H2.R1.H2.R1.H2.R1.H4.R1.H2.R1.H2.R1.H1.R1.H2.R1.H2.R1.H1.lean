import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1c634c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635469893)) (.fork (leaf 0xee1d439863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1181ed)) (.fork (leaf 0x1722c454889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18bf102ae)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10218428821) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101b1) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc35867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10115f) (leaf 0x15222414809)) (.fork (leaf 0x1822fc5d89f) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1722644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6b056)) (.fork (leaf 0x1762cc5583b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x121892))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431823) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19431845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10f1fb)) (.fork (leaf 0x1822e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b5)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x17e2ec5583b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce19431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1887092ac)) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b435865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d638c5586b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x11519b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722dc53837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x12689c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d22a453889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62ec5589b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10d1fb)) (.fork (leaf 0x1f22e45b899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2d452895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18ff1862e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622a453889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x73066)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4c821) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1a432845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1161fb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x116a2b)) (.fork (leaf 0x11718d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233448851)) (.fork (leaf 0x10a16f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xde19c17827)) (.fork (leaf 0x118a2f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15787e)) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x20238440861))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2dc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10716d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1da3946686d)) (.fork (leaf 0x1722a452889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844f821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a631c61883) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16629451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1722dc54839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18c7112ae)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21e434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba1540e815)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219422825) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d44c839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10815f) (leaf 0x19222424809)) (.fork (leaf 0x1822fc5b8af) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15229c52889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1f62ec5989b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x202304588a1) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0x19e31c27847))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc48831) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x110a1f)) (.fork (leaf 0x1822e45a899) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xee1cc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10e18d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x10e1bd) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5a034)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda19416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x188f0a2ac)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459833) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043c841) (leaf 0x12c828))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b875) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2cc53837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2e45a895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1762ac4d83b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722dc5a839) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219431845) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822c457831) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15629c51883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f43685d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1722dc4c839) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2b3)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4e01c)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2d459893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d19b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1a433827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x79072)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437831) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1a432825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d454839) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5d8af) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21a432849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10c16f) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1578fe)) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x122894))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a632c61883) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d921d5c90d07550ed65d8890506ee2d4c1bc876b031207e21d9c82903dd0eae48581ee874f05b40c681f8873f05bc0fc438f905222ea1c4c423180e10921c3c133099e0682191c323175d0e0e48881ee870318ac5d8437f85420a6c0f64087810e18545d7437d9766107c213807308a607ca152c2ad05490de64a881b712ad0dde5a9876486eb04cc2204373976e1c8c1b7cb2716210d9e35586f086bb2ec4416895086af08245fe820486ab2564630895686a32c9c595835a869b2edc58b8c7516250d2e4fa89f703dd0d264348ad111750d1e5d88331065a25445a78bb6868b152c291432192c20c821a1c9a3133a2f0a19fc3ad072a0c9619b833903d90c8e183892f064325940fc4305975a0bfc18282a5854a07b218ec6fb18861bd218dc54b0a9a1daa18cc0e901d607ca18bcb3d164e14aa18ac81514b2286a184c8f111ea07ba020c041075a2e9a183cbaf125607544974305975a2e9c17f83b903da096c1654303865e0cac0f642ff974e0ee417ec08101750a3e153828e85f72e9c1dc808701750bde19a833303d90bd6185831103e50bce812903485030a0474742f185023a32177c2811d15091e1238da685db091c6d242eb848e368a174c2471b410b6e1238d9e849309246cc42d98492365a16bc2491b290b1e1248d92858b09246c8424d849a35f2161c24d1af50b061268d78857f09346bb42bd849a35d2142c2851a450ade1428d2085630a1468f4299850a347212bc2571a0909c61388cf4852f09c4679427f84fe339a127c27f19c9092e66b824b049e332214ac24b19890a4e5d085c682432e7c0904089973e0222020c615008109ae135881d17650a464188a46851f0e941ca428d8df630c437c4041974e010405d428b8d4a1be2144c6770cf22f0a029c053009e1f84331428781be2ea2140ce8300023a12137c08100f509b64fc89fb03dd09465688a50849b35c41128d72849336343588d8e82af36a40ab8daa848f366c11d8d9c8017349c0058283050a35641238d151a4634cc0058d5b1a72350a123cd4b1a92342c5f38d0c80170a1c14482851a4a0a0c68b82811a1209c467d826f04920934128826d048e002c81990311915002e0058c98848f091c653426d84da32c2128c251197d09361268cce8493092466f426f84de33b2144cd271a6d0a1e69c8d468497092c65981ff1969092e1258cb6850b346411c8d1a8507095c1408d0684af0a0c1428257049e092c66c8cdb19a6331c6648cc3196e044465a428584fe33a2141c27119ed0a06140827f04de33aa140c27119f109fe670800319c509c6677821719e109be124825719b90926126824919990936128824d197909461368251195d09b6136826f206240bc644426f8016325a136c2471949095e124824f19950926126824919750936128824d195909461288257205e40b4643425780163252128c2471945093e124824b19710926126824919550936126824f205a40ac642424f8016324a126c2471941092e1248ca9049609348149027190109360058c8e8497091c64e42498492092c81590291905092e0058c908493327c123cba31935002e5cf8c8c80130024615800a848b0024614800a84830024613800a847f0024612800a847b002460e800a800f0024600800a800b00145e98006847700145e88006847300145e78006800700145e68006800300045e58002844b00045e48002842f00045e3800283ff00045e2800283f32e945d08bbe83e72e8c5cf8bbc83df2e845d28bba83db2e7c5d18bb883d32e5400541e59726002a0f1caef00150786575800a83bf275400541dd908a001a0edc843000d0766420800683ab20fc00341d3907a001a0e7c83b000d06de41c8006836720dc00341af8ffa000a0d6c7f7000506763f9800a83331fbc00541978d8a001a0cac6c3000d06463608006831f1afc003418d8d7a001a0c5c6b9000d062635b8006830b1ad400341758d12000a0b9c681000505c631f800682df18f4003416d8c76001a0b5c635000d05a6319800682cf18c4003415d8c5e001a0acc62d000d054630380028287180c00141418bfa000a09fc5fb000504f62fb8006827717cc00341398bde001a09bc5eb000d04d62f48006824b179c00341178b76000a089c5b7000504462da8002821f001c2d98004821b001c2d8800481eb001c2d7800481e7001c2d6800481cf001c2d5800481ab001c2d48004819b000c2d38000816b000c2d280008163000c2d18000815f000c2d08000815b000c2cf80008157000c2ce80008153165400440a78b0e0022052c5630011028e27d8008813f0f7c004409d87ba002204bc297000902461498004811f0a44002408b851a0012041c28b000901fe144800480f30a1400240778496000203ac141000901ce09f800480df04f4002406d82760012035c113000101a6087800080cf0434000406581620012031c0af00090186055800480bf02a4002405d814a001202dc0a30009016603c800080af01d4000404980de0012021c06d000900ae035800480530194002402780c60012012c05f0009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x26403d44ff964a13fa0b2c1bd045215f40b2820a88e72ecc22a847284a7000412e83e904a517464dc89c50735072e0e081ca8b972edc59289e91621172638181b11abe357433a850d01f62e9a296c20317ea081a0a2c23b08aa04a40d1811d0289149e5db852d17fa149a06fc0df01c50de61bc8bb087130e245d9452b8a562eda291c523176d171e2968bb6888311045da45c58e9a2eaa2e1c74b17550d6e1ad8bae8b83000440145bf94362eca2deca49176916ee5288bb48b73292c5da45b784822d922dac005109116ce5238bb48b13293c5da4245848a162205fc0bf174d16c611c86408b5f24c45d745ad92b22ec22d5c953176116a64ad8bb08b4f24b45d7409b87022e8c04d45a58002094a2d1c92f175d107e20f8bb28b43089408a435986b22eba1afc35f175d0d8e1b18bae86c30d845d7459f842e01ea061c0c3174d02ee05d8ba6817b02f45d340c181822e9a165c2cb175916760ff802c85930b245d64427884e2eca20ec41d1765108e2118bb2884310845d9444388862ed2225c44b176911262248bb4888f111c5da44fd8476051211fc23f09f901c600180708b37089434642d385a62eb2168c2d117590b361668bac8b3328745d94597943e2eca2caca211765164e1228b968b23255c5d8458f92a22ec22c6cb13176d162e58b8bb6801300245cd4587961e2eda2c2c749175515b650b8bb28acf2c645db4565962a2eda2b1cb11176d037606e8ba88a4b14945db45618cd22ea21aac3551761157e10b860a8abb19b45d4455b8cc62ea22acc66b175115563328ba88583199c5d442b1844a1c94354868c84ff0b041588d671ad2357c6ae8d39174e03c46a48d4f1a7a349c13f42b1856234e469e8d2704fd129e114820a88d33d242348f4a870f2edc5a8872d094d01260248027070d03860708ba88aa3010c0f944e389c633521f0c3e11ff1153e1f08ff685630ac46aa44d989b23402269c4d31a1d00ee5d6803b00920b322a6c2a705562b6c550453b9756184c294cbab0eee1d3228ece2d0ef638ba28ccf4912ce3d2a045cbad0596022c166450f86060ea41cd450d8e1606e40fc800503e5142673482331ccd141e71d8e2d17fe38ba167c2cf1759141605d8ba68a0715e410545018c1e18445d78ba7075202ea27fcbb3164e2cac5d78267083d13ee1cc8c0f072513e656d8487154113de4b1895f17850d161a28bb689eb2e9c0618bd7017d13ce314837689ab13540a68496846708cc3f48ba889e3084410144ef8422080c276c1c9038e07b21e4c3c707922ea4274c6290cc5139e35786f086cf2b4c1b3436b86d6259c5d744e58daa1b5c0f7444597660fb424e841e850711145da425783fe170a126c6d10d9607ba124cbab0ea230fc3a642478d261d22005c4e509ce091c12482711b1609340058d2704ae34bc69c8d40801734e41418d431aae002c6b744e782ae36d2272cdb71b890b0e0ab8db284e30b0c27282b11aae09c41418d4489cb35b41588d531a92352c6b58d5f17d23572158c2711a72350213fc24b1a5509c612582571a61092e15884e509ce09c413f84e30495139e26c8d0289cb134c68844e399a2178c66944e19cea001c73b44df9d5e0014758440f975a3af41558ebe879b103c5d48f75079a3dda207cf75081e3dda26ecbad1f9212e47e543e187c23fd42468ff287c32ecc1f08ff509423fca1f0c3e1176d0ade80a8245202d0a1680e8009203d0a0e12b8d35050a134c1418d1484af0adc26e84d904ad13762698d1289b333f45d58cff010e2e9a26bcbb11d4220cc75144d39a160e0468644d189422bcc29644c7917623142eb84c703f223545e144c791a6131a265caa918d22a8a264c74f1755131e46c81f8898b12442614327864e2eb2261c86310d20e52260c6f5030a04f40fc44bf9766287462d8a1e82df2ea40b4816f0cc912f64948bae89771d1c5d541858de2061437a44b586520c7c0f944ab8fc21aa437844a7976e2c3c6388b1689472a8c6248aaa894314ec2468bb2893714a45db44998fb6198a24acbb7169e27b4587449393c627940f74491875a2eb2246cb3b1755122e3e38ba7007a02f2244c31903e600e4062448790c2219c0f744858842120e229845503e512065d4866702ba198a23fc92b175d11f650c8bb288f312d45d64473823a0e22212cbb308aa0474212446f845a11b60a4835688d7112c5f6844481cb03940fc800506310e0e489838287c33fcc7fa83e116522eba234c97512de07e2233c3ab161d00be0178ba688cb25545d8446393e227bc0f7445f9bc237da22ec9bf133511664ad8c3712a9038e0718ba888af24cc5d7440787ce101a226c95b1872256221fc7e10c461cc41ea44399496317c52744379fba08fc7ef443597f2080a219cba904520392218cfaf1f6229a453581f8885f03945d4442d976226f41aa442b87ce2eca06fcba917ca037a214c397182e0e4a20dcf191e5d10667bf823d1f0110467ff8410882b270c5d84413983214aa1edc3db201110461ed900687e30fc45d7440f93922ec2203c5390a59100e5268bb48397072c5d587750edd0fee38e868c87f32d645a48bc2877f2d6c1df43f186be301c1b043ef954e31fc55243e39f5e115c7d843e19fe615047fa43df918a30c446143dd92e22f0a1edd003048240121ebc6af148d0f565a883bf8d5e)) (q (ReplayFast.packedGroup 6 0x942375c1bd037e07b210ac2150446081227fc4ff164e09ac033835b00ae07b2374c8bf18ba2302373c21102920812372cddb0e063772350cbb51f460f8c2ff8fa71f6a1a822a9cb4f0aa62ed2341c68317611146241844682e318842c881710ed5113e228844e8dc316a40b4858e842b08541078bc089e72d4c31484f303121daa36fc56518fe163236ec6af15a6139c36cc1350df11b1e3b986c68d9b17845d446618eea1982080c087017503ee6af8d5d01f604040f9439f873e1a441d68bac8d8f1de45e146c59e823d5203ec07d0b3d1b0607980d5026e13021cfc6c1073e03545d683ad073217a436282110a591b162ec866915b618f2361ce9104d23a4a360cbb70d6e2eb235ec0510c3109ee13d85a48d6f0eb41ca82a9054613b21cfc39f0d220eb45d6439f976e2eb41d68399072a17a415482a309da1adc3348adb17562ec42918b610d7e0e7c310863d03f2178435e8ba88d7f1afc5d846bd8d7a157235fc8230b52076c46246838d060c842c846bd8452080235dc82311891a0e5d88c390c421a0a35cc3a907291ade5db84ed042214b235acad309cd1ace4188ad111890dae1b581f28d43106417883db086e0b0c20882ec889f113c5e0446f842211ba34fc1c10aba30e40e5469d8eee07e234dc6b108811a661178bc08d2f0ad415784ec8d230e6460883948d1b3834710468b8d1231742ec8adb11811a262ec8adb117d19de307855e873f2ec42918b610b1e19b4418867686f32ec45d486290b220de41cf85608cdb19b4343c7770ed51a163bb86210ed51a065d489c30d011a0e5d8832103f2208c2d44681975218a42f0855a8cf30ea41cc418f88fa063c2ca420184022fcc103455d8d461dd43b64197832e062c3b642c18aba30dc1604677868a2ed2336c3790ed61dd40fc466b8c4a157a334c6d309e1199e107821f040d072e35181ca891b1abc3148b5b0ec909ae59e848d175d09a61358269175d19965628aaf1555198e5d684a5007a0b2a330c6a70ed9197e56b80088cb327e413684e504ad195e0e085408cab2e9c01b8101017918ae29c862a8ca705ec5f581808ca3022c305817a8c8304140818bc08c7f1b3436481ee887310e45da463d917622fc0d984c08c770fac1f481ec880327f45db840113e62ed231cc6cf15b62a8231bc2cd180a0b4231ac69503f1165e2cb81d908f918ce34a85c28c6318743bb876f188a1daa2f3c9dd0bcd18be24685390ac918b652c8a5b03f118ae24685628bcf203c2f3461b84b6169230cc03102961672203c407176d185e0e281c303d918565d680350c1104b609685a08c230ffc1fe81ec8c1b05dc5f881788c17068c0d381f28c132eb413384b30595181e29c852e8a83089c1088149041511ae2358bb4891b12342a08bb28c0b2edc59189e10ac5058e01981630b39180e321855e8b9b0ae415d81ec8b0727a44f581ee8aaf27a4286c8290b810eee5d689a507762eba135c26b1759030e5d380c317c602f2093cbb503e6120c093844689d7021405f440f9c6639321fdce091c390f867048e22858b0b146fb415782ae37421bfcdbb1ba10b6e6dd8dca858b09bc16d8de284df055c1628dcc8027085c00982f704dd055e15e81571b7900b6007800d03fe013c1bf802c879f17a41e7407b842e02040df807a85e71c0c0d8850c852b1b244ef82250d561a4c1fd42438fda1732050c2430141048e2758122811b155c04641098b060422125c24b1a9e0a542078d64857b092c15e82f31aa10f361e683e0883310641f046019f5a3ee22ffcfab1f7117f67c88f9c85df3d9c17745fb9e8a3d6a2fccf471eb117de7a28f588beb3c6479845f39de23c1a2f8cef31e0d153e7788f088a133bcc78444e385d23b72140ce530501138672a828089bf38ac71f44dd9c5238fa26cce2b1c81002e0058dee89af002c6f6424b89ae092c69644d79a5234fa142d00d05090bb6805828485b3403480842c3a0164042138c2711ba90a5e1388dd2801709c40058dd884ff0a5c6df427189ae0b0c17682d904fe09c46c444d7852e370a269c2971b810a16807828487b740041ed43e19fde0f8221bcfeb0a9d0f367e383cc88333f141e642f19f820bc2177cf7305dd0bae7b882ea85d33a7c17442d79d3a0b5a163ce9b058d0a067328280857f398c15f42999cc20a6216dcdc9058b055c6dc42bd9ac60a520abc40f02ae0b6c1628d831ac20af20abc1571b59103e6a682f39a5234ea127ccc3049d0ade660824e850b0bcc14282b720350a16142902285e70bcc20782b72031103e1429020879b0f347ed84dd1fa10f3621b8fe485e30bc47ec84dd1f9d0bc621b8fe285df0bbc1e68f7c85df10647c342eb85d60f347bd42eb88323e12174c2e905d6135c75642eb89be3aea174c40f1d910b5e16b82e909ae3aaa174c4df1d710b5e2078ec6858f0b1c16b84d71d510b5e26f8eb6858f103c762428185020b1c2848e72858f138474042bf85e20afc2848e70857f138473f429985de0a642848e6e8533138473e4297852e0bac13f8d8705ad0a5e0ab8db0852b0a5417482c7057e361214ac1571b5d093e14c84d309b20a5c127829509c517be34b8baa8bdb27ac34987230b3517ae7b683af1ed517a64e28bb081cb18a45d483810c4203922f3c00110be20ac40145e582aa13c208ac22507d6046408a45d3842e) (ReplayFast.packedGroup 6 0x1b7e36f8bb68e6720a439947fb904e1b740fc47f796b61fdc5da47f984da1fe2297c1c10a5d1fe659387b98e321ee21f9c3f307ea07b2155cbab055616123fbcb6116a6149c1f38bb68abf183c2af40e3878e0e72070cba901c22f6c07145fd8926128a177c2ef0bf91fd60a581348efb09bc3be845f0356371a395c7f5176214645d747298e561ca40f747f59e920dc47a547f38042007c07d8ba68b272ccc2c9443187c610c45da47f18926203c2e047ef9dea305477b47ed8bc222fa3f5c64f0c9a118a35dc9b90d751fa65d489bf0ab51f9636a89f115410d2641883488fbf06045ec817e8fbb0e945d747698ed631043b4426b84d62eaa3e8cbb508aa04ac377429195a20a423e7c14f02a607b2060c0c1174d12ee569824d15410aae62684ba81ff0aac5d640f9889e03e407f8482812302440f944499c3214747108e36857b2e9c69c82bc8107110404184488f97240c48381ee8abf241c313855e86670ccc12d829b0e1d141e71e85071c32388229fc59d03d908c629f823103f11f26108817a859f2eb41678c03059900ee045803b03e51e6e3cd8f988e971d2c3168bb502621bba2f7c64f0c9a07ba1a7c34f07bd0e061c0858e8adb2ecc2f7856c8f8f26e42c747bd8e5a1ee65a98b1a84d309a45d647b7811e07ca3d8c7d70ec9021e0438ba68f571c845938b1a8f5320b42e047a7975a0ee433147a593b62d3c58d42518c9609445d3411b9756046c08c8585164a2eca08fc11f0bde2eca3d1cbad007a12b4165476387520cc4348475d8c8a19aa24ecbb70aa62ec44828564837302ec03080bc8363376c6ee81b1037207ca141cbad04ce1274165406f82f201bc0bd40ef8d621abc14140ed81da03bc5e045eb9f4617fc20c83db0bd63e9c7da82f1086e10445be875c8ec300d40a98178857b05c415e87471a911d7e18186b88d4308ec0fc42c584d22eb2127c7631b8e2e9c1278d391b6e0b122f5c7610d410bbe2f582ee89a71d8c26942c78d860b1a16bc6c305ad138e36184e284ff1d8c13f41578ebe1d8c0ab42718ec609c23bec7630ebe0b12137c7630ebe09ba15ec7630ebe0af20b8c7630ebe05c220cc76108310f363b083cc85e31d8417845fd8efa17f2175c5eb05d51e6e3be8f8e8b4304c42d0415b82b6057c0f645538aa62ec23cccbb503f218b441284028f2f08440aa81788f2b1f6c36787c0818303045ea80be8e0b2c8c3824793975a00cc31b47918bc22b7445d4087810e2eaa3c7c2a3055207b23c6cbb70e5a2d4c2c3478b8c4211923c4c14f09e11e1e5a886af0ed91e165d783a907e11e0e2be828e8f0320540fc477f8452081a186c30d061e2f0238dc3db086e10443ae44d78ece31343b242978e362eaa029c0530b39002e3b184d7001606ac6e3400b852e002a3becf8908023e2a3b1cd7f0ec635fc08f8d808ec72ecc2f78d808ec32b6c7ea475f849e2e9a361c6c3175917ae2f58bac8ebb404c142475b8c8a188c2af405d845a1b9a02dc05d00b602fa3acc153009d13360aa84cd092d1d464df87328e9f2e9c108803101751d3626684408df31a8c38186f88287054c09a404582a2050c2ad402f808a00bc2ce474b94ee29d40fc474983de093432485db04ad1d1e6af80f11ab9073e0e78588856307bc349824d175607bc24982b08e8b0ea41ce47418c8a19240f7473f826a00c40c386528e73076c0d985aa809f013c09a473796f2278458d435396a62d842e3434f83b606cc2d4427d86a60d3c05f413b8b4a1c3c13e8adb117504d6018859c822704d409d85548223044c088855a824b1584092855a8e6b2edc5a986de8d0f187434341d383b6074c2d3473395b61784126863c8e63133c24b463397561dd4319472f97561dd434a84c88e4b20c4529425f84be1c3a388cadb0bc222ea0c6c585031a1712387c2790b4919ce01a859c839f073c2d946718ce619c45e14709842205541024707893e2eca382c9db0b1914be2a5852e80f7026403d4095812a01f2380c2a7175905b60b3816d0aa905a62c786bf0b5205a40fc46ff97622d4c37ec6290b1d1bb615482a30dd505ae40385c082b305ac0ac85548a7f38b43c18e2e849714fc12241719a72092a034c2110dda01a429682030da61a4456d8bad007a081c1cc8bb10dfa08a40b846fd8bd22ea42f0863d0c3e155433a80bc856f0214305424f856e00fc12746fb9daa3ba222cc149073d00a605f8029017506ae6ed81ab1bb90e7e0f9860b006e194a0b8c6ed0d220e642f4839f176201a45a9817108b21bec108852c8df719a456d863d0d7e17640fc4459842214b43348adb095105c60b88bb086ab2ec4190845906aa209c30f81f8832b1a942c481950df1116622c8bb08ddf2ed41418c0908911bb61d68bac8db3139c35786d88cdb376c3858ddc89ff381470641918d461be40c8876e895f2c0457f8aa089531a8c3b681910df109460758ba8846338b43c38e2e83131dac0c48764842b088c118844e814b0ad415781ec80d32ec41cf8bad075a1adc1cc839505520a8c5d586eb00d22d4c00186df164e09ac5928baf1766099c1ad836300ae02140f680670842025c24181f3176a11dc4f6825080d32eac2f483ad17622d4c36f866d164e09ac5928629175e2ecc5d4826707960f0c27f835b06c612a4257805703da019c0348421014a08545e042519062))) (q (q (ReplayFast.packedGroup 6 0x220a493c4ed0a4524963398bac921320c4484450d890e1432426c8170bbe2132491c8ef0d05087e10f820a8a1b203c4f1850c9243203c28648c7938e002221cc0f3021a10e2412cbb3102a231a381c80f08fd1a9e381870b03f110e65da862d0b7610e441286a703f1247e24385e11386120439946df8e322d4436f491d92122ed246dc8db176121564dc885491bb235c0fc420d841a088410248db9062236a46ac7770eea1b1c46a81f891b72ec44e184378c522d6c2d54411886e1042298cbb70a62151429548d98a6214d45e04557890e155a3bec8d91a4e1df22f5c8dd0bd5093e69388d9049d17d646d85f48837236c20d41579a4e055a0b8cd2702e1117e46c845e801723640058dff1c2d0f6e46e83da88232374208491b91b63c5248cc8d91bf9245e46c8dfa922b236c78b49139386177445d4911906216ea487cbb70b8e2fec2924367976a1a9452d83668d3b1dd434e4035806a00b2484cb5b108d240601a802c91ff00d44474585823e161247dc9c30e21198e5d683ad0cc51c6e46e83cd0e3523e63758540800f001c5e048918baa1c2c44848f78bc2120431e440f8bc22b6c37a43fb87f6103c14c48ed807a239a475cbb7164a2072474cc0d0591239e08c84b302f1024603280430121239617a86369117120444548e3975a12cc16447ef8fde3b8246ecffb107e3ff246dcf0b11b63c2c5d888f71e19236e5d783311e190e9e2c283a70b8904b608c812c91b337c414b8df291a32edc29c832d0a49233e1d6839491930eb446448af815a177c45748a9976e22a429145e58afa1792466c02b03e5232e1798176919313ec1ca86910bd203fc1ef44b989722322432c79b1f4d217e42f886503dd232625988c7976629642ca48c38452080245ccba7010a0ee406048b784520554108857704150e6e1cd8c13073122d61e3839684df349c5d48d4b0e8e09ba459c5790d7122c60f787cb0b8122be24386e88fbb211448288f30fba0e6a15ecd27057922b64778bb09157210477648a9983e126a25ecbaf097a31bc2d348a78c522572452c3211276250c09248a3955231ac55348a18daa166a1b3c40318c2162218ecba90baa0d9c18e81ef0c4a044a44fc3c107460e5a246c7e1091922765d981f304ca0df244dcba701d6221a44cc043110d225e14c8e371c95225677a86a11ded145e29085170405159e2b385868a531abc529418d8a52063220fc119083d018e1ad806306c50ba6098811485330ba414c42bf85d20afa270c2e909c10a0617482808acf313c2b34389976607b408c8388912712e45d6431386260b321c4cbb30c76120c1c448918d9e1f6c37a44c3975a0cb41d284c2911f01342ce488d97622d8414842b786c60d7c13082b68a6f14cc29b81a8911726fc31e48898a6e0912443cba7006e030a1b7cbb711f60dba442cbb716fe24142c340b1819a02c42f0884c910727943ff45078a323cd227fce3b0a0e147427f44a997622d6c31385aa8323064461c84a89017219440548819762208c4b0844c90ff17843ed818490fb3bd44708ef68d031a0443dc7e1175121e643285df117516ce5da85b318ee16f2036c06d089521de312855a8b6f176c2db474d8e9a2ed2345c6c10d150dd65da84db06e921d65db88450b0d21ce13585390b150ba672c821d1cad09c6174827110e2373a138c2711bd121c66ed8ddd17ee371a437c57510d30cb435c485d8cea19ec0fc44298afa10a242dc9e117650d86314812480ff01e403f8360812f025c047836085fb2e9c17e81ec84eb09d42d24375976a152c1ba4859974e0ee401e850490af190c32381ee835306a40d28bc08b572ec42c78c6d0b5521562f4839290a736dc1bf8de51bce06ac6e382da90a3084421ac4350409213e2d183af875e2eb20c6c18d03f1213612686f0909717842db48498466089c3b543dd92d60f72419c8331761211e5da86af15a616ca422c90f176116a65d8832103f2209c2d445b78fc2139a26fcb2f0b6d136626f84d91c5a38bc7128bff1c3111f65d98b2508f91b0e4368aa2858f190c323826c85330a6416342e984e237aa16bc2d70d860ba476f484385ae3b6a420c2d71db120fe5b08bb0843b08745d345bf81ce16fa40bc493102d204e00a88128fe302d43f847fd815e02ac43684ba858b03344fc8487058a17020cac19517691a7e14b869e84bf0abc195825e8e3f02d43fe429185222ed224ec54b09391ade5fe86b68cd31b3c33446578af2195a2abc90b0aad180e38f860f0c05058e1568162862b0c545d94013801a004a3fac04d0fe90cce1fe83328ebb241c3ae46a191ae12d447086a08c6f18dc5d645e791f2179a250c57b09422bd424d4089810e02221bfc4d306fd20f611987d706ad13ae2758ba68abf1c5c2af483b846608a426b483990da21ac0f74837969e159a41ac5e913720e62158c2b1175515965938564905f2d4c2b2481d8e42158a226c44d17611c165db88f3169e1c12175cf6305d50dce5db89fb06e5206e2f086f0903310044f685248b7f16fc5d9405180a2167240bc1ef049a1aa438a87fe902718443874807900e2eda408c7d50c792036119822d15b60934405c5df0c79201e4798b27100b1c6439a48038d521ffa400cbb111e62d4c2c847f991e61fe22dfc62d0d2a16fa3ffc6930b351ff605788f1105a1fc2399c7330e21) (ReplayFast.packedGroup 6 0x129426a46ef8fae13a222acbb502521154377457b93c21ef21f0ce031c1a0f845d5443b9f4210ec7d1454f8af62dec5db42319dc217cc2a78ef51dee21f477688d7108208c415fce37057d21ae44984b310d624f24dbc4011541100e2dd8c4508051ab65ad86ac936b13940b181ee821b2ed44ec810c93671eec3df8aa0936313944a949ad807a0eb405e48d596f61fe2137cba71a7209ba469c29704011e1e5858b0515410e7e00d839e8db30aec4d6439f803200741cf4197976a27b40cb4167976a1abc36c876502ce1db21eac1c90401065e5da8b510d5e0f543c386d902cf059c0cb47e9884e25123f1c8d311a91b361d6839487470e8c1e183988487090c560459184660802224ce0d0891162641488fa89c718a42c8400993762d643f18008839f0abc27141978b12073c0cb81f88d131b343f446758cea16c22e4c61d0edd0b665d48d490b910a1616c8284827b1a242ec813c88cb164462e8464935f13b41d849ad857221da31fc7d50e2626aa255cba90bc2270c31f86810956215a43bc4ed09e11e46311855a8d9320c44e187908c7f1f6c364863f10ae21da49cc11112711176325845c91172ea43ed89bf111525b63ed896c838b07142e949ab8d461dd44d5495b852a07ba37bcc390edd04f609e86f68e5f13b4108820a87c30f844ad45058e5e18cc10e80870a09203631f880d03dd24062ec88e10dd120362ef87d509cd1ea603781f28cc7203c3d442ed975a0a9c33142c385860bb22d9cbb50d5e16ca21cc901101904365da8439021926ae3b78c390ab926a62248298934f357c42e8d5c8f1731743c5443d8c2618842d8443b887a10ec29149a5984614921ecc29d01c502861e780a107b126864f188b6876308440a483b0891703c4245499f82e20b6a4cac85d0179263e7818916931b0cb41d283948f330cdc19c879893170c941a247418e821a0249bc9370729262601e83ad0175261e5d4885d0d3a175c2aa492181ae050a38ecbab0e3a091a2d9cbb516b620c42d948c796b2231a0dacddb036a377232fcb590cbd16b64b285ac8a1b1b5428684e492331f3c1ab473796a61cda48ac33305fe07b2406c3c70e1f0c9427d44e3866e1c3a15bcbaf07720ada270c0af0156203216bc4e105ad0f6e27084e285030a0427142d987b60b62161c3db058517d648a85f4922f2454795427184e2246215fce51057d23f66f389168e9320e43a446b58dae1ad236fc6df176d22de4788920915f070445b488d815622ba441c54b111916fe07a85be8fe302bc3f848138022204a162c0b505891d6e1f2814d093e1cc231ac8fd0eb515a61fa8634848b15a4122416393be058a1f4c7151105097e1f4825e8243047c090403582a600d24bfc47508391ad62ef87d50d69107620e8bb292bf07044af46ad8d5a169249acd5f1aba24d407d4195976a2d6c0ca47b1865a0ea434845a58c521ec2139c2730b49037637486b30bc617a406e48ff855223fa123c2471755070e0e181c50f1d19de313867692f7052c0a381ec91ff052c47f417f96b61f540bf49798e261f024bbc6cf16b61f5435786b509ae177c3138462921324245da49759e663cf22dac3210c5a16d40fc4973838208a428149718c5a16ea497c9b90d65244e418891290330ea41818690832b065449745ed8d5617b217bc9d9176614e417b881890f326e443c44ef8f9e13ba216c0f5085925be11481c1040125b62ed86f0918715e4461486b93b22eca38fc86b0e3d230e0e088c2908f2ed45ad882d13de211a2dac827102a16d24b5cb5b0c521f840bfc6af09ad05f60bf8bd502f9214e429891692cf2e9c01e8211017920765db826d1039258620083e71039257e3e784a691db08440a788ec92531b3c494495b8a3a38da2d0c1ed0dd616824acc78f0ce525065d684b304222524476878e8bd717dc7a085ea81631f8405845c988be17246ee45359abe35744a080fa884f21b4435881688432ecc2138beb08410916258853504890ec6116820a848b0ec410d8244825b051c096481d976e2dec40e49578c6219840fc45c99b6e172249ac00510b91e663e782028c6b051c49a44bf8c6a12fa086c10f01e604343cc495580ae02ea4a9cb810433218c4a241a5834a08620b1c71502c510762118c1f0839237677a8ef710fa23724a8c24d10561e424a7c00109dd02c635480b081fb03f407c4759856a1d622e4c45f0efa17246ed45eb9eaa0bbc175879b0bd5252e72782be92932eb401e892a928f379448b4945954a31e4550485b912612cc42d8aa88eb7183c3ad4943807a1f224a0c23b10b91d6e38b875a927b2a9c6258aaa90371f6c40d491b9dfe246c79346f38baa1bca14cce4b053124ee22f8e0f1c4111de5d682d317b20b4223ac47508ee07ca35dc8d70d75086610c817a82c71ab43ff404d809a058a49cc5dd04ad24de3fa8324926b070c096402d806600b2499cb3716622f0a312c1ef0c071894301491f9752247c2f089c310ed1eae4f68b7b169e1eaa498c6d90c5924be5da8b5b0ff6211a496c7150e2e07ba216c0d517620c8430f842c92572eb41d682ca903b2edc593881c9227121c4894821976a209c495416b904205aa2cdc6a90b351616213842304d61612495ca690b791e2e5d889650f1524a65c087d50f8110e66228438848f2ce412346c18d821a22441c6cb0d52)) (q (ReplayFast.packedGroup 6 0x21c2c58bac81430a9c4674079974e01e404d8bb507ee15f41d881c70392016c5d64079808e2ebc5db88f31761011e0238079176215f404d8bb50c96193c4828ba90f962e9c5db83b1044a0fdc0e4805b175901e61988783175901c65db84ed11e901265928baa808f2ecc3df80470aee27545d8404781362ed40248bb707ee011c5d3864b17520ec40e381c9175a016e25282a510b5011e5d38bb7065a026c5da83f7008e055410888b30f6219e415c82bb0bd213b44d78bb104162ea413b8629045e163c02d882903da089442b404997660124038832d00f202845d987bf0b062eac59287b9176102860ff864717522e9c45982b9135d01e610b864317522e9c1d881c709d501c63da879f0f761efc326864f0706160c5d58b2513a61ffc3498757099101265d987bf13aa2ec2023c09b176a1ed43df8155044e01240fe81c1037a06fc5db8bab008e17343ad8bb300e201240e08bb703fa026c5da81bf037a1efc3da85cd0eb62ecc30288f3176101c65d7807113c223aa038c1bf037a17340e08bb703fa211435c8ba6808f2eac5db864d0c9e01e4325864f0c9a2eac5db80a1176a2ea45d38047176e127c1f2826d1762094c482826b164a109403840a19766160c5928253176101e65d7826d06dd01262be804880e32e9c5d48bb5099e01e41d48092809315045d34047834e011c0758037009201c204dc3870aee026c0e08541174d026e2f782a71759016e19c81c9174e0ea400980810cf2016c05f809b013e02822f7cbb10bde0e1c32586470c861ed43568ba7138607bc416857710d210dc5d745ef8fd62e9c3dd83870aee2ea45d58bb302c627ac0e481c70b9a1fd44d780010bde0cfc5d647eb870e27ac0e481c70b9a0e1c2bb8bb1106227bc1c389eb0392071c2bb8ba90fd617345d38937075a2eb24f7c75b123927ae1c3857717520ec45d34387976e27b43da8bb713d61efc5a88875070e2ebc3c18bac93d71ed43268bb70c9e0d2c4428bb0935b068c08e8182934b2e0431c40bb8b4e021c05d47d1976a152c1f387d093471f3c278455b975208cc314855a934327b4400cad11541161e5a78837189e161a088c62902211e2e5d8862112ca2d4c479878b1001262600f801b04762ea442e8106922721844d048f5976e269424d48c797660f9c210cbb303e6120c21047658d6204cc3b246158bc619ca2a9c32d13450df65d9849f08e5024e5d38319012607ca03cc021176a04cc03c80830a9612742a9826b06f90ab65d682ad0c2921ae08e81a302f9216e0a68730909f213c13482ca8f5709c46db827e88f32ecc23c8abe85272e9c01f82928aa7154c5db4379853a0de2028c01100a11e6660d87988e6f241439b439b93720e6a3b6c0ab12251c560aa87148def26b45d346ef8dde2ea226ac29f09a919de252886a8b1726245d3456391ea19da209c4a510b50cd647987aa85372edc209852284a72edc2c58c730ac5071619a81c484970a6c129421b8436092a35ec6f70ed915662ac8ba8856b0ad435e47e78fce231a0e7c3fd039d180e47a860286d70dac7a449e9975a0e9430a4837906e2eda4c6c575054e2632233c0af019a2edc5a784668f67007400c81b08f3b008c00f81b0890312040b6879d0f6617124e2c60b02f913464e284d093cf09a412d8baf08fe2ce45d548d7852e271458185228dfb2ec45ad86fc90df08ec23445538aa6127463d858689d7173443740f781ee13aa1cdc5e907351086132842086d73d2c395836a85a7208c45e88d705a512665d485db0c8e12624c3c57d0d711dd63908b250b1503f65d98087010a120c2c240f98eea261a07bc0f901fa03dc24144eb910e13ac24149c98f062eb204bc3e50afa0acc4e4407f812e01fc22349e3975e0ea4040835a92272b4448949d593aa2eda4efc03d175927762ad80f10cdd275e5db8b7f120a27563968c7b0f191e56592858c838b02040e2425384f2094a0edcb7b0f2906de0db81db117901b603684408707193c1c1864d187a2eac39089d316a62ec22cdc9d90b3509de4e28b530a4509d65da827703e5095612a8274885f2ec44dc844c87030e04217435d93720e3a11ac9bd06b907ae099823503d5024e04280c080fb024c03e441f883e2eca4e9cb250b062c6a222cbb3023211124e8c08101810df65d9849f06f91e9659289050f49092e1de824a939f2e9c1dc81b88e2b1b4c2cdcad3114511b6108846c82b71c542cd405182b6014227fce0d1c4e13fa48cc211123116ce5da8add0b6527364dc8863106222ea4e5c5e9137a0e62030c98900c226b2328cba7175a00f40dc8650879b3ed417883cc93470ea4071471b84ca182a1e6c3cd0e3610442a782c289c72ec44de84e2919b194c03788cc892b2edc5bc8905092922165db8b4f110912c62598bac849712c4125422984521bac10045939346164a266c4a50999272624f84cc938f2ea45d889c50c52049213bc48304ee112a4e2cb61176125e63eb8978905f26f40924699883617da1bcc3ad064a038a092c12506f1088611086988cc727743314437886e2ec21b7cbb70e422dfc1b745598ab230ec2aa472d976e1cb4417416182c215f424b4565976e1c842b24079811e01e45da8133088d26ee419844693370eb41ce455f8c9a157a312c3090c4921f65c0883913351ef6202833e80ab178c02a855a89ab) (q (ReplayFast.packedGroup 6 0xfa008c01101b20aa45d640d989da0a8c5d6401183062eac00b801109da15e40ff8bb101b20cb45d7813f08722eb206cc0d9072504fe30185e1016204fa06cc0d9124900460088bfd174e0cfc5d6438f8c0604fe243838e807f2e9c32589291702218c4df85e10faa18a409f89dd0e9200fc06180bd175e0eec477845c889b26f45d84017801e005c276405b80b62eb447f82a309d9016e4298ba703062b6c14c87f509da2eb400b8ba7089a1b3c5d3803d002e00544318b8103fa07c402d8aa512a6224c5d9806f075a081228ac8ff0e1d113647f8514836f2ec441181b71176113419d84c48a2b0c9435b41e78896111c5d8883f03cd101e196840688af1ab43e542998532060c15e8852853319ac5da83f70532146c28a806b08022eb4275800d08ae2e9a335c66b06de2ec2335cd4b02e2214c0148ba91b6e2e9c3a38d390ef90a665d382991b6e2ea46a5874702e2214c0148d390ef90a6627683fd176a0dbc5d841839c86060c14c464d9752215c3c881ee899316cc5d844578f1e0eb41ca43e189922eca014cbab1c060f840e0802880772eb45d3803d0772273c01d43af8fb21b1a05dc457075e02ea27ac0810b3d008e0108023003a2ecc29c88c6840b02f40458204827f241c3358087027e26f410e8ba713ba13d45d6462b817a06e4466438f93860e3c31245bd975e23bc22b45b9976a16e463e85bc8c0f2b6c4318aa48bfb109c2fe4111815e2ea43f08749137a04421dfc7e10c520efa302c81f101222c210ccadb0431135e3f0862909ad17be7128e3a8b972edc196853904be01c22a0cbb703821502274cba90fc213a22d5c7cd0f8114a656985288b4b2b44431893c8b3318d40b188388597047c30641a793be224c1658bac8097012c0d381a08b0f161c5db45959126129445141e78d62079c2d24585826e23122c1cba90fae18a4417457b96f615ea2b0c1f90d3a18843b841898fae18a40c442cb91d20b2a2a8c6a512d915065db854b053514f64c58bb686cf0d9c5da42cb9126277c165452b958e2abc45144eb90c62692264c595187e16620b1c6d502c50b061608ba8828305045db436795a60d9a253c5e1111511964fd826d075619aa229c26b0a72094a224cbad077200f43044359975e14f41b68358888b20fc5a9852a84af21b412b443d83e6182c01b87c8885322145da43cd9f4e18041e6442388e602fc010809288072ea44e186ee87f72ea42f0816e877f1dbc46b8766870f0cb4303438391e61d8c5d7436f852e0704246432b8d3a0c8421e81f880a300cc0284235976218a45ad8234860b1adc19688db175d0ab65d48629137a1f5c3258560854b2ea42f089c30fc218a42aa425188062ed2102c1b90aa218da0c1c1c11756380c224416582a621420a8cbb302320fac211414193c20a9208dcba701d222e2089c149128503f65d888230b55032e2328bb0809311a4001836a808f08cc3ea820480572ec4190882311de10ba012c02503062ed4015864717522e9c1d4804904a22edc5d887b50f7e278402340499766127c1f28473012609941764047976e0124129402b84a22ec43da87bf005627540a882ad175500ae0238bb303062ed404b8adb07ca127c2398bb104a22edc0158b53004a1ed43cf87ad0f761efc5d383a90196024c07e826508a605042c240fd974e0ea45d983e5093e11cc0498021113a09b443940cb96a62ea425585e1138618a4414890b0dea25743b58bab022606dc34e402b84a22edc0c18bb1004a1ed43df802b0c9619344828ba9174e0ea406582ad1755032e5da8bb3093e0f942398093004202fc136862a805709440c18bb517621ed43df8bab00562e9c108857d02aa085c3218ba902ca173421480cb0ebd00ae1568bb3093e0f945d3821104a22edc0c18bb5176200943da87bf060a09445db836f13c20cac1978ba70752060c5da80250f6a1e7c5d9837d005609441638bb680572ea4015811b01f90dbe5d382110afa09445db8155130e0ae415d86eb094e0b1c5d4430584a609ac59280bf010a162c5d640cb806204d406580c2855b0dbc5db425184a2193c4c68bac84a30ab43268250855b0ab4182857717621ed43dd87bf174e0e0c0f78829070e15345d6438790d21e9c431826911610e0e4018baa868320fc5a9829a855b2e9c10882ac860b2e9c182821105590c16128864d0c9e124a128c98d1759060e5d38183176e15dc18287bb0f5a1ed40238bb1174e060c5db864d0c9e192c5d488af08c60efc3108b5b0d5e09440c18bb7174e0844156430590d20a9c5d6425195ba24c439241838afa2e9c108818304a20ab65d98539093e2eb41dc803d04ce1114156830484a3060c5d3825117621ed43df87a517550946434870083072ec45a787b50f7e27b444288751391059e5ad8166823709941a0809280572e9c3a780c101d20e22014ce190a3a0fea012c025054e2eb2012cba7006e0844443825107522eac01480870afa00ac012889b17521ed43cf87bf02aa261c434814306620c0c5db82250236215c0c185cb0e0d0dbe2c182a5964a094a0b0c3a9012502fe2398420813709ac29c872c80f32b1456b86c6808f026c5da80470afa1d6c1538bac808f011c5d987bf00f227545d8407981362ed41fb84cf175a12941538160808f01e45d48647174e08440238baf17661e7c5d883090e3a) (ReplayFast.packedGroup 6 0x9c18f888c804f0a7417484b3007a0eb422d82c908c209143c782a9064a117c0e18095004e07cc11d811d083a028c238878f053a0ba45d48099015e02b44188ad1042e0aa419280ff06522ea42b880ed01c2079a194cb5b09f622b4240425188c61b2412885e9070a2eac4628335096a0ca4454811d12fe1172128c83109662b44013848d096a047420e847509060942246c6b313720e642a78638890326e40b4445b8f1e0aa4192845f053a0a9c0e183ad08b615e410b846315a20c945d8883110f20e642f485df0691116e1928ad1042e03fc240858116f62e0422d88a907322ec441f88830bd220c40c5834902d223c42ef86ab03dd12061348ad115421f9436b84e5105617041848bb088c31e3c154832508be0a9c56881c3042e03fc4ec893d141a116c55084e512262ec222fcbaf04ce14e44f1445d907e152c2dd445b95a216045bd88a9176220fc2a58910889b15142a4830c807300e431b443d8356251a21cc3ab0b0d0f6e5d8861f0b590f365d78b390b4d0f263f1869c877f388415f42bd9752192c15e417182e2251c47e8871133d0ef613c8dcf11fa36dc4cf415784f2055a1ddcf05122d0ede78285f48053210c01443b590863bba1d7c84100510e4e3d58e1087071eac709400b8f56002a138c2711c210dfe138800a82e305c41bf43818c0a07ba1bbc58317610dd60a4843c8253056424040cd8f9e04a2027c0cd009d0dbe154861486d7304c36c415d82ba2ec20e6c1cd1761064e0e4819281c70a7407143698eea2eda015c10f00550d964828382854308b42ad40518542014208ac14702290bce2b38bb681bf188406f405b876e016a174c0ad0ed90b6e478866285b31c5c2b142bd894e2ea213dc27b0af20ec44d783370d6d0abe414864c814b084405242999d9a09f613e83db1b6e09fc1388e031c2213fc15e8852850f1b3c10c427d9b6e09fc138800b09b2380c708427b8066057c154888e84f305c426942739c3214742f740e981d20214062426f896626b2130c39707922ec212cc8f3176108f6154823c822b04bc08a424f8422162a11ec3a9054600f417e4213856622d20aec96502ba032a0fec4b511c505a60d8816883eb0a1c2f4838082fb0a9c19f4119976604640a3841f0e3605f20f8c11902f9079e56e880c83af098425287a8839b18a44de858e8397249c5db41bb93a22e9a0dac7130f8616aa0d8c5851175037e309877712ca16c2021c7130fae18c2013c0270086037a071c3ad01c5065e5da8ad3032d068e5da827906e906865d486450c461a220cfcba9137a13a20c9c5790415060e5ad88a682cf0da41b281a8827f0a9c2ba849682531bac17481ec81f72edc479856481df0a745d640d98f360f3205cc4870b1102de2be805c814f0eb414e88b4814b055421a408f8d8e0ebc32f408390de0daa03bcbb110621f1a02dc2130ad612dc4444055976e23d42928bb508020fb440040298a1217c43f78eec802f02942a94011975600446a4817110a600a45d38db71a720b6416d8dc700b60ad402d801709da00540528bb1002235240b8885309da015419b80111a9205c44298029174e36dc14c8d390efa357405b805b01062ecc05c8077176200446a4817110a600a45d38db70532060c69c877d1aba02dc108805b1752357c16c82db1b8e0a5c1b78bb506ea136c31f81e7126a01cc22d846100da18342a380a70c8101566db802903062e9c69c877d05b20b6c6e3805b011e03645d4862900aa15e434840558fb626f40fd81f503960dbc02a8935176a068c09484db0341036619b84ec8173204c13d8bb51762276448e4083802235240b888530052060c5d3821100b636dc14c8d3905b20b6c6e3877d0fe62ea414b808304e6204c07d85350c162ed45d8811d0ca61abc569848d16b6064c0e6882109f9023e02d80111a9205c46db885300520a640c18017174e34e416c82db1b8e1df46ae8d5f1752192c32186470cba0ad4276832500020abc40b8bb3011e0ea405b80b9175e020c409827b086e2ed2047cbfd0d21020e3f982590c1607ec329405b97fa00446a4817110a600a456d8ba90bc236dc14c8183002e2e9c69c82d905b6371c3be8d5f0fb60a5c5d6805b0c96196c32e808f15b617845fd81d7038621a419f8baf036e236c0a586730a6a067c041408f836e357c6ae867b134e1a74351876e80b700443408bb08023016c6a5817110a600440478db700b6352c0b88853005206ac137845e811f2eac0c181c10d9e1f545da8ad3052e023c4bb8bb0811f2ed40b38bb080b707040088bb5052e12345d8404f937e20ac42f88ba807f2b74425401180220af442981fb0305004615e88530052016c0088d4b174e1d1c127401190a6016c56d801110a6060c0148db700b6371c16d845f15b60a6401f869703061ecc3ce866d1756113432587d51bb6377438681bb036a0a5c5c0892903e22e9c0fe81c10f8a013c2768bb10c521f9c04785470a86144418d88130d3a1cec39e86c704d2001411e8969178212f41de8092811f2e0432589290f8a1b3c3ea83370fce12343148279174e376c6ee870d0cda204c134808f0db60efc1bb87770d3a1cec39e86c70b8e0bcc4b480e904fa12f2047cba70cda1bc44ee86b101de1d3404781b104720ed42e3840d04fa2ecc5d786350fd100fe2f0829710c602c40f88bb106ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2752147cbb105760ae44d78116827f2eb45da84cf176204fc4eb40a386b2028c1da8bb106b2028c5d48629170215fc41889c3068e0a3c5d643b586922eba1cdc2b505661ef426a434991b62ea2051cb810afe028c0538bac814715fc1ac834917022eb4026cbb110621c4c382802d075a0a9c026833f014608942548ad1090e22ea1a4c349022e2ec21a4cb810afe2ebc1d4821317620d641968869005a0e6c1a443b197621ec408b4359975a2ed45d883ef022d0b565d783b904ce0b5417a830d010a0d620d1cbb50c22068c0f643a5937a06f65d4864b0ddd04b60de83eb02590d861b08bb286db071c08a435f9c3214741df4243976e0cb4121435b917a319c46041898c5e107a0c1cb390a0905865d98b39104a18b425f40d9881610244e24021974e2eb401e84b303120a741d6808a803f008400f801902c22e9a014c0290306106c06c43118d9e2b6c4a2425d8546097208dcbb30966046c05f430584d211da12ec03d0966097449542b78af20ed2137c0ff089104de5d683b9026d07f65da8bb307c63e547de80290306106c2f541d5842200f413741a990ba1bda0c4cba7075a00f4259862a83073b340944167805a2ec408bcbb70e420c42086cbb716a20d6a070c167056d00b61d881c10059010e5d781a90a6e182c042836d06bd00b65d68ba701c200b40c483b100862ebc3d88ba701c20ec40c4802d00862ebc0ea8bb103a6045a021c297060a0eb414e87d7008600f44ec810d17622d6c0c1402d81c20ec45d38ba9005a071c1bc40e1975a2e9c0708baf03fa0cb435b83b083fb2eb40c481fd13b20fbc27541fd8b662ec209bc03d10d6099c0fe40e1975a062446d8ba701c209ec5d440e183122e9c5d683a515a2218c33b803d075a038409b892f17610e9656885e707de26c42af8bb083132eb45d383a5175e062419686b707610e965d68bb103120ec45d385e307b20f5c11283a50d6d0f660c48ba704f62ea21d2c339064a1e3c30c43138eee17220c4cbad17022ed41f7818882970ccc06f402d829600b216dcb810f8a2acc2c941898dc608620c1c3a516722eb44ab85b5102a12e4189410d8b9e04342cc82db1761043631a89b481c32ce43898505021a1a740fc861301c1058e5d6803d0772099c2248c0d11c5045e5ad81630e262e044ec8ba7007a010c4de81890c5a07e4002882707b2224c25284b3022e060a0eac32d01c5060e1f087cb03aa060a1d8cba70bc20ec45d443ef899e04fe1fb813e822f045c36143d9974e0524108817b0c16021442c429b8802278414d43d792260ca209fc14d027d0ef64ac8610804f009c1ca43b587ce0ed21ddcdcf08790e965ad866086232dec0a042918e422eda0c5cbb510622b442dd818b052100e65d6829d062200e2031cbaf074a018a1dac32d0a7214ba032c06507e10e1622a827486d32c9439b4249975e0ee4040824882533b5409443298bba1892076c027067d018e5d782670a720ca403180ec86c72ed4370897082530ed4094436187ea107a1adcbb713b60da2194cbaf04ce14e41b14249975e099c29c835a81c32eac59c824901c2170a18fc4010da6123c55042cb865a0e941ec40d99e8217e47aa82ef05d60362162c5470a862f02149c26705a9096620083e50851094656889cc849f14cc29342438a72243a10ecbad043a099c5d78259176220a4162421d974e0bb20f5cbb113861bf20f3c481176107865a883d683b72ed42218c23088d074e5d489bd0c961f5c1b041c5849e2e9a0e1c2a70d9904fe252813e80730eb401c41399b8e0ef2094c98f07761fbc77440df80a207b2051c5e90ba2306c1cb40998af2009e5d8813905520c940138bb50a96070c0518099075a128409480df014602643d781c481bf2eac389853b0916037a0e2c1c305520c943c78139053a009c5da854b014602645bd88a91766244c1d68b81073217a46258bab042e03fc32b8adb0c7a177c40b4129853a0aa41928027176a152c0e180a301320eb45c083990bd212843c7821701fe195c09441398f1e2ebc0e280ff053a085c0518099004e2ed42a582a9064a070c25083ad17020e642f48bb10cae04a65d487db0bc204a4399409981461b3c04c40ed82ce182a04cc027176a152c0e182a9064a03b45d5803d0146009c5da878f03860aa41928217054e0a7407f809901461f6c5d580a30e421e3c10b82a701fe195c2078adb0c7217841f78945058e19640f081db02721f1423c8243052502665d481c50ba602645d780871762096459381d317561c842a581eb0af61dec5d985c50b8612cc07041d395b618e413685df111a074c3c587d5098103b629184010a99038610e82ca8147070c15185790cd20a7456d82a9064a0eb45d888350f1e085c07f88f9118608045d4823311f617843f687330366061430f855510ba2e9c10886f6804f1e3c1548325053a070c1d680a3054e009c5d989d90f1e085c1548325053a03fc1d6863909d616041cc85e917621b241a48ba90bbe07145d78bab1226256a051c57901462ec2059c26b164a126a013c0270af21e3c1548325053a070c1d68bb1014703fc41a86c906922ea42f1877f0ba602640598432804f2ec4259803d075a116c16484610f1e0aa4192845f053a0a9c56881c3012a085c07f883104a212cc01e83ad08b60b2414e8ad1004e17a42ef8348804f) (ReplayFast.packedGroup 6 0x2ecc5d78bb70a722ea400883a9029208441cf811a803700b45d98245046e04fa00cc02d176600445da801907ca10042754019975e00b45d98019176a00445d88b8100361c841d4825f056a00740998037009a0524113812d019a1bac04283030102167c02581d102f5013615a8bb504be136c19687d10a9615a430b8275012a013200ec01117022ebc04d802d176600645d8801b120a0ea43908bb509b6192c0518b530fae18a40a6832d0eca073427188330426114200dc02d175e2ed45d98019176e0ad42bc85ca803300b45d980930032006c00e807e81272ed45d8809b0022192c0498b7f120a03040518863175e0ea4390802d176604b40428483017e09ac24e846b106623ea05fcbb5176602fc2598bac810b2ebc04280650e9e0c0a032c065175d028e3908b530fae18a43c6872d0ed627e44fd87430e7a028c36b8464818305345d7802d17662ed415b80c0829b00b45d9821102920e7a060cbaf065a00b45d9853901261c840088bb1120a026c5da8b530fae18a43b581570ef605142104093812603045d78211113503065d88011175e0ea415682110ca9024e0608bb5175e00b41be8baf075200b45da8bb70046024c0de40c1829a06f2032c08500ca03020dec0110136192c0de8bb0829b2edc0168bb3175e14e40088baf07522ed4016811b9702053204dcbb5002200b45d9809b08020f94275409b823600b45d98bb5175e07ac24f837d0136006400e837483d72ebc5d4822500222ec408d8ba9175e0ea401681ea813700445d48b7f176224140168baf07522ecc24f8bb10136108a112c0eb0422221a0f5cb7f120a2ed45d9809b029b108c44986cf0c0d04661be8bb3093e053401185390aea0464398411b805a2ecc5d78bb70a722ea45da814904220e7c08d8bac835720c40f540e183560382109cbaf010a0dc41f841fd836a0b0a0f9c5ff10ca06ec7da82c305e206d20f8c79b0c0107867a18f5683ab3d042fd41c386fe1372005c00b09b906ee7f38418836b3f9c20841b19fd210620d2cfe908210036006895882e310e45db416b847a2e9a0a3c14903a904562038bb682231c641b440b587da0962056c1e11769013e05a804e815702ac0568110805703cc0154051801a0142020c29d008100de15a8037022a08441cf41158752051c10882fc80ff084422c407b975e100431d8453065e278a02fc32f00f5012e5d78bb504be136c1d48bb7056a0514025811503da020427a878500be07cc132807f06a210041294011976200444038baf005a2ecc5d688ed042208f422441679fce2edc0fe89a91c063832008c657002100a65ad87130d5a1f5c30182e913862b44418848708c60c2431281b102d6255a008c1a50022236c0b34011975a15e40b38bb1034a180c3eb8629138609ec0dd88d51b6e35240b88f33176a0eb400889c30c521f5c389883f063603f407c8966802336dc13f802d1766380c13882731c1a0d7c5da83ef1f7a0a641d683e31f462ec40b385191eba3e547f48407036a3c7419c8337005225ec108836d0022082c192878f0e7d06ee36b864710ce24e20dacbb3072a22a415482a309d906965d4827b175905ee5da84db0709059e0168bb3175e0cb45d6845f021b2ecc5d682670a721124259810c81b3099406c4157975e021406583710f0904665d9849f0752007c18c811903761732086c3610f1d03860ab894681a72b4c3678aa8811f096c0d3407981c22eba020c03d034900b65d6810d176200b4489817b008201e438987d7075a084401e81010dee270c3148b39011e0ca434989e51142170c3ab80fd01f1023e489860309ca270c31487d70e262ce44ee80fb0c8e215c33f84930d26091c26585c30f8a2abc04740798fae084437b8bb1138618a408b80f101a615e40b3866f0c96215c112851480832eb45d881170af200b40868bb11226070c2af89b1005a2ec408681c30abe23bc28681171752059c47f83ad02f6010424984cb1126052410889af05461942020cac515ae157c477850d13720b6c3898b39015a193c12b887d036a08444ce834309ee010403c8b4909be170c4ff8a0b0995070e5d8811704f62ea20bdc58102ce04345d8891302f61f5c31489c307d2215c10889dd0dee2eb20bdcbad17022ec408b827b17510436086802d17020a1a031c245042205245d7832d007a12cc031817a837b1784201410d821a2ec408b8baf0af21ec20d2c4b310d6069416a40e1808614dc07041a389660a4a086cbb1022e15e4086413f975a2ebc19684490966092403182a30f1e25ec0f8410d9762045c5d7832d07520e6426285e9021a2ec408b827b175904365d486290fae0fa424c88fb0bc20aba07dcba90c521562051c85712f1013615a81a2805b2ec40168575022d00b60518bb1021a013401680fb175a2ea45d8839b02ce0e9207dc10d005a2ec4051804d175a0ad426a840506f100b65d880a3021a013401683491762028c086804d176a0fbc5d6404d976e2d4c07d402d821a04fc0168bb110622d6c5d683ad054e0fbc4ec803d094a01341668ad111de26e41ad88e106c504fe5da83ef175904365d88baf021a04fc5d483b1137a059c0de413f85660ea4109855313ad04365d6813f17622ebc051810d065a00b412881c2827f04fc5d780251762059c201413f9762028c5d783a9027e0a3c1ca88690662)) (q (ReplayFast.packedGroup 6 0x21144828782809b0c4c02681f881170a7c266401993820062042c3e909260e0203fcbb716f20502032cbb704da019203dc6cb0bd901e631087770ed101de5ad86af0faa1582035c97503c1019e2f483c702d1018e0f787290d521af202ec8f3106d01461e08396809b1c2c3794049849a16da020cbb512121ad4231401b976a10fc02080af0035010601f843f049900a647b8ba880372ed44158bb506962ed456e80ac8023006c5db80111766278459280410e32094c5d84011802200a41138211029208240df8bad128200f41d684b304c618aa020c0110052089c2c086e680530124014801b176e1c645d8805100362edc0148bb1100e01245a889ed009a0bcc1b281490ade15cc0208bac80a32ecc59281410dbe16041b2404d8052006c0248bb100222edc2c0805d06ca06ac5d44049803601244038bb08093006c5db8049009a2ecc0888bb0809b2ebc01481628093006c0248bb500520ad45d68baf07522edc38c803d053a2ec40a08b53176612cc13381a300f60b9428787dd0311012678f8baf00522ed426d801b176e1c6428e8e1900220524721858116f201747ae8ba91a920ea437384f1056a09e43b1820d10321a4411981c300d604bc0338e0317623ccc1388b530e6a18a4279827304d62c94424894b17663e543bd82d70436025c031814500a23ef449a829d1d960ebc20d85f705de01e417586c5025226a403f8e0c8053006c0148807176100a600d8bb7009200a45d98111176100a65d78029089101265d7802900362edc38c804917662c940268141176101365db85810d722ec4422873480932ebc224802980362edc014807713da2d4438c82f301fe00445d88467121a25ac25d80b7175100b6476878e8053006c0148807176100a603b801b176e1c640148bb302822ec2014cbad04222ed45d780290ade15cc03b804904ce12cc1dc802c8093006c5db871902822ec2014cbad002201746a4827900ee390c1538e0304e209cc4a58028805b05ac07b81508053006c5db8299007a0044373823300ba2ea438c82111c862ec4799880702822d4c2798f1f1766051c024893500fe059c7ae804d005200b4136407f9a9234e407040799f462ed45d98f9507c607ca03bcbad00362ec40088bb70b0201745d487190dce08cc2798b530d0a18a442487790ee6270c5b38b7101fe084456d84c7104603e437b4065976e2d4c026c04d176d018e23480031e921cac19e848480a32ed41cb88b5113e17a41e28ba90dfe113c4dd404d96f22414179404b900a2eda021c1b5050900de14481f880433ef4178401b8cae006c010896b176100ce5d88903046900862bc802100220844296402180422eb2011c4d70d521f2a010c1c7176a00840e480df00462ecc19b824a8047008c5da81c7039200840a580df00a2052414b801b175e2ce45d888ef0c5226f40e78379075a09a4108803d107a02ec080847f0c6626144528124804700442bc8023042214b2011c021175a1a5c0e3857900a20cfa010cbad0036008c46d8011004205242bc84f08043004401980231762006c31a802b0c522ed401089c3052e071c0e48149042200f4236883d005200dc5d9865307ce12cc0c383ad0f1e186429f862b064a095201bcb39122607bc349803d075a1bdc0808036806715e4019403781f2170a019c011029213c400881c703921adc3c7832502be00cc2ce819b0dcd008e01188631762006c3648579176a2ec400d86290046218c5d780211386004419686e70292084401e805b07de13c41068233045e00a414b81c70392018c016878f003a2ecc0888493006e2ebc02d803d0772224c166808b022602740214037806e0ef42f18187054215544a187df1332030c33e81050cfe12b408f866515560f3c1108ad707a60f44120812302122f0c0908b350b2e262201bc22f175e016c01e821102922ed41dc80c3013e01e44a184ad058a093c110402d8a021d72014c9c30c9217741504023975e00442bc832d0d6e08442964021802211ba00ec3ad0f1e0e7200dc01108de2ea200cc7d90cbd004600c80111762006c5d6802d1766097401e84b3003a0eb430188ef0422195c0a3881d03fe08141c888f8803b00640088bb100362eb41d689bd0c9623bc0168bb30e261f5c3148149042212cc01e88e700421bdc328862b005227741c8838d0f1e00145da85d712aa258434e82770ed1006e5d88019100e2eb45d4822d005a2ecc12e8ba911fe05242bc872e803300440168bb31762006c00c80b507da0a4200cc01d005a2ecc5d880110032008c5d783a9065a019200ec011176200b45d98baf0032008c00d801d065a052406c8baf0a720ad44f183f2803b2e04200801d15a21694497831f112604da011cbb70e42125200dcbaf005a2ecc00d8162803b03fc224401b80322ec4008801b003a1c8424a86570045007600d802300222ebc0168bb304860e44224401b8022007400c8bb110c62b44418801b120a2d3c4f6818b03cd006e5db8ba900362ebc01681490422064c086401d80322ec40088baf005a2ecc00e80370e42125415b8022806f2edc0168bb3003a008c15b8bae804700645d882e900221c4c3148b5b08ae01da00ec019176220c400882510bc62ebc0168bb3175200744828721169e12c424a847300460c640fa801a803b2ea45db801d175e00b408c401d805a) (ReplayFast.packedGroup 6 0x2ebc0c1814a8037001402286690392071c10886d306ae006c01f8bad003a033c37b404580222b6c0028211007e131402284af004e1c64024855d0f0e006c5d8868b0d0a07e4411812b00ce13ec5d64049800a0304119804f042200fc022804916f208645d980be80931adc5d64045800a17940e3815506d6009c1088011008e00fc262871915b62ec406f8b530d16215434281f90c7a208c2f18bad025604d40be401b800a084401f84c50e32004400d86d10cd2147c5d88adb175202c43f0813d075601a200dc01b00222ea43f0800515b613143c384af00b100fe2908798803700440138ba9003617843f08719000a2b6c10883f702aa179428b8513098a105445d88bf106606cc0328a99150e011403481a1007e01241268031035a087423e8bb3023e1a543cb818108f61a6c02640659752178456d88bb117e06cc3f08719081e1b0431e81e30d3a05640b781290d0e18742d88b6716422c041d381e51559009e002801112de07044288165175219a43c4832502321314013800503821e240b28325098a00444b78ba9023219a40528adb0f0e12bc02c402797620c945d48adb13861b240148bb50a7a0c7c5d68999004d01665d485e11762270c31e861f02de032a002c0051762015e56d8bb716f61b3c5d68413007a0eb41088807022e024c5d78bb3012e099c05f826f02c20b244d080e911320bfc1c48bb48097084401e88ed12aa1e3a022c1af008a0932002c0051761008608686f6800b2edc5d68299007a0eb47668e430e3214740088adb1dc208446e3880716a62ebc78f8093013a2ecc7ca80bf096609bc04b826705922404010822901d2386403c88950d4210c42f986e90bc2352c08285ef129622ac4c7800515b61ba42f0888d100e3c7c01e83ad042208cc06080470f9e085c02b805900ca031406e8f5d01d63e8c799808301ed001602589ab0da619a40fc894100de001402b848880972edc5a980110e3201e44038baf042200f41d68bb30966099c01080e90d422b6c13789010322065c0fc804b0d76208c464402197520a94010809f10ba030a04ec807175e2edc5a983ad0e32004456d83e913c22c940a08133025a051c5b38b71108a242c1d5824d090e0a8c41a888d0bbe031c1e488bb129a1da437680848127201c5d78bb716a62eb4153828301262ecc4f0809c82c31b3c5d487db02c1059e5d487db005105864e18bb700222b6c0b08bb716f61c8459388f304a60dcc163891e82c32ebc1378029004a0b1c4d940f78d3203da0afc645133217f2011c0ab120e264c4818023102e2eca0adc20f043d055e5d88b5b10622b6c45d83df0e72177c0ee862708c614a20a8c02b075a233c1cb833b0bd2220209ecadb175202c409e4109915604220a6c1c10689052e4778b390292251209bcbb115b60cb426188350f0e04da0a4cbaf0642260c19185bd0c261e02010cb530e3218a4010413d97521a0409e85e1132e0d72094cba90bc21f8438c877707f6056430e86870b622d340944147976e16341a688450d7104ae48281e680eb0b8c29f4073976a04ac03786d3128a2b940ed807300ea05da01bc671006d04fe31a8426827b1d045d4413790460d3a094cb430ce100ee108806f00761f2205bc80b016d04865d989d9007a08443ed8ad30d9e05e44a1811f11220c540fc86a70515044e0e08084821f00f4108814f02a62452047c9d907721f3c0478714821b178456d87e10d8218f434e861d07f619d2063cadb0d16310409e40138102004c06380c481f326e44914085842200f417f89a280d7021442e40498da6253c1264033937a23bc31a87e115a610dc019842d049a01240f7813f02421fea01ac03509dd013e1ea89188087263c37d810d123601ac021403f9752013c01f89bf0e2e2542027cadb17521f8431885e1009e06843a840df808e04da010c10f01ea039c3f08112801703d407384310dca22ac0058e4305020ebc49d88970df604a406f82ef0bfe03e416181a5004221941758f330d8905164b58ba916b61abc31080791076234a084cf95176623742188108827f18d42db8462826f1a7c1014133976e04be5a9809c825b2edc393890d0b190416082838280932b4c024412384ce12cc47486088147028c5d740f785de048a021c2ef05d6010a070cbb313b2058206fc0df0a0e0382021c86503e203dc010804282471b142ff82eb01ee219401081fc82431a3c0ad411b967210ac18b411984661f6c10040b98d9602e4126411596f202ac3fc41138d3a07e4351877080472ea43f089bd0a720f9c2a081130d3e0cb408a87f70046271a089cba90fc218a447a83410662135c3518124821b3ccc0704109931e17fc36280f905d60b0c43280210349041609c8279077500867da802081f33ef40d840f79f7a06ea070c3b703a9037e1db85f8810b109c04240d987fe0ef203bc71300ed009e1d68026811715dc04540c18faa164202ec05d176d003e2bc82ca801b003c006400996ea002204bc097175902fe12e8bac80132b6400440b7976226e435f81e703f220a44968078816b2ebc59c870281170fdc04540af9226205a056cadb1226213200ccb770031028e40783cc813f2b6c2f089c310460b4c07f871080a30a741d0805080972ecc5db8845065e0c0c025863b04d6107a04ecbb70e321e5204dc84f0b4d025e15489e88127))) (q (q (ReplayFast.packedGroup 6 0x1c0088bb1003e2b6c3ea86cf0d16002c19b83390f9e0cb45d7833b04222eb41d6803d020200641358b39176612cc016839702a2004c2f480770bc60dbc34184ed176a0364222401984222eb41d68baf007a040419080bb04d200643898311102a1e840c6401992822eca006cbad000a000400380111762007c56d87d50d9e1a2c1968baf04220a9c0a8832b01e21bda005cbb1065a2ebc108802b065603c437b8bac80130014003833706721f3c1968baf1762004400086cf15b608444af80191752219c2f0881b0d520e3a003c01100021b3c0028adb04222ec4003823b10fe18fc5d48973115e053c0a980090015001e0038bac8013053c26286cf15b608445c08287154a224c5d98bad075a00f404c8204800f00442628001176208440028009001a007c35b80070a0500663678adb038225cc1058ba90466178440d89c311f61b243018733005205644148bb502da1ed43cf88570a9605cc08d8752801b2eb40088001098a2ec400f800902aa053c0a981f703f6006c56d86cf0faa1a2c389800d175e001410883ad007a233c151878f106a085c020801d00e209ac03e8021042e084401e83ad0202004456d86cf0faa1a2c00c871312260c4440b8b6d0f4222341e485c480432ecc25983e704ee01e4341881103f223c42f185df01fa018c0728755023a232c146401f95b62ea42c484aa803b2ec45a987870d05006e00280ed175900365d68011000213141d48835001a0844002801b0d6e001c281401b8d9e2b6c5d48167103623ec01286471366190c0ba83b2801b00144598211029e05ac5d6400b81da2eb2004cbb1098a004400086cf15b6084415e89b900122ebc063802b065603c437b8bac801300045c08bb11372004436784c515b60af40028211075200245c08bb113721b3c56d8155029e054c0fd831f128a2a845d982f7070e234429c8bb5107e1c8409b852f00f2031c0fc400992e61c4c3ea80c700122ecc29c87f7009a24145d6844900960152004c0110d9e2b6c15e801f0422226c5c08311175a0bb401e81d68003001410880010da619a41ab81c70392002c196832517622ebc06f8009006200443698211071a0dec09e8135019202f2004cbad17620eb43c7800d00120e5c31480d7175100261088047075a1e3c1b7800d072e0544004400b97622eb40028011000219a40e481c704221b4c1ab801d0d6e04f406786f680030014108800106760cb419c8337176224644d187cf10ee071c28d850b01be002c5d68bb3006208cc0088adb04220eb43c7836f0966139c5da84250409004e56d86f5175e2ec434586e906420cac0fc81e303be026c0ce815d16b224ca005c1ff000a071c14b8baf1762244c59c82b10c4e183c5d68233175e00141088011075a1e3c1b7800d02a2002c4318009072d002e56d86f5175e2ec434586e906420c8c0c6832b03c6077c06581e903320fe2004c5e901ae15540d48ba8800f13ec06786f6800300045d884c5000a08445d683ad0d6e233c27d88350f12081c3c7821702d62ebc0038009080224241f380af1765002601384c5175a000427d8bb1075a20d400880050d6e03041088207119e1e240b58baf000e146478e878f042e031c766827d01423d74799801b0a3a38647218ee104ee0024478892d102e26ac03c8f9511ba07e470185f302ae0e4c34c8fa30bde0bbc4a581088013006c0008005175a1adc2928027176209dc3c488cf0f1e085c00884c5075a20d40638211040e13ec05480c1014200f47668f5d0a3a38647218adb1dc2371c02c80690746036c11180131a962ebc78e8139020a146434185ef01ea1be4351894b09c202b46db892d17663e544cf88471052091425988d9042a002c4648327087608fa003c211007a0eb40808011000a2b6c2ef81b7000e033c37b400780422ea2000cbb1000223bc5d78991098a006c0028adb009226dc4a28bb3017e234404b84ec8003011400884c5004e2ec44dc80c7027a001456d8211175a0eb401e8049000226ac026883f16b62ed400383fd07ce26dc0278bb30012072400980b3029100261ff8611003a1e3c490400780222b6c01384c5176226e406380450002013441f89ab00922eb409e801b000a09dc1a984d1038e072400e878f00ca02fc5d98945029214cc5d6800500b600445d8813d003a0f2c1e1878f075a096c00487a3000d01960e58921009d01365d889ab137201e405b4001802213145d889b9018e01245d6803d075a011409e801b000a2b6c10882970e2e13c41038153000210044db890911ea18441f3826b00262ecc5d788b7102e052407a880a8003084414b82070e2e00442628bb11372031c0248bad007a0eb4022813d0036001456d82770a4a0004009807d175e03e407a86f90d46202c056892d176620a425988c502ee1a8420b88e28003084414b82070f122eb401e83ad1372004409e84c515b6268c00e878f000202fc067892d176603142ef89450b66021c4c189e7027501265d683ad00222ec409e800504220554384836b073a033c37b4045898a001456d82330e12013c0228991128a2ecc05f4045800a03040e3829704660f5402787090fa6002600884c5176226e40638009027a001456d8211175a02fc1d6803d0f1e2ecc264894507fa2dac0228bad176226e430d80e904b620cc168842f118a237c1ee86a0808b) (ReplayFast.packedGroup 6 0x2eb4002808b04220eb4005803d02022ec400480030c7e0cdc19c87cf001a005c07985d5001e1d6439780d10ded003e5d6829d00260e5c2f4800e802f0cb45d78bb10c062ecc1f48bad01160a7419d83210146205c42b85db0026098200acba9014e2e0410c400f8dee217407d4003800a002c1968baf17620024001833504220cdc19c87cf0382082c115815b00022eb41d6803d053a003c122863709660c344a4853107e6102c3b0400f8022000c569800500160cdc108833912be2ea41968baf176200243678bb313b20a5459c800f0aa216fc4078624801f0eb4000829d00220024002800b06760cb45d7833706721f3c108895f17522ec40018bb3167200541cb85e913b200f4080800d001e0eb4000829d00220024002800b06760cb45d7833706721f3c108895f17522ec40018bb3167200f408084a501362594090400f802e035400781210f7e224c0694017975e2ecc59c8bb106aa0c84630809b07b6224c07040159766276456986cf085a165409040038422001400080030fa2001a001c211175a0eb4002800b065a2ebc01e8001176a022c004829d0382152c08d8bb1066e0ce44af8ba90c061f3c0ad833b001a00443678bb300260e5c0288003002a03d4073839717662eb45da854b0422257c5d487cf080231e424981ff0bb60cfc2d0818502621d2c57284410ada0b7418240159766084400080050012002c19d832d06722ec419b87cf12be07040ad8bb5175e152c08d8bad075a00f40458013053a0e5c028800303720062001cbb5175a152c5d480150006071437b81b90cf6041c085808d011100565d6829d176a2ebc19080bb04d2205416881f905c60b8416e823901b201b417a401397661b3c5c08218801f2ea42ea801b0581002e000800b0d220eb45d6400b801e2ebc00588ef1761002e00080050012002c1088bad000e0eb401e829d01c61bdc11d839d0c6e2ec4156801507820f14187810311b21fda005c00f00162eba003cbad00c2001a007c013001d00565d4864b06ed003e0048001000a1ec43898211175a058c01e800f0dee0bec5d98bb117520ab4055875d0c7e01aa009c01315a6002400080050f620ea43678211175a058c01e829d17661d144ec8595059e2524171825b02860bf40a7803a80272ed400080050f620adc5d9854b03822eb4087808b10c600145d6803d000200243d88b81053603bc2518893007500363ea8009800a00041088bb10012005400681c703921a5c0098337064a144428d87cf0eb204d45d4896b00622eb41d684b30f260b7c173806d0409004e002800d00021a5c0e481c700122eb405f83ad007a266c3e780750c6d00360068009002a004c00282110f32005a00dc67b0ded005e454883f176200140008011175a0eb401e829d0966038c467899b0c6e25245d4803305ba0b8426b8bb50d6223d420681da802b0014004800d000208440e087990cce22a41228bad075a00f414e844d0c6d002600a80050002005c34b81c9038e00245d98013176208445d683ad007a0404005833b066e0c94288851b0f9e00d40ff802f026a2ea42f1896b00362ea431a819f0562261405a401b872e0be4171830108ee112c03681b90f6d002e5d680010016038c43d401580122ecc5d88014802f004c00282110f320304005800917662ec400a400b97662ce45d8800104222eb41d6803d053a038c3488101073a2ea405588ef027e17a431a8629102e124c05a87f1014606e44c2893f00320492004c013001a2ec40028211038225bc0b280a50f12081c3cc823300160014000800880172ea40088005038219a45d98b39000208445d683ad007a0a7407689cb020223bc0058bb515a61c7c2cd89d90b2a2abc1b3809b002e0c843fe831c801723bc5d683ad00020a741ce8211007a04045d489cb002200140e0866917662ce40a684010c2214ac04a8019002e002c3fe8ad30e3e0c740a58981064500665d6823b05ea11dc16682691126063a005c52b11de2eb414e8ba91672005c005899713020c8c18385d5132a0b0200bc8ef17522ce45ba898313322dac0a483070b4617544b180370581004e0068bb1000a00045d783a9065a1ec400980190a721fdc00d81c703921a5c00b8745175225ac26b8bb50d620f9c12f80230f9e07b40e684e3005e04d441982130602114200dcbaf000a006429c801100022ec40068013065a19a406088f511a22ed42008ad3028a065200cc001000a2ec40098baf1766005600080050f620cb45d6803d053a003c3a28ba9015617a44b58629176a022c1998085039213b43e7813500a60b8c0af8893059d004e5d78008801b2ec40068005042200fc5d68001075a038c3488ba90c6a0452006cbb1000a00045d787b102222ecc0b1400b975a06e42518893059a0bd416e807280131ec41088435175a058c089810f176600540478bb4800f2eb41d6803d053a2392002c005175e201c5d84005976e00045d683ad007a0014422816317662ec44f0812e800b2edc38c8bad000a2ec45d9880702462eba002c69100fe2ec2000c0011762002431f801100021f540028007066e0ce43e7832d175e2ec43678adb0422002c07f849110c22eb401e8151020200342ec86f10dea1aa438584870fbe194c16c811f17661e7c59c82aa801b00445d88adb0956084419580f10ded002e00680050002)) (q (ReplayFast.packedGroup 4 0x8440748ee10022371c6a5810502723c7c0008579176e0a647668fa3176a15f42c0800517663e5422483e3017e025c701839109fe3d740038e190a3a015c38c8b530d1a0afc7218079112e08c445588950085001e02f80cc800b2edc38c814080072ec45da8baf000215e45db85810006058c5d98141000a1c9c1268c490e46001c1348556800f00042bc8bb713c22eb41d6857d0b02069c4308aaa800b00042bc8baf176a000c0b18bb3176e16040a087270e4627842be84f880072ebc5d6803d04220eb4000857d0af2160456d800317661124259826711c609bc1c5802d042e020405c83f1018a26dc239809080072edc4f081410e461c9c05c84f8800300140058bb100220024001863f065a2ebc19d800d0d9e00041088bad075a00f4080800f02fe25ac36e86af16b601dc3108ba9064216a441380a7000e25f400985b8801f00045d6829d007a0eb4002800b17620024001863f065a2ebc5da800f007218dc0038321000a000400a875911da0de200ac00106162ed400283e7053a00f41d6800b066e0ce43e78bb1001208440e9839705c60b7417081b9024e14fa009c1d90b5d001e0008bad053a003c259894904d200141f38211075a002c196803d02020cec1e680bb04d61094003400f80022eb4002808b00121b3c5d980150002) (q (ReplayFast.packedGroup 2 0xc4f68581000a2c9c02e8bb0800b00145d78bb1000215e45db800313da15f42c085871216243413784ba800b00042c0857d0af22edc0018bb300f62c944f68bb1169e04b40b886d109f1000e00085790006201c5d84003975e000c5d880010af2058c5d985810009000e5d88bad075a000c5d48baf007a) (ReplayFast.packedGroup 0 0x17562e9c0008579176e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000009000008090001000000000000000084000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000009000008090001000000000000000084000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000009000008090001000000000000000084000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 86, 91, 156, 172, 175, 183, 204, 207, 235] 0x80000009000008090001000000000000000084000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

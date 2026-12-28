import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x20220438841) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b452825) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd5da4246)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746689d)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744681d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x109145) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c63867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xba56d236)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd95ab248)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1161e3)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc357f23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f42e83d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124898)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x111197) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x122894)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x121812)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xbd5732e4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x123896)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba35469855)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe05b924c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd65a5348)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19626c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a175) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10616f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc05792f0)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x10f19b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22644a889) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd2d9e33a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da39452865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x116a2b)) (.fork (leaf 0x2022043e841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4346)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x15626c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63857)) (.fork (leaf 0x105175) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xced96242)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6d05a)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844f899) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10914b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbbd702de)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x10d19b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd9dac248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd259d338)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1141d3)) (.fork (leaf 0xf61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4d81f) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac578ab)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x120810)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd7da8248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c629c51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5a034)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10615d) (leaf 0xbdd742e6)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1422744d88d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd45a1246)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124818)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110197) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x122814)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x79072)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbcd722e2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x11219b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c4578ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x123816)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4581300)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x105145) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb9d6c236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x17626c4581b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1131e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xee19c1b827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd1d9c244)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3646b857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d88a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc588af) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd55a3246)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x2022043c841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe0dba372)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfe1bf8a60882f0fac56283ec882b297451387388827269c33b84119396103e3fd8990881b099426a44078912299a200c7c310550f8652c8537134e1aaa1efca6507820f2405183f704510f7652c85350dd61aca1edc2330c6618b21e9c15507c90f465338a0113d90f3632986d8877b08cc319867b0c590eee18a831104510ee63a9839e876b211458a8848875324844918220873f2154427822a870f20244e18840870b0e2c247438387360e0625b848486fb230c1be437f83fe223c1bec8c704550dee52e84b7012e08021bcc653124618b21bac10d021e08a21b6c4bb09090d964318867044107fe530888b03fe223a1aacef51e090a8e1518d4e86730a8c6a6432f8546352a195c2a31a9109be1378c62863f09bc630431984de317a181c26f18b90bfe1378c5a84e709cc62a42fd84e6314a17dc27318a10be61398c4e85d309cc626427784ee30da173c27718690b6e13b8c3285b309dc61842cf84ee30ba166c00b184d0b2614c8bd0858f0a645e742c385322f3215fc29917950af60ac8bae85270a4c5cf42b585262e7214ac29517210a6e14a8b8e84eb2e0414d827516e50ace14d8b6e80ab294c02a42af869e298a156ca6306ce0cd2155c6e315d61b82152c6e70c721ac2151cd4300023512150cc390c8230ea014c0ff0052041214bc925124e0882148cba7175209ee2c68a5a84ef30ac1198c2c84e7312462581578cb2055c52e427198722aa461d426f98ae08dc62c426d8b92297a07dcc17182a2fac55140f981f23002005c00b182230040ad800b04f20a6460880fb17822f445f1800b0532056460880fb18262fe45fd8beb17be2f3c1508bbe82b72f545508bd681f730045db8a951771002e15180fb05322f4c13c8bc5052e2ed41498ba502b609bc138827304ee09b40058f031e022cd2005c00b168509b61368b5084ef09ec5ad427384ee2da2138c27316f109be1378b8882b70a445cb40fb853209e40ac8293052a2f9c5f48bd517ae2f445e08bc3176e2ec45cf8b9101f609d41388b7116e62db45b0815b16bd03ee5c080fb16f50a8e14c827902b22ff45ff8beb053a2f8c5e88bc305432ebc5d38a8f17510a765f58bd5153a2f5a14dc29b16ba08b45af429b84e22d8214ccbc7046a2f2213cc159052e2eca0acc299053609e413a827117062e145be8b7116e62db45b0815916bd0a6e14a8b9285330a4c5d04297852e0a541488b94852f0a4c5d142959716000c5c64293973208c45cd429184de09e45c3426f84e609bc5bb427384ee09cc5b3427784f609dc5ac427b84f60a447808eff16650a460058b4084f709b45a7427984de09d45ba426f84e609bc5b2427384ee09cc5ab427784ee09e477f8efd166109e60058b3e84ef09b45a6427584de09c45b1426f84e609bc5aa427384e609d477e8efb165d09d60058b3c84e709b45a5427184de2d4c13882731df23bdc595427380162ce2138c26d168d09be13782711df63be4596427180162cea137cb4904db294c5a2400b949e2cda004c00915c6002a135c00915c2002a132c00915be002a12bc00915ba002a120c00915a6002a003c0091576002a002c0051506001a11bc0051502001a11ac00514fe001a001c00514fa001a000c00114f6000a119c00114f2000a118c00114ee000a116c00114ea000a115ca5514a229ba114ca53149e29b2110ca5114aa29aa10eca4f14a629a210cca3b00150836481800a84171fd400342098fe2001a0ffc7ef000d07f63f6800683f71fac00341f98fce001a0fac7bb000507ce3d9800283df19bc00341e78cda001a0f1c66b000d077e334800683bb199c00341c78cc6001a0e2c661000d070e32f8006836718ac00141b18c52000a0d5c5bb000d069e2db8006834b16d400341a18b66001a0cdc5b1000d065e2d78006830f16b400341858b56001a0c0c573000505fe2b2800682fb158c003417b8ac2001a0b3c55f000d05962ae800682c7156c00341618ab2001a0afc555000d05762a9800682b7147400141598a36000a0a3c0070a32001209fc0070a2e001209cc0070a2a001209bc0070a26001209ac0070a220012099c0070a1e0012098c0030a1a0002097c0030a160002096c0030a120002093c0030a0e0002090c0030a0a000208ec0030a060002085c0090a02002a07ec00909fe002a07ac00909fa002a079c00909f6002a078c4f1001103be276800881db139c00440eb89c60022074c4d1001103862668008819f132c00440cd87020022065c37b0011032613c8004818f09c400240c184de0012059c26d000902c61358004815f08dc00040ad846a0002055c233000102a61188000814f059c00240a582ca0012051c163000902860b08004811f0574002408582b60012040c139000101de09a800080eb04c40004073825e0002038c0b3000901b6058800480d702bc0024069815a0012033c0ab00090196054800480c7029c0024061814a001202fc0a300090176036800480b701ac002405980d20012025c065000900e60318004806f0184002402d80be0012014c05d0009009e02d8004804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x30843088c01180a2fc414a8bd504da2f5a05dc663058630040ad866301760a545f98bd9057e16fc14882b50536178c1598b6b150e2db20adcbeb17e2056c14a40bb97aa02ec5eb467b94be1da4584876c831b063452c467394ce289c2bc4671818a030c10e466f8ef6162c2f4466d8446013407f444399321bbc64d4395872a087202ec05d006e110a335c8d111b229ca334c9c50ccf265458c898c8bc7178c5bf42c38586302224bc4971d91199624b8ec68cc70b0c605429185222eaa2dfc5bf1775198652e809d0446080232fca610f9a239c445465d94b6162432dca5b0e921c821a9ca6106a61f3444942c19b6a0b046db465999d61d34676464d9c0a23247034635805208a2315c6fd03aa08ac314c0050451189e69482cd1a4d189667c8cfb19d633b466f8ab919ad185e6da88571b6d18264698a728c0f1ce452e433594c60cd454d833e8c0b299c4c289ec8c031e7c3b345ff84ce0fba2fec15507d916e61cf85b9045517ee0a9879914b917e64fd89f714e517ce5328a01140a298412383c08be30cec56383348bdf23144608a7287030e0453345d994ca091c24a83c088b311640b7842e8a4f200c297882a861f19ec3408220859b1e8c52f42cb8cae1b62163c16302fa20a215ec6910d26088214ec45f0ae10a66116852684f31a34342822084ef1fec4cf883284e7296c3928afd0e4109c652d89ff04df18dc38e40af810202bc10e415982062a4c08440f986260c3c53840f79b6a0b2c6db400b84e217bc13782730526311c13b82c7057a002c0ac82790532309c60a8c2917aa0a7407b8bd7182e2ea42ec40f7975e2f0c07c8bd5182a03dc5db40f997a22efc5e78be517f203e460642bd857a2f7c16680fb17e90b1e16680fb058e2fe4607800b185117be2e88c7084e3321464185ef18e609c463a45ef8526310c17e831f05cf1744637429385ce17bc1618c0f05260b1c5fd45ef984a0b0c6048c011846305c5528c1485870a4c5fb8bf5053a0a5613a8bda852709d415e8be084eb0b0c2f785f105260a542f182748be30a445d645ef8b7e2ef22f1cb7b0aa22df22f0cd35000e34da2edcd71000a35ca2ebcd7f0ffe36022eace3706e638d2265ce9b13523a7224bc4971d8a15ac761449794ca132c76284971d85132e2658a668ba73b941358ee685933bb40048eee858f0af45f282c90b7e09e45e042bd858e174c14882bc8ba716fc5df45d198ca297c34a8c668b9f35941348d628403080452e45c994ca0e241ef45bf976e027c5dc45bd982a305c311861d045500fe29c8a4f007d105652e86570f3210522ddc5310d6516e63e488328b6f238c46f8a728b6b125c4ee848c8b671d243a3839e8b630004140823d047116be4ca8b1b131d14963918a5a869f0d3c1a385250bd116b6435857f0ae916ae3fd899f132516a652d8a010e3d169e36e81c502fe08aa2d2ca610b2e2c7c448459d8b1e1d542334597911229822c8c71b14b5071636c81c50db9163e3ac875d073d163604a82288b073814703831711b629822bcca6713d62c7c4f94497892e15ac532448b8916299a2b9ca67144a24644f540b3860202cc183457184ce0f922b7c911122608822b6c6ad14b107760e181dd0db515ae5078a5a8ad3183c115456782a6080221cc805100e08821d6c3f707f208a21d5c3ad07560872219c433087229c22b2c85f10c208aa2b1ca61111e2c444484561911629822afc4950722123a2aec94114c9156e73d896d1cf9156646b88dd0455155e4cf8801131d15560a184468aa729941fc81430789150e53283f902860f1a29fc25d07ee142e1f78aad07d1127e52e814d0426080a10bcceb042e33b2017c6250c4e29ca011c57f0bcd0086010802f14b2297c3c085c30cfe1da2010c023004200e429f802f14b2041c0818a9114ba142c24f44cb9d863b142658a0314c115061cf822b0f7e20c229fc36714c514f624c89ea8a53247448d82208a4b161c5304523993e32ca290ca5b0b16298228fca5f0cea1dc228ec89314c1146e3f089cf085114661c584628a2f0d9c5314515834e06842f245139d5a095c75745118722123218bce05062e381a287c22b0a1b1f24449450b8f4e1ea408145099522040a283c33514c514166eb8dec8a0719dc4e587fb1321140672082411c8513fe4e5899889df3b3c27744fd8f9a299227dc33514c513de1cd848489eb1d0452e44f18722121a211c82d109e11bc211426584ca3b62277c2651dad0bc61788a6089db19cc32983da89cf287c5098a7288c7125424641f583ea118a124c24909cd13ae3a3874089d3287c3d28a4c89cf1f4453244e594b21ab40ee86aa89c716fc2ba44d5892a1222269c33714c50bc61778abf05e113464e58990899f1ba43768a728863095c21844cd9cf60fec73e443188620fcc224846c89973b0c24e8ec4898f212c5758848897320ac58b88288963233453942659da6099476a449990de1262256c853135620b2254c67714be1e043cf85c30ed5128e4c8867f14bd127e52f87810cea1dba24dc67713311266436822088df069c0ef822a88d71b6458186da88d30cd4531446790a2214c539446594b21aac58186a888c706c41104455942a28845394447878a2afc1e3444599d6083c676444382aa114c0db442990862c5c420442394b21aa441681e7073d107652f867f0edd)) (q (ReplayFast.packedGroup 6 0x13aa3dec22b073e1f6442547bb94ca1a9435587cb0c7a08aa3dcc63d0de51ede3e286d68f6b29842c486f703561ada3d9c4f516021b8a1d0c96912d608aa1cac3a107120e6c53289ff09f10e4e1c983948f6300c405f816d00551ebe13186ba8a33146453347ad8286064a03ac07500e612123d5ca67097612143d4c1db03b208723d2c23f0d751e563ca87750d891e8e0a786ae874b0e941d1821c8f2f062c558818c8f1706e40de82288f130d9c1a045af8cfe269c2d7456b892a123a24ec56b093a29923c2c5cb08050d5e1ab88e714c11dde146828f04391dc648a891704411dbe3ed86d68edb384470983171bf2376c6f2476b94be19d43bc86948ed33974736432b9ca238b419547679c12386a3b1cde11bf51d866f08df48c8736ec6e7462d9b22369217ccd911b550ad615a82f88c5733c468245db998a336a2ebccc519c1138e2718cb2859f0b3c64845d398f232422e8c2cf1915173e63c8c8a8b7f144c2ed8cf28a27144c2eb8cdc8a27144c2e98cc68a27138c2e88cb489c70bfc2e78ca085ff0b3c17f8c8c859f0ba41678c7a89c31bd40e6862a8997297c343879f0b9a1d9a264c683121a08cc32986370c590dde437857d0462167c271425186ee0942127c4c9049d0936270824c81131384044404189c2010213ac2750c850a6e13a8c05053616fc60e42e984ea0ba42898c06892f132c24b4609899618222f0c5e10c111d6673c8e8a8eaf39dc74547559cf23a223a9ce771d111d4672b8e688e9f395c73347419c4a0ce239fce031c2d1cf67008e168e77380c70a47399c02385239bcdd71bdd1cd66d88dc68e6736cc6e3472f9b663722396c3191b390a8e68882a28e57344c151472599d233f2391cce719f91c866748cfe8e3f32ec668400b801632b2332c00b1955190e60282e884eb190c13a8bdc8c872f645f942c99dba0b2218fcedb05910bf676e8ee085cf3b6c77040bb81763252159c0bb1925002e05d800b192d0a4e1598c7c8177190c173831f05fa02ec1498c448c870acc6404627856631fa164cedf059109967688264892f3b0424b46099d7e125a2f1cebb0cc9132e74c84ca8bc33a5c26545839d2a160a2eace930b050ce67198338865f38c419745019c5e14042ea8e3a8a03140472343199ac20c62181cd5f06050bee6ad82fa85f3355c17c42a39a4a0a8a16ccd2305b10afe68f82be856b346c15a45db99b2175e66185d39962174664e85cf99120bfe1678c7685d3306c14d42cf8b7e173c17f82e9187a306416745cf8ba231a22dfcc030a272f645f7429196da0a421aacb6b05210b261aa82c90ba63baa164c2c91de50d561aa85130ba63ba2289c2c91de1132e2898eab09963a8a289c5131d69160e2c18ea909963a822c1c5131d650ce619c85d51c7d0ce62808e4a865f0cbc2ea8e3c865f1404724432b8656175471c432b8a02391218cc3190656173c6b7432b8bb635f218cc5d71b150c0e18183190b9e35b218cc5db1af50c0e2eb8d8885f70bec18185cf1ad50c0e2ed8d7885f7175c6c342f985f20bec2e78d6885f7176c6bb42f98bae3612151c2a305f2189c69942f98bc2350216cc33905b2189c69842d98bc234fa15fc32f057e189c69742bf8bc234f215ac32b056a189c69642b58bc234ea159c2b3063202ec62082fa85671744636429b85360c0c17c82d9187d0a6e2e88c6a85230afc2df8291056a0a6c15985e28847190c52d41a7834e108a2bdce051c0e160c304435386960d4a2bac2310af615d238dca6306ce17c22ffca63068e0cea2ddc4b50bfd04ee119838f028204ea1a7c34d069d02d652c86eb0b7501e611880b5012e01e22f9c9ff0be516b611885ac8a23299c24a851089ab1354533455594ca0fe42aa4239800208f41c682388e33090446889048e2708c403f80788e23298c47b80b9067900260048a4c80471714011470d944a28a451583d314b913a600484e88947137c25142a5854a29621bcc23306f10e0e1c18a668e170c1c56283088e13016401681088e0f0c2c54983048e0b296c3928aef0e4505a611b83f9029606e40a181688913122453345098a12041a223c44714c913b649184ec8e071dc452f4485890a299a246c48d14cd1c0639f8a5c8df71cec52e46f78e42296a379c71f14b51bbe3928a5a8dc71cf452e46b38d662962175c2eb14c11b5e00087bc8d9f250c53244f3800a1fda135c26b09e50cfe19f8a628d9b0cf453146cb8676298a362c76d14bd1b0e3b48a5e8d83224453046bd911a298235dc00104711ade4478a608d63090448243c187822992357c23302750bb61768a6085df0bbc53042f385e62982236c23100f100ae116802a87930f2453243bf877e29921e2c3c514c90f0e1e18a64878f0f1c532425784ae11b20cac19514b1063e0c78a5880df000c037418b831629620c8c19114b1064e0c98a58845f08cc3164205840a2972103c20714b9080e1018a5c800f001c11746ad928a2992355c94714c91aa63588a588d4f1aac52c46a592922992350c26b148d1a7e4f78a668d3b27cc533469b8012293234cc9eb14cd1a563b78a5e8d1f1c7452d4663927e299229dc9f114cd13e64f68a66890f121c5334403846215d21fec77114bd0b6e3b58a5e85871d9c52f4295801213e20adc3fd080629c201ec03d0a76296205dc2db0176307c07d8c15182e) (q (ReplayFast.packedGroup 6 0xcea439c8e111d629ca3acca611402254a2adc24912f61b5a1aac55b06aa24c22adca6506aa39d43ac855b10e51d062e183fc8e5b0d54439462792ea1d02195c8a912ea0caa280c9750a010a861508626856b21c415a42fb90e20bea181c87106050b3e438872c85670a84159429385420a4a148c29105420b3a05dc2a10175144e15082910a25174614882a10ba116fe14882a10b7e3412271c2a10522138a17fc2a105220bfa174c2a105220ba207dc2a1052203ea38fc00b0e3d17861aa85e0892f0d5424b460986aa18222c1c3550b0517561aa85d48ea322a43a8474f91521d3a197c975065d0ce64ba8e270671276e4548e528f9f22a472a44bf8b8a171c110436b91d61a82124c7cf04922982112c4bf089e0dac11284dd052927662e285c7052d275e10e82630601271e3bd89c693ab297c265879f0d1208842e582c28097063402581928c03180452f468d94c208844dc87c30ac117062e0868d0fcd26263128cbf199102d652c80b50a621bac4c4475b8ebe1d6c11549d194b61d2413949c78f3e1a243b949c18fba230a4dec6bd161a1ada4dcc86910d608824dac0b90209262657d856c86472624361431b86360c8c538428185020a1410e433b94c60d2c19d45f18be2298a308cc170c22305214dca611bba0c5c14d49b194ba130c0aa82028ab73a14743855b1cd639ba4d5c7870d4d264e14882a105fe110c29142c1858236a46c68d949303298c1a5833c92ff0d5473a892f0eb218242ea897384ca178c277897292fb0af44c6497b8ff21ff411049798ff6264a19bca6305060d3419b4971933e265a332c3730a0d002e150866512f2321c4bb8971001525e6159800a92ef070463948a99c9a0e9c72742a1987222a461c8c3b12ee0a8452d4977828a2962454ca65084630ea1aac9cb1d490a46148853906a921c643888a914c125d67158e2911d925ce77182c892e30a4c05d496f888631d24b6c26708a20f924b2ca610b1223742cb496394ce12d428c495f92f625e4115446188c2114c4c847ad83721eb24adc85510751fb617887ed04512566513891913e9255e12e83110e0d1f563df87d50dad255611085290caa0ef2412c82514b900c6018802a910b2214531495394c21f3c2c585608f73252c57687b8808b0084022802a8f77299452d8135027218f43dd81ef0a492536229842e8f73296c3a387b89297296c3a3863d0a4925264d3849a928f1f844b3446594b226bc31f8464928b08fc4a1488b9396153c42041fd905a07f44154645844209e4322888a83bf1a3c0ef86f69287098435d4615875a105a309c6150c2629ca4a0ca63051224fe1b18334927b0f941f6825d12770294114489f873e227a49cc39f04561f2c4194893912620ca162c2c5045124de25b848e811b29643738639054a2b9c359407b811a01ea004ca21001124ce373822a926339d43ac8873125f1334742492d9cde3a02495c14b07f2105a494ca5b0e92162413a429b9bca37e4706427594b61bcc57c86f681f709d407d829a922f36546d449159cf625ec73e42f194c2020c18a82f0838332640e08c9a921b38141938e06920b2964114878b006a0652481c855107d2406261826706022b44186488b852e222a47fc3e915860fb247ece5f1cdd23e604e80fe849729843e78a4f049523de64c86fd1935236e26284b50a751b866608cc883cf297432586e103ce13d2469ca5d0c961c040f386e0919b0d9c2acc10701660dd20c2c18509e9066e70285591c0d06160cd81850d6d06860d581a10d6d00264e38008918b098c1f248c38f861b5a45ec28b050e0872456c8ad14b210dc53287cd1362204245cc9370d1d22ce4228b13108d22be2a28844915b14d44da88388a07269c28148ab99321bd464d48a99aa209246a948719aa21f3c6a943f587ea21c2451cceb0eb633b244fc22b0b721f24449cae71061143646b850c8fdf29743a387ee84ef1f3413b4891845e0882447c2630a1522360f1852491170884317822e911315bc2d548879bfa384203dc07b08d9169e09b813302c2169a3d8c2310439014602887b08faf0e7c11587d7109522161a584d290ff26744d28a7290fb398c7398e8490f30da419a48758fc2270c42548738bc2175413285e305ce13bc18f487187e629c2430c7490455217e0ab83e490bb298c3658ac909a521666648cde907f20dc589883a907b269c416483b8a8e272c4234839905a2c3441748378a8e272c42248358b02100a28dc54f0a3520a61cf822b0f9609da413c1c30e0911361f9844d07d920963a4859b0dc5208e2be840282ff14d4416817f0ad9207e52e864b0e8e1c0240cc99f102f1f34408c82b02ce20ca287ca6106fe0df42c4850e874329944cf89070741203e53087cd141a1582404c537135e20aa403c8e50a6e162c3c385e68fef297426181550cc11276508849d14c11fd634781a10a490e8653283a10f75197e5308a0d0cbd1fce40b88110d4902f605e80bf043908161028aab040d1fc60ed81d90eed1fbe32787008d37271c34d419594b2063c55381948fdb2984122831105e51fae1618b050d891fa64e782ca8fcf14b414c47e58d0e1a0c11047e382e608721a0c36701720d0233ec67d0cf208823e9c38f071a08721d3c929074e299a3e8c689139626323c4c6710f111f065328a0d0f9a1b3a275ca5d0c9e) (ReplayFast.packedGroup 6 0x39ca26aca670976135258dc6890cd11f8e53289690d4905d60ba87e2962f18ac15a4a978fb2211a184c309152e0c2a58ac247077d2c46675821319d92c3610a8cbf19da332443e4b0b94c61b3456586ca9613298c1b48b0781721b32582c4bb0cc10ba61748b0397aa09b45eb4b019996337c1624aff94de36b257dca6111ca162c2cb44f1892a0e442788ab709192be6531834b15e702e43654aed89be298a406c8011006088204dc09b06011846532899f0d49122e56b848a85d30ba407d86111801202e405880d0bcd2b9e348822e8403024c10048eb8642235c4754ae3807a00ec4184ae194ca08a412283de8c1b130c3064adf84ce130c4ba4add862a024c3854adb94be1dec33d4ad9813a0c02569c2bf19ea3422100c3270e1501de03b820095a30eec4ab8307012608a2567c65712cd2a0e32d8a828f9f05041e0415385d601a4179413b82a604ea15fc7cf057d0ad63e782b485b31f3c16c472b8f9e1caa151c7cf05452b361b3809d0e1600a41dd4ac994ca12541c583c891d723ac1144ac784aa1aea546ca5b0b162a32562c0c5009a00aa522c9cb14890fc60aa83f09587021411440638616018c1804883896a131434e41fd935210dc0fe88818a6e2962370ca671402219434f453592261702205ccf90c4a19643704209873e16e429a8838834b0694441888104111026204840b04511d6e3ad8a5a91a729740f38af111a52b062a7879f03890b1667b8cbf0bb503de6da8db701ee0b12359c6b315ce1aa255fc3c1028b051452d4abb840e02141004ab9811e0fba55ac45107e1028e05183c895631e3c3474a3b82aa28ea556c09114a92aae2ca857495531dd43c986949377266c4dd89988acb36d42b28db6954b19541174aa388be0f4a550c49d092a1a7254ec09d06ce0c02310c6210a6617923e7cd170f1e345205dc7cf01762a6464740bb8176329a54ccc9919362ad464347e78b8e1f9a54ac77111212a4e52d8a010b1605143bd868e88e31274238869c937f297c42dc6891491210e4878a6487a712dc1e946cf937e216c42146ab94ca1b3c58786aa8b9b172c2e68220952306fc0dd8a708aff15fc201474b94e61d2c50386f6951f296c500827487cf0d9c014429d853a117c1338ad507cd2a3652d8a010f0e29b2545cc750ba629646518ca503822a2664385ce950f298c1b488bd0a0d2a0e0ef822a8fdf297451387ef10c21c02465ce0d1c1e19346f887608937272c24d44b1919612c2540ca590dce18ec35448719d02160a392c79b05851c86392872119d633b46718cd7157233523a8c5cb0b9a0a5a3a7c26d0d8518d62a588b28c4f0d9c05986348673189c3a842fb86721d3a15fc2bf05f50ace1598ca68f9f02ec65447518f9e1d4218cc7cf1cc90c0e18188710632367a53fc3031b3529be1818d98865f388c197478f94b61e3a095c12d025525264e289191291271e2e189c68f6b1ed452d4945850e25124e0c8e514dd1d0652f879f0e811eb63d68a588ff31fe44e047b98f72296a48fc38d12891e563ca8a5e8f0b16043c244639232299c483891f08c629923d2c38d04c61e922fec4b70bf9128624e84a08a93200c2a44031809a00c24dec9bd14c100264798008949f0e3413185b08fd71fac52f46798c6619e4117408784f6293c04345d38542174a53ec091020929ee4d381fc94f31f344cf882a94ef280429d4a6f8b1629ba53ac533106129be3e68a0d112929b6319868e94d7388419743d194ce249c1e84a698a9e1b6221eca65087a0fcc1e446a790ca299a295ca590a561a9a2e0c637045d15262a485c09417282c3504955844204b4090895490131f344044a57820a2a2408340b78c4e1d3a018c0b702da00c2271c2ff09c6148c0e08c8694ab0414545810893b73834280c9db1c3a1402102c20514b924ce375893294a7305c08c8c148c1715a43054a5189ca0e7a3b3cdb5159a36da195c767065529363cc869494971a4448e898c870f1f841c34a4994be0b0c57a86948dc71b8c57f86fa893b127452d4a4787f2053447f4a4584f22632095c365106904961fa812502560eb24d5ca5d19aa196443eccdf19e910c652c8537135503e621880f8888b17543e7887c842f085c2228a7081830f9406083ec939326ec4e485ee82b70444089815b06e9189667d862519aa337a3d7c4bb0abd0e761ce87ae9407297426185668c8333ac3ad8cec83a70ea450141cf839e074c5384145828a190452c4a43813211b2520ce111d0a3884739832f147f1f3c73149ad8efa26b43504a3d82a623fa51dc45307c928e622983ec946f03fc54c8100946b1de43474241848229ca511c127023a288c52f4a2d813a0c1a515c0490a1128a63bd858b0bcd288e3bc867d0d85286650089f4942f000c1908228942328043474415813e027420a47df8fbe1b5a507c9a713312816166879914ba02741004a03944a27d24f9c059007206424f8ca59028a06423bfc7790efe063a1e5c14307f20f2a211c10300be03fa0a2c145084629924f6c9e3005202cc11449eb8c2e36fa4f2c1050a12024402483ac841320cc40882090455278e08680930209277e64c8c9b039a0754114497586de183604e83008ad318342b449318222044c53840c9819208a2353ca590c7e2684353471381361c4a278ca67092a13c2475c237045522a653189811596)))) (q (q (ReplayFast.packedGroup 6 0x59e0be883f02ce17aa5e6c49d154d2e7e40681fb0441168e47289a30b4527061be89c08f4f148c2eb478d997e16fa2d1c78d14150ece52e8a330b461e9c32b860685331fec15e829910361182120cb9f1649085e1208216875f29641d783b3150b064c542819092030d8c4804a8b95162d425aacdc116a92e7e4cf86910d2620345cf4bcb8b861e6c4754bc9859a1a525e3c37514ad2f162e1860093af12d454e826306ce027458281d903b619c433689d697871e645244bc194ce0a5c5b54bb987ea2ee25dfc3a707162daa5d5c11314ca0e2c59f83de8f6b2eac67a429f869a0a7a075c0eb01c229c20ffc1ff03be1ed25deca6317770d1c366436b93461e341b54bb9967e2a9a586c523000a2c344ef4bb7982e047c60a4b9586de2e52553ca6507922a9c1e1426b813a197c2a8826a976b162446e89bc8927127424a856084d70c044f68269046e0e7c423421b887e124c1a8821b04d52ece3bd84bf0d851c962e68724976314a43334baf81560872422c46710892eb65008a668e971d2c52d4bab8cb2335a5d4cceb19da2d961098b648b1f05ac2c74b0786ce2c1a5d3c36714591eae11180fe815f299c59687ab03b602ba579c09d044628da2f4ccd719ea0b142f486409147335c63a8a5919ea0b1445185bd09c518ae15a862b15af33ac6768641042a084c31448f786ce2bca18cc3191ce517c613683670be10efe1e28ad7077d17a647b85228bcf17a42f34ba584d20c024f5c9eb16a92e8e6d4893e974312742444b9f8ade265a192c36717290c767028e07063a0c945384129825204925ceca630ce213ea5cdcd0d05b123ae3bd86c4864f0c9c4754b9999462d42592c991164a26324cac56f04f226525cbc4e1193524fe6df8b548aeb164c2ba482b927e298a01ec03d007620aa190ce051c0e0c84192831d039d2e5604c830096b723945ad49718ff625c25c9c14f0cc12e461b386710be12e3e3388a42971b148c6654b8b8f3e29a25c4c5230bb516361dd858c921b3814703890d11d52e1e6cb8da891d723744754b859b7e2d546f24b5f93fa2d7a5c1c4e713e92e063e6861096ff1dec33d4b7d94be216e3cc885a92bf28fc75c895e8b1b0c2c18382590b190afe68482be81930c2c03180c892bf39cc74285d512bd2dee04e866c84bf097c35d4b798186026407f4b5b873e2d6a5bbc533105925c648389c312e12dd62d58a64881339ec2048e7c96e7298c05c833696af379c6fc88cb16ae38325b8c09314ad0a662e682210a960a623d1c9190f45212e37b86f30f1e212a3d1c67f141d1926317864915cd163e0ec87a28087163c021465f813a28da1a9c77914b5063e06c80d5031d06961a6899f141a197c1a98581101a06925b7c5cd0c011e16110859f8b3e1e125b6c35114e1190e48c8a25143106163a481848a3b18b432141fb8f861f7a0fcc1fb03f214725b5ca67140213e25b4c80d13312d9e6758b1919d92d8e0bd85e48f6b1ed41154b4594be19fc3614341869a0d02507c7fb141d139652c8537134e139241bc3c9078a12745a246eb8f9a165a298ca590dd614c42b645e982c617a2342ca5b0b1609c2328c58b04df283413745a78b4e20da29ac6850ca214d22d0c5a10afd039e5b18421083e13ea072c0e701ca06323b7c7c70edd21c63a98a3f10e11f662c587d896cb2c641144b6394b609b456d4321921a08a470283211c0d2d864cf87fb133109de472839f04ed21c67398e5f1d0a39bc438895e942f3814703890d142e066a5afc7cd0ac11bd637a86fd04552d766758cf496b720e429985b896b30d9c47c4987930e13e20d0c1ff034208aa3dec8e50d1900ae3de822a804300840154ae98a66057e0af85e4909705140c944a7908e2ba4425449194ce1244253848c96af0c5c6ed45e382ca1b6a0bec17d107513be2f184ee967f12442498a7096071f6c26344fb89f6298a02ac55100a9138e6578b0309c50d5659f835492ff2cfc4bf4993995e2c0c4c9472d967e1cb2321cdcb0c851cde6e587368a0b372c282429196060a42289cb03195e144a2e8cb030ba116fe5818caf0b7d0bfe58182fe81f72c0c07d4523995e148a38fccaf0e3d002e657800b1976334a132cb3f04c913be59f84ee96ab372c6e94b53995e32e25a8ccaf196d2d3e6e58dd4969b02441014b4b8aa2142227fc689133e243c3fd84fe957f0af44cc480f91ca14e42f347d991ca203a3dec7d90f7a2ba4423459d91ea152c42043b984e62afa021c59d0772119a015c0430055121e533848d156e121a5a4c36908d12a7e0ef837e867f134c54f833e968f07fc23746cf8a8e1b3a430c74710c11abe0a086ae958b057c4234abf8dee1c1424e8abe806700cc5624b45828a1a3a08bc21f022e29f24b9c8f5111513ee1b384fa819f0f0406783c492bf2cfc30489728813102411a895e8bf717ec5024b438a9e272c36e4b4194ce27fc27c47678ece368259fcecb098a3b32312cce50c492cf652d884f10aa0e7c59dc58516732cc459a4b3794ce246434e4b358bd22b942f54b3394c609b41b48506911b07bc4464b198e9a085452e42c7858e05f458c88308cdf298c3ff826d06ce11a2237c7150cde179c0b1846e96631a3c23786f68f4705043d14b2f94c21f2457d498994ba335c6718988965b299c25d848b94ce122c2424b2b94c60d345844b23947e) (ReplayFast.packedGroup 6 0x19c4027842280c70d8c133806297032e04532484381920eb44218882987721a44358bc28a1703242854c3984c618325e1c7e5178530de53180b9069a30aa4d7c2bd0d85023652c867501191a1629b89af0d69198e5328a5b111a198a2c3c8e50b0d157634289b883c7157435281e30b7130d61b387770662026452b4c3394c630ac163828d0ce130c642a8a7496e304345b845bf99ae16fa3d5c0970f552a165428a5897f3239401145f586e6027c2fa80b9022a295a2cacd8d17f1100e2ca840293bf1f743db41eb93be110c52c41e983d607a407f40a7814e023c101414994ba05243304c2f944e131452e809d0165134e53180bd0696134a616ca6305122cca615ca6306ce2c2a3c2c15704d20f923b4c7850ed23a0a614c4b7080d309e1d6825b07dd2e7e47285370bc915b629b856c90f3298c26f887886530d945cf40a381460f0217ac32905e90c7e31c831e8f07141439c46a18f061a82372c9330dc93096500850e901323944044c238c721c12610c23507592f265338a01181929de3c08a769473055451c4a77897e1b0a350c8e30d4127e653b8a66925b02f436646a193f21a821accbc901fd093e47282df019a092c12783588f0b39ac266892c8bd3143c1be85e882f30d943c2417782f205da609c2cd0d290d6e02982231825052e0a58a38849f093c1ad487994c60a2443c4c1f896a25b260ec7790d85306e664887d057d1f7e1d487de955b04345564c1982960fe447f4c1386de197a0bbc177043930463bc8af6957f1fec4cf8907157d05f665f8cc902fa296a607c9210ff1303629d8b2909f11c7650686370b161dec38e4c0b821a29f2604c0b9044602741b389ec95ef1b0c57b869497b32f6452d4c0799ea0b625d8c2bd176130160b4822898070e9c4c64bff8d122f525dcca6f17712ff609a863d063d2fee100878a9453171c51447b38b8623aa1aec7b314b90d161a2835d1615006600c8bfa963b2c7457d4bfb802e006c4824ab19b861cda4f8cb170cb2296a143c19513e22ac212fc28704bd2fe66d086170a390d06141834097ef12fc4754b75874e2dd22b2ca63068a0d7c36540f781ee08d42b24bf5868a0fd25bac38b16e92fce46b8b2e97e30afc4d5ccc913552fbe52e8a5f10b52fb63fd8b5a97d30d9c4544943850e250a5f3c36701722c2a164c4bf15b5099613282c8841f024c0834007841e001a520c7531bca1cb46ff8a4097ab2f5452f40a594ca29640a183c5014a06420efc1df14b52f9637e86da8e8f0e7c3a34be383b204ea5f0c49d1402121a171c2e30781192e52e87990c95198e31e86628a372154459815d10610a7e47a851a807700ec14f4bdf8a9a1f9a5c7c2690fc22a72516c367145916a613d85a8865f0a345c7877685370a6c1974af194fe36b203cc1db00f11d1e2a3884683bf162c3bd81de8c972974325874715e12f7652183aa97b70e7c3eb8547116522463f28890805f305c0178c148b0f161c4638894945b12ec5164b9394ba12ec0ec8b928e0b21843824bd98b161dec347417d8bae05f25aec7e516ba08825ebc1db07052d762a6879905950c7e430872685cf0b9c18f43fd94be1e641fe409b8976026a162c2c516b92bc627a8af1103d28a6472852d1451194652d877b0ca11dbe488876e97ab03ec6008bcb8ef61d025e2c0fb0b9d2ee66d68bab9b862d4a305c347058d166664c8c9b1156277c60084e1000a153c47a85990b861e7c3054647897e2b6a318c9130c62191c5734b6f896a12123b4ce590ed12a563f28a949633363458c46359772299214cc7fb13a6199c4928927052e2dbc14c8634972f37fc7084b6f8f3e25cc2a787db0db206cc5b74b4f808e0eb25a6c09d14ad2d1e338866c83a332640e88c9a96330be430b893e961b276456d43cf879e20da577ca5d006608741bdc1db06f528c658c8b4d14b91a6e518869a923b0434088810f175517a657786c086f72974111837a858b335c52e85e9161a0b122d0c5c50b411cae5cb8c988deb326437a8c9a8e1f29843878b46855f0abc5314649923a1922181c72b06050a8e1518302859f1cac16742fd85460b3a132c26505f90b9e13282e68e6f2d3c39b4bb5969e37aa5a9cb4f1bd10ace1598b52817702ec5a942d99a1e0b625a8cca516a106160c28a5c88df1c3c2374b919722298a4ebc9d714b91c963928a5e96df2dbc52f4b4984da2d22425c2751095209e4138a6296bf2f1452f4b57976a298247bc8f714c52cae5af8a6091d723ac52f47a393861e8a3b7c8630edd2c165828a5c89e313c453344fd887626a421b84fd097107f621a81fc82570474095455b825e04c42ad494d871205bc21b894c928b2cac53147d99796297a2c7c3990b1d086e26b821a867f1f6453042c7867e298a0b1c163058d0e361c6894485372d5c14d478d806a043c0de804700dd0ad63c682b4815f298c415828b015d2e7e2948b9e877f0efc532459d8b3a1e125e9c2bd101a26425e8c931136928ae0878a2a90bb025c10e40af850e02ba413c34b10b91aee0e38826823f012408f810284a7094c35d4bcf916621d42a8837301fd00ce142803284df09bc52d416d83b2076c140416b82da05ac10e45bf8b7e0ad2595c27f165500ce0b6803296030b34524483f9a020afa19ec7990ee50abe157833c8f6b23dc53145eb9776298a0bec7b51601)) (q (ReplayFast.packedGroup 6 0x65e38081970c0d20263fd880882a3054420b446594b214dc23241fb923607ea1a9ca5f06a62afa02fc05f040701ac10149ab94b632fc4d5446d921e11b2630ca6306ce2ef249aca5b1402162c37b48b9926a22e24e0c36513810086147802098af02641f3446d93fe26ca045c56f16c101f603e808b08d931462aa8896989f0a5c5334c478712114c495853f02960dd4617c04702b100c61478030984312744f0848c90632c3c4184c1d84da298c1b3850680bb06f4023810f006a017403747718b8e17143b845158a2a15021afc35f06862c2a608ca5b0b0a2742357c85507690e4e10e83930d5d1c5e52e8655154a1c5c38047138e260872457c855115d18561c48614981f299c24a838b1851291e25b838b148d230e4bd88c28e5b37946ff873f016e1d4c62b872c981b24644e1898c92fb24644e1897c97fb289434c4bf7862e38323b7c8050edd2f7e532838b112f299411483ad112d147e3cc851e939b153c4e783cc89d327342744bd794ca10dc2aa48fb8afa2cd2274c8fb09d120be4178832861309a43f08308979709b41b38b0a95670d9c18a499394ce137c278481194b2050c0dc8a848f83299c4dc8b6a8dab299c24c857289c7264c2718a588b2314dc3c085ec83df299452d8a0d0c7a16440f787c08abf309c2af42998532297a159c2b3193202ec1498c7518e62acc64d44318daa10c20f1c81103c506960d28a608e1f1c5c3874bc38ff631425c1c121188d17a62f48a6096eb2f0c52f49af935e297a0bfc17f14b129de53b8a5e96df2fdc52f4747826a1d1a5a0c14717f91f7e09787de8e0b1c1452d42c98592297a187c131061d2c8608e8c6096132c2453149df944a30ba485c90b13bd2c566088a5e868b0d145314b1387362dd2343c68717bd2c365e58a5e95ef2f5c5334ae596de299a56ac60b14c527be5868a5e90b7216c52f41fb90c607ea321c8650c8526ce533869d164213e2371c6e314b909f64f78a66847309f411c47ad8d060de2350c7ad14b10a2e4d986a080a30a2c0284abf95ee297a557c869181d0dae4fd836a92870e8c4a145a190ce16822cfc8670b3d2aa653184df0506182a29ec1270262299c512853c9543006c00b81ea94ab297c3bd8af6941f20746c645f3893a28042f98a6115aa2c5212bc85704ad27ce11186b89133130c29f44c193862afa257c4c1095e2a42439c3bb061121b63198c4e909b1dc444686aa80970f1c0258192908b17e45c147978bf214ea384caa914bd1ae604e83e68aef243c5a044038aee100a354c79714b116d626285b480ef020403b44f3983a297a211cc0d14cd010e0218a5a87b7092425c418b9396283a021c04314b21dac021886d10de062c52c89a704f2249c31983db0d721aa43bc8a5e83170b2452f40f187f6318a021c9bf14be296c021826d15b5010e4228e8d10da21bc13c892713962d8453283890ff626644d4812118a221945318ae514ba08cc52d8043155e0b343228a6101e20a2421687771166025c2a886c7021203fc1178373028a2f6c22389f3184103c63c98009108a21945308e8d1396249c436886f04f21fec4cc89a916c229941c485551642298c5728a5d0242296c55089bb18a2010c55782cd0c8a0894279809708460b3453180290e120da41af88b30aa21b1c084822f023600e40a28c650316136407882c688472b8411a807d08da076c34e89f70bf221cc4778bdb06d2295421181190aa21ac444c884c89e721144328a611d1a272c493886d10de09e43fd899913522d8453283890aaa2c84531812104662a8455782cd09e6051444886c71166247c61e8175043a008457044f3908a3a34436886f04f2249c4e58b6114ca0e244328a611642298c090823314b62a843fd89991352191422383c107f6092411f8175043a00841d68235187a240c5ed822b162613ca61ec3691879010e4278855108a0484436886f0c8a08ac02187a114bd010e2c2804310a2214c2fc879314bd010e1b580430dee1dec52f4aaf8f3e297a422c86d10de08842a68a5f18c10fae1f78aaf07d510c63c986d3108900263d08008861f296418789a7086124ee1a4834307e9225e1228aa68cb727fc34e404b809624ea094ca5b13fe1ee2092c65b14b5048e092812902460eb2218c633086113ce44b84f298cf0da4029842298cb29941c483f5088d2b9652f886f10da2f0a03fca61069601fc175482f95ca20ba32dc5850cb5318e0a2844698c3200c15e87e698bf15344e584288f671ecc52f4c5d86ea08444984b27964e264218ac26d0d990bbe18a82ee96130d2c58440b594b21e0433a80b49503296433a8a808d3f27fc34f4c5b80fe01e262cc9c3094508e6130823898af3a147398a3f14d60c5c7084c55893a27fc24341b7808e06da629ca5f0b862b6a55cc68b14bd0f9655c83e4947b12dc51e430584d21f84182436182260d840824c2789be298a1efcc270451090e532822904860f7a628c297134e126a627c7791421052e11483ad029531361118aac9423284452d4c4b8aa221023d6c16f0f5931260ba813a8f9f299421b87cf14c9083e086820e810b0214103450b837206f43c5825d0a1517be3c987a10bdd311e3298890985330a45334b27964e263a622c06d00be0c1a205ccc9131233942054c438f1e1b0a620c26d08d11eb621b87ac987f130c1864c3d843a) (q (ReplayFast.packedGroup 6 0x13ec1b38b8f05060a343f88b0b155e296c500827d0462290c3f2827b040a0f8c50284bf124613244368b830ca60f344e6896714ca29640a2855107f60e441c2843704ba041c07783c501a2093a13eca5b010a298c613826d09f629743f8828d0eee13fc5328a5d097617ec3b58c4914b108161b38a61064a0c3443288c9137905d60ba83928293296c0a4414f869623da0a4c085184e297404e84bb04da17142e382d514c613ec1d48305145a1ffc3f8855f14ca132413e4067810a309c52e84bb04da298c27d83670fe22c2c330814f065e019c17083d9091d019e52e84bb013a02145318c2704da13ec3f88205029e0cbc03381490446298452d8a5d097609b42e186430c4d0eee00087a8810b246458d406180c22b0a034ca2714ba28945318a2d15ea171459484c500d21ebc0348a2714ba02745318af5098a09b41dd8c2709f61fc455784bf0d06021434a43bb80d2289c2628af50b8a2ca41dd898c8f5f298416a83bb13190b56531826d184e2f2c27d82d505a60a3c3f88bdd091d0eee52e809d0cde201424082bd0d2a02161668085140901a65138a5d144a170c5318a2d0b8a2ca413687fb00d20eec35c82cd14921f443f28c270f5e1fc427d406984da289453183670ff6289c52e809d098a02cc5168af50b8a279c4ee8a61155e239425f897d0466309c27d87f1065e09ec0348229000607fa3d7ca2714ba279c594890b0f5d1fe64858a648f5f1fe453287af14c121b64368a5a966b309c5e44b158cfe2c52375ca0d0dd522a6531836311511f7e09884990fbd1b9609b81330f32195c3724571896a15c2599c9a9086a20ca588cddd14c21d8c5fb41638a66058c2f247af984e1eba41ec80d1079161e1b28586958f08c43bb43ab94ce137c2464037806e016c284436d8126311452b401594b6299c54687c080270054007801314ce0eac1b64aa3984e0e6c247462d927e2d543b3862c8f6f297c599877b0d8509861308aa28d3f2394618455b944a1a7a13ec22109321eda117c447028a08bc11084990ab60f2424e849504f92a2e14184df085d28de1cd8c1e8f4b0a343d249b7961a296a4ccc9b7133626624fcc36702091d6e0a3875a840729f404882029147299c43289f88e6700cc10e472f94be1dec52d468b82ae2e2a0ebc1d70635159e52e84b70acd173e1b384688b43321c221887c8a47102c5cd415987ee0fe41ba836702b2278c5a743ef8f520e02185ca650712154a030ca5d012a018410340c981920fba12dc25b07ee0faa12ac72f0e661d9c6d641e5997e102a0f0c5a1065105f612a8ac7018e1c1a008c30b14ba340415f8a5f14b6004452c868b17aa2a2c0be8c1b19d62c442928b6703c2148c0f28a5b1619079652d8a5f0d162f5463a85cf190e297465f8a5b14be1a2c5ea8a8b199230040d78cd719be07944518beb17ea28da451cc7509c6228c5db862893570ba42e7430b94b60c2c52f4969803e298a008ca5b0022297c3bd80fb1802170c52f879f0d890f4e3bd858b141a2d02008ca8b14be05f463a8011190e173c2918a5b14b2149460d830b8ef61e64344869481bb2a0c3a588cf165d004654580111a0226ac15f40ab8ff62f6a008ca8b02fa297c63a8a5b0d121dec5868c01166a2a2c52f817d14c6340415f8cbf199207941118a590382148c00880b917ea296c3448b0d18ea041418580dd0f520f4c05586cc87a71a2452d8b0d18ea03fc082830b036a067c06d80d70f520f4c0ca800112d2299259acbeb09c6305c60a8a53176e188c59a8c1b0f321a52637c7990a6a2dba5fac36714c525a62648bb2876f014c1b48a3687630ec41db8a849273252c040c39f16ee24e2008c39b071629945fa801108fa02041d3899f18de272c4cb47cb94ca1f2c4b486a498df1ffc5ce4c1b99ae32fc6808c1a858b0b1415f4bff8f8a1a925fac3a30cda296c52f8bff15152a2656d8a5a907f298c3bb83348cdb2fd441f430b980219b407d8a88816302c4063830a97eb1ea44d5487d991e2e620fbcd01173507960fb81e519ae33ac43e46a58d4a29920bec17d1a020afa00fc8bd1611007600e801f0036299424a8bde97cf246458d49d393a6114c33a86dc97472f9c5314b6d86a22fd2252c21f17a11286585856516d9094612580e109420944252436d94ce137c3d4836c94f714dc53d46ff99c633e22b6c9a70ad901c66d08617174501860308071060d1be664c8c9b0df21bfc5394c6d94b61dec2be863d0d1d1b9633a86e494d3272c5344c63857a318a2f6c58b0bd931a62b48c68959f271456744f789ee299a635c4c509761a72354c1450d511abe1b68a668a8b15143574bfd97fa299a634c77b16092bf63bd8c108e8708ac430859b0e85263e53384b709091ab6406898e8d4b1a9457e86ac88db11b45334c63887230322c6c3630b1911c62628470966b2c443148640931b1a244e2898c88032394200492192421f742ad4b058b0a2cd2536c4950709101624e849513650ffe24a84bb091d097e11f825e84a70ea45fe423b8476094a0e3ca6d14b5056e0ad83ff080a24c20e1c1c3038d1d7e110897b0d0d149664d8c9919d633b45b3875f09c10bbe6138a6306d20a246208adb14b5020e530808305dd071e0e38524829f29740a78b04889305341f643f388920fcc1f5460788a20e6c2dd4385896a0e1227bc4b509ed) (ReplayFast.packedGroup 6 0x298a053ca5d014e11221b6c13111850d262f98a64868304c45c141fd83fa297a117c8e1045d0836344820c830f0dc40c3433b8dd62982198c5cf14c50c8632d8a66863b28244d6430f82661d1a186c57714cd0c164338aaa85df2c5452f4021818a00820fdc80103f50bb60938b2085cb04b418742d78ffa1a1a151c1350eb50a761f78a66850f0d3447b417b82f617a213ec67f134e2c9a13cc9330c721ad2138c68916bd093626f83408497162c2c841fd8b8e288a0e4c36715e506fe3ae86f683271c840c941bb8ff61f420cecb9b0545064e29182a28303272c2d5417d81f60a82067c155053902c652e8cd50cb21bfa044c79b0f65021e1c680bc80cb0c840e481cb0639012e53183670676309c0c082710676033c21b804b05da0bbc613830510ca298c1b3886b10d20a0c146828f14be019453182ed060a0cec432817d10d621a45ba40658ebe02c41198c330ce2087462b8b79013201540828057049a02240c9806505ca021a0c9c32f03fa064c04c8a4308f602ca0c9c47700da0b5c12585c88303310456d8a5a819f033c532417d81720d9c52e84bb013a1fc455d89ec819f27a44358869139609e45b040b194be19443af404b80962c7c4f48882809709c419d816f14c60d24241804b08762a2c073404b8692120c19d8c27060a219453182ed06ce06041388a5f02de09f44358869009608cc03989b914b628a405c89e3066a106c542850b037606fc3c584c10162033a025c86504e20bb4182833b184e297c434886b057a0d2413e8b1f1866012c296853913720a1c13686c30ef6296a025c7fb184e239423b848314be05bc531836709fa29e4532830d04da19c41988c4302fa10bc5498193033a012a186c483184e298c1b384fb06da1ddc21080990c4e1a844958067188506760ce830c850f297c0b78a6306ce13ec1b6877714b6194404c858b14ca189c21b81b9050d0d265be87f6867727a443588690ff62912186c093188a0402182c2cd1492297c435886905790bb61768a5f10d221ac15e860085db297c2e142dd8f1e2afa16ac6830f3e273214aca5b0b16284213eca8d10d621a452f867d14ed09c64f48a5904e2309c2d78a5e84e3296452f827d0cde09c452d427d94be09f452c89e914b621b41de82710ef2162443b86bb04da1c6c4d3820884fb29644f4886b0872269c24d41d38a26074a138c779168908be428861b0d61069e3598a5882bf0da40d3415d82ba057a113c7f1126d08363cc8a4883e7163c45e40cf984e033c250417382e620fa0e9c9f10b7d069e02987aa830f089c25984db0529052653184d706921b2a094ca53176e18a42de406780ce24643fd898c810323b4365406990220dd2033c06700d209b4613814914c217142e3824f14c613ec1d4836717961ffc4768129026208cc32a877714b619e452c808114ca0e4424a84371386061c16e82d103fa1f844a383fb057a08ba0c3c3c1028a2b9a094ca63184e09b427d828f051a1ffc1b3814914c2171c25f81290976027416a87a90abe0c341834129897e04a4613826d09f6298c033824f0ffe2f2c476890b13c20f12094c1d302922984532849504da019c18285c715ea309c1278a6309f617141d48c2d179612fc0d381570c9e09f4176827b072223b43ff812909321f540c38a63179623b43ff8c27049e17142e383a915ea01a44d4843714b214dc25685e5105a083442a839f0a2a166c30c835d0f3a27d42fc8a5a830f0f044e18145072504a60a48a6114ca1254136806900ce0c142e38af5184e093c53184fb0b8a0ea46168bcb034e055c327827d05da09ec3ee88ed0ffe04a40f987bf04e226a421b8a590a6e12b42f2882d041a21541cf8515030e18641ae879d13ea17e452d427184f6299424a83910ffe0d9c1e089c3028a09c404c870a84e31ddc3e78a5914b61bbc29b85b310c22b142f2412994ca12541c887dd0ffe1b5c4f0833b07820514347408195ea09c460881290bba0e7c4188080878b1f146188af50f7230441e285dd0a810f163e28c3115ea27443dc88288727296c37785b310c22ba4459427d94ca23b43ff83670492248416e87df13c207f413e833b935210dc44084b883fb02640fe8a4284fb29943ff828f051a1ddc13e8a65072211ec039870707ae111a13ec17514b204941cf8892834f05245308a65092a0e4461383050fba298c5e588ed04da13ec3ff83670b8a171c1d48af500ce01a40d3824912421f7c4f089c312ce0e1438583fb013204944468777073e01cc5998446834f2984532849507221f745318bcb11da09b427d87ff049e0bb413d81a704f907f623d8306834f2bd44d4843714b214dc41685e510aa069c38086fb0eca061c52841d3896a05245308a6317960b4453284950722309c61684bf0fba23b413684fb0ffe093c2e285c70752019c0348a5b03fa12643ea865704fa26a421b8a590a6e12b4416885510a21fbc3ce87910bf2074a0fec2d111da195c52d8367082a1f743ff830114ca1e644e7881f032e1d1c1eb822b03fa2b2213eca65138609f2186c4990ff10c160a48a61184e09b4170ca6306ce0cea13ec96707f60f22127c5f114c5060622b82948293019c52d8a01029206044ac42058ec6232a0a4c067155e2dd2077c6210e9502164e78b5c80cf05245308067139e02146138a5d013a12ec034826d14c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c11942a9874e243c24242758b02219c4de423382de1682105c135028e0c7a0f0c453086a2a2a0b0c69f0f8612fa098c4630b8a171c0b0858b0ef614a42fd88e50e2a17ec0b0858b0ef619bc098899f07a627445f641318ff6185c3378d8d0716118c2e18c0102fa0f640b085fb0e3e31d407d83e30e42296470c806704ea09b4531858b0da61dec72d820b0ff6270c337838b0bf6118c2e385c50a52298c0b0858b0da61dec2a881e1146607ec3f086910c9219540988967028a0fec11985c304da1c02119c8250e2e2d6c4d48446841737c427d8ae50cf2258c31c801103ee12746ed82cf1b2a10c40ef81250dee19cc22b856716b61d346fe81690e7e285c05b8e1114d628fc1058233055236846d4893f1bca37e470685011cbe0d543968e8c84171fec0338679093a077c3bd812516b6266c2c586f70e8a258c2d185c70b8a14a425f87c30fba2bec34f822b01ba082c5178ace8e2b29943e68a0d133e1fec3f1824f10322a0a337c24f08c517ee23185c304da298c2a8870114b9118e369877b0d89058653084b508c6298c2a8873714ca1d1c13685c3049e19bc380836714ba1c544cf80810f9605842fd822a8e8f1b4c3bd86c48e6f298425a86d30ef6146403386c48dc3299c51286e08e5b260c52442a9855222f425a8b948e3f17142e38537134e2554400824f08011c6e50088651129156e53389090932156a383c7a70b211c061b3870082c31c1c58781608c5b18b46f2401f98b6007a2bbcc8f0aed1c56483899f0c9225ac5ff84be8e1f04fc634416182c229d2383c16116ed1c0611188f88b271a4434a435d8e92164c1ae46fb971a0b62379ca670736137c1c04447906e111c35d46eb9766246c33346d78d221b52365c65103be270235dca6111ca092458e895288b30a2422c46b5927e126a074ca6110ca03a20f9c15f03e515fe19483650afd1ace13686c28d6330641ef4639997e102a16cccd719be18e416c45b1848e12540a942c195e20b021e7cba9162d02a62d880a9079d19ce6ca867282f3152c0bc46a982e22afa067c4c3019d1a86324822a8d3b31043614333813a0ccc361425f872e097a343c17102de303233cc4b50716123206ec58b12c60372339c457057519ae47285ec8cc31264129465f94ce26e45e4465b94c6137c27d460b8c16298a327c86b179118fe1d486728c7332fc5c4451794c23774396440f9386292a1acca67096a0e6c246432194ce242419042f394c2091c24a82f285d72984123849505d50cce136851706b109d675c80671d6d09ce5db8ad682130244086810880b3296c506827304ea0ccc379402d805a016428440399352103a013c027007214222ebcc87063617442eb44a18af2012c4fa42c197560b04250462986ce197a074cc2514c1038607080e9154d081e1668799040d188652c84371021186e229861483af14ec21184c5188d074664c8c9b03a2075c0f546198162330420545ed8ef617b2300c495090d14562a885148bf72bf452d413184420af455240c58262031452e8a5f0f321a2452440c5984e0e141cd8001044e1ea406284fa8a430d9c5e342f185e21a2416e8904811b29643bc808c8263049c0978131093a125429084c08be723b41a3856085f3365c17c45e98fe22e72102c205162117761e68b8914a61caa1f8c45307e1176e4728b2a8b4310ec54545679562040424744b985d2168463a44518ace298a1f5c26709860dbc56c431b990e12e215dcbab094204063b38da881db0f3458b409586d228aa02dc09d0051012652f826707120fac04a83ad08a2012452f8389098625b40ab80cf0f3e1a24534404986de012404e805b0512298a02dc6890576016c08082cd149102562ee85db14c608941b18289012a0e2413383f3187e03b41368adb14b503b608b84690d9a03b418d45dd8d12297a2edca5b14a9175e5c6896f0791174e096812f14ed173e0878c2e85d30ba45cc8b51153226aa2e4ca5f0d1218022dfc5430485164665f859114b516ae13488488b232b4c15f865919ae2e22199c78f0d51026e141809b14ca241c4e187ff133e265a04dca5f05020a0c11885ab05020a0c118816d0242049c631809b06662cb204dc2830d2609fc4e187ff164e20742c882690fc2026a2d5c5290ffe1f422c8c54d108d16363d18a5e8aef2e644bb80fa84b312645fe401b86c6006c12c88728acf0d8c13f8bbc89cf17e4273869c8a8324b45314539837a06e42c643eb88a20faa296ca61141a1af228ac0530db1144e0ec85668a17123452d849d0c7e28d227ec66b126511961f1898882ef298c26f8177018611a21e3c78708c90f0e1e38abd0785138e34482c289831ef453040fb81f62e645a88a99178912e60be8c8f16a2168463a8bc4896729843e68a0d163a0cfa256cc010111064e38f8192833b0f641f1872113120672148c17d052112866e28b52893737145da448f9b8a1cda23dcdc31769095653f825488af29fc6d7443194de0952217ca6f1b5d0b6667b82d8857f33dc15f42b3856633321f7c2b3199d002e159800a817702ec66643e38176333a1ecc0bb00150f5e27185d6879b138c2ed43c989c6332a174c2e90ba50a8617482a081f703ec2e943c58f4210c20d2c34b034909e609c8278844f2b2c11343bd8e2a1c3a1c9c3ef14cd094e1298a6686e331bc52f401f803e) (ReplayFast.packedGroup 6 0x186c0a8886b18560ab425584bd11061ddc040829706a230d420d892716f214bc498883d0332095a026c04706ce017c05c8b710162004c3bc8a5d096a23943fd804d0352311a002c005008e017c531828303590016058880901620bbc53180b1134e0d9c02f80b916e201640238a650712004c61380b114021de42298a5d0f4619fc0d487fb1256173c0eb8c47045221ac6158883000a0d5c14b817f0a4e218443d8a8e80b3298c0238a65086e29741c480b100be02e44d387fb18560d5c02c40b194c602c4530805f028203ba064c22904ba0322058c01309fe011c02f801314b202e40b78a65086e30ac058414180be011c0098c2714ba298c565836701722604530814100be298c05c804715960d9c4c0801314c229640b78437185602c20a0ca6518760c32090cc2707f5039616e801881632a4c072404d944e2804250877900ce012c3f58a2309e60ea42c088350aea082c39482090d2e1c9a009c04d002619fc1a9404d8162017c0268a67008e137c53140b1824202c402f804714c602e419b41218162048453080ef00bd048602380b106b2004c24e877914ba197410988e50ff6269c10440b1808e299c26f8a6280b3084c3bc8209026604fc2c487490e0a0ee435183da807b3654038401394ce011c52c801308a608cc531401394c6299c0238a59030e00f402c80b114ca267c1cd84b500be004c3578c5515ee1fc43fd8941107e0dcc09089070262270c0a08a65120e04c44e18b8112a210a20a0c42914c2254426986a504920e72090ca3b04d2222a058c047129a298c044ca670fe22cb202cc03d030e013402f403d808e017c53180590112299453384b5008e0e6c53183ab093a29740588a59133e1fec01e405994c20d2c5d1403d94ca1f34531805f008e239405c8833007a196c2d9841b00b204842c485810ade078a058c18700be02c453080ef94c602e417040b1831e185c6808d8d18ea0a4c1ec8cd514ba196439182fd1b421cd460080fb07c602c45cd8aff1562299c0238a59030e0224532899f1cb21fec1cd8eb900be37c43e688e5102e20cc42b878d0812243439c8a631c321ed457280b7069600446ed8d9500e210d46f28a6b1bf2383428081411cd621c2044ca5d0112061c0238a670736017c531849101dd063e0c380471282017a0c3c04714ce137c531417789be298a076c0ed0b290506532804700be0934483899f0f96137c3fd836714b223943e68a0d103200f41d088610b12016420d833481df296410d843706ce02e426f816f17460cd42b28421030e2a445428141031e30d202fc05f0b861dec33d40dd967a20ba02fc0dd00be13fc532405f94c6011c1b384530ef6017c1068a5d09860554111867b04da27cc101861480bf298c02387fb01ba0dac1c4836713862464077826d00ce083452e84c302aa06d41118701169a27cc02f8551075a0fc4134884710a6214434489bf0e121e8427340ef8ef619ea051c87305a2028a06eca63008e299c26f836709ee0374531804714ce137c1cd84b506ce2aa418f828314c229642c5850b14ca293c0bb81e081bb1214531804714ce137c3bd8359093a04941b3837104da02043fd84d114ce011c531836706e209b43fd84df01021dec1ac849d024a258c53081df16b6299c26f8359093a1dec4b18a610b161bdc3a2872d0b46266c3ce80ef01b91346532899f1271121652e8b93187217a21b8c04714c6299c26f877b06b21274092836706e2011c1ac849d0ef6258c530858b100e203c4728bd90bce2ce452c8145000a2cbc0b7843717f606421b8ca65133e252c3fd839f105e1f141b8447b95a617445db838f15ad11762e181390e1d10d66f88434887f24442ab44358eda04046fe41279be21cf439c8dfd062e376c339410188f6040424d41218242049c3498724871f305c3118c1482c323940b085e684bf05544d387fb0cfe299c25d85af08c20e9c46284850726298c0ec825e809b299c53181c9044602741b387b5009a26d461c80d1072601e41d243338d12272c592425f813a0d9c5a342118d121342023c27114c608440238a6702aa2df44eb4215873e2a5c11541ad869a06b2109c779026a051c611421194ba2df205ecda115e210d2041c05104be163c3d480bc80c7018c421401b869614e40de81b908e2020c00d41b58986099c4ba41ad960e298a023c7fb008e24644c641a3876a211c1b98ba4808f271c02384ff14c9011e0d18a630ace130c3bd86890666011c23181b512560e9c3fd87d08347271c530856714c61dec0d1877b14c228040d684a10e6224d20d1c935034609b433d41a3844602744d882150426130c31340698172088c0ac809d06ce26d452c84c302aa2efc0d18899089a105c034852108ba10fc0b4821117a105461c781508acf216c52e453f871616ea0d6c9d9124a249c530877b16de26bc2d687291269068e05c836716e2280446d8bbf034614fc02381ac8a77365c6d489ea835b06b4495822888c70d9c568401b803608a204dc58f0135115e5278732854733b41518cea83530b3420e41a3817228045df88db0a7e115c0b5888f02b206a40d188c488af0d9c05c809916f214840d4892a888f29841be8274872b299c29d8395098a030221ac61717550fee5338a2706410f4e1f181e503ed0d5628286730e7602dc52040bd817a1c4a18fc4530467)) (q (ReplayFast.packedGroup 6 0x88c53180b90026299c0cc8a65000a021c1c48453010601a4531808700a6004c0cc8a6514ce0dac3bd838917ae1fec21b8223017200140ba89b3080a27dc5708c0b06e60f144df408394c2228c4328a01098a1c341ca89870c0a09a4041814a810f004c53387fb00f501a60348a590cfe1de40098a6702ea062a041cc0b02120dcc625407f8ada2962034c50314b1014e52e885a8077270c4bc40338d122d7a018c77d1346282a009c01318a5006e494889e80272fbc1ad80050026006c0fd8bef14c61fec4e180530062137c207877b097e01a43fd84df081e00140fd84bf0ef60664532803304fa136c10d89c3092a01fc01d86d30d8901fe1a5840f097e02e40cc8a65000a2c9c5e9817110ce04ac201809f16b606e411b811301a6036c06b8375032a091417a8a9080d301a4472858b0ef600143f089c30ff6088c05c886702561b1404f86d303722f3c4208115113a17b440a86c080d30af45e987030da600ee00281fb097e1f844e187fb05da22cc420881b00fe15fa019c7fb081e163c4e1834d01361104019871110ea215c40e803b17a608f43d84031833229945f7801b14c6004c0028643017200c4034407f8bea19aa034c19914ca2fbc0348a6301720d9c3da81c9169a036406a81af033e0652034c01b0ff609f2029c19914ca29644d38a6300361fec62c80050026190c5f780b90062006c52c87fb04f900c6531808909f5006e5f7822314c602e40cc8a65071612dc00d8095155a007a00dc19914ca298c5f7838b096e055422680530436006c26d807e80372fbc531819914ca0014018801300362194034407b93de1f42018cbef00a60664532807b1b1a298c68086171b420e2c600817d07b2001470c8031197e3a3405d872105fa1cd4041819914ca0e2c5f78a6300a600c412f408398ea050407d852280ff02e41b3809d11322d342908c5d02d1006e0cc8a650ff60e2c05c867f134e118400d85fc806300c44a6828d053901ee1438a6280a72fbc0cc8a65071629644d387fb0cfe11842fe8a630172006a00fc45f0d61004e0cc8a6300262994530801f00a62964041801f000a0ecc0098a6303322994530801f00a6296402884950716117c1c68131096e163c3d485fd0ad606a4043807b00fe06f43bd86a9076104c600f8a5d0fb1014e3bc867f157d007e0098a6314c2066453280b90ff60da40298b0910f2209c0a484db026207cc00f850914b20e6413e815b147904c652e885a8027004c4e187fb14c2298c098868909be292c37541b986ce295a098ca63069600140dc8131070e0b1a009c27114c6080c102801310b5081642d8a5c8407298c530834b0f6907e61488b9883c71de433f8abe8027136c26b80b9096e0d9c3fb801316f611f444787a883c3141439d419983321fec19940b18746098203dc4b708be01442c78a4701620e2c0d483df090201ea0ebcbc5095906e61b98af8807b363401e41b5915e1f5a0d6c7f10ad506a6028817e81a30344082405d82de088c02e419994c600140cc84df08d9066607780050965063e50e8824830f29740aa837a82ff0e94130821c82eb2764191415984fe2eea0a0ca6714ca0e2c6c6807100222b92095c5c5025504864e588b28163299c1c687a9181d028672d8a651d72379c6ff8e1114d628fc4bf8e5f0a0208144b18dda80e3185c6d08aff156239ac53284cd1cb63ae46ca80710202145c326835512c6376a031c60114cd017e5298bb717bd0166531828d0661011e4d389290411006629d8de48027088c04e80b906ce056c0824005802613fc023805f000a00645328a6309860e2451c80b90036033c51d82690ff61724301888a8037088c0ac401980321e8c009401994c601645308019029e017a00cc0b1008e004c613832112ba25844a78a1f14261064031805914c2006452c816f121227fc002805f0c221aac3e281450c6e1734542879500361fec25387f3063a119a031c05914c2011c52c816f01620014261805f1812088c04e822501720d9c0a781b906c227e4385812102220c4c4d8843301422a1202cc0b10f9a0064009890913fe12844a7899f0d4900660238a5902de0014261805f00b2188400c8063181102c605887a3002502c65328019008e001402c805f0162018c53140b1808e299402f8a5902de188400284c31812298a031ca6114b205bc310834b05e101661c484c304ba0fdc1f84019808e017c52c816f0c4210dc1c4800502aa004c50080b100262804023805f14b205bc3108389000a05542618c27166a193c4348a6300b20af416e80190282099c1b18063156902c64a689190ffe12844ae817f14c61164146828f02821ea40ba806700960ffc11880b082ff0014261805f1812298a0a8c00b0e4232fc15941418c9e2abc2748a010ff6270c48c8b37057a284c55f89990eea1df42db84e708ce23c41da85450a96197c324802b0c261c62058ca01123212845098795155e13a415e8abf058626643be88450b6e119c47883b5094e15142a585f703f2088438c86a080b3088c04e8a6301720d844fc8a5902de18845d18c0906a2036406a84af032900160028a62809b36346d0861717710016023800514c2017c1a58ba2800b02c41778005008e017c5b98a6301622024532804d06ce017c05c8b71000a02c4023801314021de422987a30352173c0ac81d7188e) (q (ReplayFast.packedGroup 6 0x1a2442d87d114ca300c52e8c0f03c60e0453041e38ef6303c6148a61093a162c472844703c6143a1c1c7fb0fa2103c48d82c887030e2c614849d03bd0af65328a0d05790dce51986570f321d0a16dca6106fa08ac5f08b2e855313dc15442bd94ca267c3fd877b11ca28a43e688190ca2161c33185b885530aa425a848a8553297c1788a648483297c0f786171b42296c6c68beb05420014643827907c6068c12082a909b6135c26f84130716340474682f114b231d417e87fb0d12216c4d587350fa22d7c52e8cd708ca300425d84d5145a02745cd8367070e29846ed80b3009a337c28281d10b2200f46f282bd081e246c5d942bd9c3206e2154c241096a122a120ca5f14ca0bc426f84f683df297c52d81ef14c61dec33d824109be0a245a4424193de06ea0f7ca6314b609042d1837314be07bc56f877b11ca162c25b838b0912127424a838109be0aa452d824114be28a43bd858b10ce218c15e868f03ea272c33342a98ac226f43e186f70d1e2a7c1de85330b8a12fc2f282bd0362187c4e486668533296429b82e5134e0a6411041ef94c6296c1b98a5f14ca0aa425b82410f9a28a43bd88e50b16058c0f784df02390aa616d84df070507be532877b0b160aa40f7865113810e660fd89c317610e563e4871a870f2fac13c85d7171a0dee60b8c1514a61874395437394ba216a120ca6314b60da4120828909be0db21b8c2d30f110db66208ada86c30f1c52c42418482297a1adca7b0b790cf652c82e5134e1ab2176c3a5131d090652d824113de06ea16dc689067a2b7c52e424194c2296c42d8a5d023a303c532411d8d1210fc4cf877b068204742e382ed1006090436882da86831a243bd8adb0d2a0b242e289130b821b244ca433d8ef60cf429a834086ab0c5c5cb4353862e1cea06aca61009603521a4c6e70c7619d43424341887e12fa15dc42f057502862ca80a0844f396c5308ddd062e379411343378ffe11a2198c4df0722121a15fc6930dad0a66400840081f703ec6648beb19be2b4c15f82a305310c8605d81a2863f1e64524411f8a5219a208cc119023e08a218ec3690ce2141a08cc11914f900a642e8028861b219456f42fb8f421e4c2bd403b934e19dc16b852900750bd61668514853b321c5f58a5918ea26ac14e42f18ff60cca14ecb8912de0a72177c68913960b5c44440ad8b861e7c397870280ef297425d8a63059a2a7404e84fb015a01dc33842e7898a12ec2bc42c194ba027450182c085c3174c5e142c3939e195c23541d3976e074a14ecbeb053a2e22160c6710d710a7645583cd0bba04fc2de42998b7a0f32105ce5b14ca39ac266820a85230d9c2ff428d88ce211a143c0f1128d09f62a38be48417082c5304279854212e213ac3ef131106d647a81b484e3280451384a084c329643c3807e84bf062c1324259918221fa02ec05d15a5095e6f281b994ca133472d8e6b037237c432682278e762e5c113424d9b422bfc30b8ab114ca133472d8e6b00e2049a102ce8d0ba907ce2c181750409049e5788d95024e36a405b893f0ea610d40f941bd910e37945358df913b6396c0de42458f3a1a6a119ca67142a228a113c0b714d6080e72d8a651cd61334101421394ca11042df409581720252106c4550f2d082e18b81d78e762e5c17d81d6841305c4132420582e20b9a0dcc1af1bf202dc0dc820483f303ec4bb81f8840b1d4c535895e837b397c0de4007800e1bba0f9c17914d607cc17342038392257a0f9c44502e106f672d8a65037a24bc2ea817105ce125c26681c883db368430b873483c707d434741d78ea629ac0cc8b2304ca3a142ea818a839328fc3aa41bd947e39d20dccdff1c2506be6fe873c83530f64391400b80161c8a0d1c3d90e41067e005872083333adc2f0418b9d6e13ba0bcceb90bc105d675c860882e33ae4277416f89ce299a0b4c8b30345057e2c98a5e82b718fc533415984b2299a0a5c39b044d05260a38278806700cc52f414182b2298a098c1d714bd042628f8a5e81cb16c453040db84ea298206cc67914cd00e621b803881af19dc0c540d58bb62982069c12f06d9033e4ff8348813704b41a040898426296a043c3c314c9020e2898a5c80d3083452f405d80a20f5a029c2c10179014617483c88027066453280050026299c0288053123215cc29e886f057a01743d187fb14b21a1c072405d800a004c53380530ae621bc48c853d0c8629840cc8a65080a017452c87fb12fa1a1c310806880bb078c028405380a6066453280cf00a6014402e801314ce001443283d116d606645328bbf1146131449280830b3e1d4415e8179087200145108a1511ea1e5455f82990efa1c3423385aa810700142cf8439130a28ec134859c80bb01440098a6700ba1d442e4405d80ba020c01a81990ff601440de8a650fa205bc21b877f0d122afa041c0510026299c04187510b91020e02882ef00ba06645328a610ff6298c1a58005080a1f440b786210fd901a65318a6106961fb4532405d80a2078c52c4051802600145338051123214f42b9886f14c6190c530834b0ff62e8c4be405180a6088c53180b9033229940aa806900ba02540af8c4d08be0edc02883ad0fa60fb412d81ed1809017604180690f1a215c02989cb00ba004c53380050ff61dec04386890fa227643b940878da622ca041c05302aa) (ReplayFast.packedGroup 6 0xe2c03e80a31739007e1118c6702d6011400f40a392862f8435d409b90b6297203ec91f063901ae52d8a290ef6162c47287cd02c601aa039c02114ca1f3452d8a0d00aa297c514877b0b1623940b181df04de2702035ca0d0d950186010805514ce219452d8a5f0ef62dac4ec867a80ab01a402a402194b6008452f868915b629242e2806b0042296c030800314be04745328a610d12298c56d85c70b8a047c1c68c5306d229241668b7d14ba1dec3a7807308fa11cc23c84db03b607643d48a47117a30f40278bdf0d9a040c07f811b03e224ec47f407394be296c0108a6713de06ea035ca5905ca09844d3880d0d7e2642030ca5f0d12296c3bd800300c201ac0ed81d9150e09b4361406b90b62972030ca5f0042296c53389ef037501265f589ab0ba20d6c63a402d98ea30045f58c87053a074c31540218042298c26f8c2d004f296c52f877b0cf500865318a5b14be01ac0308a650d120c7c52e802106f62962010ca6100c229941c4843714be01f4001868914920b34533831f14ba296c1c68c5306d21dec33d85c704da136426e806b13de10ac202802d0b1a1b5401087ad06be009a016ca6500922972013cc51028a045c6324021805a00840138073032101f652d8c2d15b501ae034805480c3296c52f82b507d601a452e405782f2175410440298cfe10fc53b400394b6297c014800314ce27bc0dd405595be2972020ca6714c228042c58a29114621944d989bd052e27644528822807f299c5308aaf0b16280447282d70ef61f84370886512460ea42b089bd097e00fc095880b102a2274263403f955e2fe43af402996fa01ac52f800314ce09cc52d813b01361054531836700fa0b5c52e80610052000c52f827314b601ac09d809b14ba299c20a8a6306ce299421b80a314ba298c1398a5b0006299c52f8adb005201ac09d809b183a0a3c1368367066e0b5c2e283a91796314c5328437139e01f41b586891292109c4df842d13321c2416687a102de016c5ac88510aa20154423805704d20c24020887305a200fc052406194c2197c16a89230af20b9c4ef8adb029a09b41668207140a016c03040a394ce0b5c56d85c507522f2c1368c53139e0dac34484250ff626fc4cc8709059a1e840b7805b16b221442a8884702d209a418484710145026e5338a25114629843f08a65086e273c16b838915b617141d481590ca6026c0788966827701ac52c800314ce1e8c52f406b8006297c1398a5b02760b840358b7d14b901ae5be84c3013a298c1b382d714ce01ac2618a6507122f5c23187a518a60b0416689be80d72984500858b18a62b6c13685c509821a0c52482cd140a081c02d806a829b29842c58a0115b629242e28683098101ae082814d00d602cc11442e399ae0a6466f8ad30a4a0e12021c03d1bca010a170c13b17d60a8403e827907c6068c64380290c2e36840018a5f04e6296c6c682e118ea26ac6808c5305fa300439a83870c4a2e6c57f8ab103ae32fc02e41d794ce2b6c2e282d705c600f45338adb04da299421b83891c32298c0218de51bba2a4c1b381d716150b8e53088651781075e16f82e2808736346d08aff1b2a00f40808a65099a299c0eb804306d61a243fd800913de1c244d98699137627dc22a846711de22fc26342e18006299c52f82d70cea0b821c2ccd70532337c6438cbf041504ee0018a5f14b60cfc533407d94b6297c00280290006299c34487fb139600244df870913de1b4c4dd89b3116621442fc402996fa297c1398a5b000600a45148a6306d22974533877b14ca012404e8adb18a6197c491826d0d0615e41738a4913be0b3410389350d722d92014c00314ce297c1398a5b14ba29841c28a6305121dec3448b0d0d6629243db82cd07d629941c48bd7071a0da44f7842b080a04ec010889700fa30f2010c02100510e160018a6714be296c19f437b94ce07f42e9804909da198219fca590cea1dec4f789bf05ca269c03f85d30d7e2da216cccd719be301c29282d884e7297c00184ff14cd04de264855a81f7335c5f58c7505d2332466f8a5d14b22b4c16280fb05fe04dc13942b594ce27fc4d9877115b50a665f582790531074e6008aa103a501765f5805c853332fc66441ff83fe08aa105cbeb08f61c1a02ec05d06f61c1a0ebce6b1cb6082c32681d6848329842ae833e826704cc09f8b3a8047296429b877b11ca28a4011829883ff162c1be839481432c5c05b80a083c72c5c29282b480bb1c1c221852518ea0172001ca6314b6000c1b08a6514b2104c52f82d703c6309c29b877b070a29b424e8a610b1623945fc8a8d0d1907be33e822112f61f9a001c1e314b6297c00181ef05ae1dec4ff82f101aa18f41ce41ef94ca12d4090855f04822a8a001c00303c6296c52f81ef09fe29941c581ff184e0e8c25b856b01d10e8e5be8a5c873b309c536820198da21320ffc9ef0375000e52f8a5b0ef6078c25a8121184e2a8c24e800314be13fc0f1400394ca10dc5368a610b1623940258a93137a1d640ff83bf00060eb41b38200824327bc0dd40e98ff61dec53080e90b16239442a815d02410dde1bb87fb0a9225cc3ed8644870329742cd87490dc503a653088e501d10aa6427839f0ad22c1206aca610b1603520f1c1e314c50906530849d03bd078e52f81ef14b6090415484df0ff60b5c17889cb1206)))) (q (q (ReplayFast.packedGroup 6 0x2dc1018a6b06aa379c2ca86b9079d009e52f80370d120b5c4e5804909e2299401385c5011501de0158a5f003e03a452d404194b6297c533806b14b6299c0518a5900ee37746c68a5b14be00ac0208b7d138e11b4532838917ae04a404d8c8702a22fac13c8275059e30042e8829905b210c4282801f006e340417181d6808734041718042814727bc06b409b94b6297c533802b16fa335c4e38c01003e386423686171b4236345f582a1038207e41f1846503460b3c39a8505013627bc06b409b98ea0bfc02886fb19be34042c8804280ef297c53387fb0056296c3bd88e50b1628a44328a0109f22f041e889d902c20c140ff404989be298a01bc06914b900ae52f8a5b0056012400180370146296c015836114ca296403b84810826264c531407794c600dc52d8a5f0056296433a800301460d9c3bd85030fe21a72024c02314c100de52d8a5f0056299c19f402b97d60a8452d8a5f000a09e41f181a3003e185c6d080031b1a00dc01581e507a60b3c2188aff156201240538a6314b6297c015803701922984058800314b6007c52f8005006e00ac024805d1b1a36845f582a104f20f4c57f877b0692004430b83e303460794167843115622adc09c8135013625c43f88511183a1a241d086c507fa01dc62a40a794c6299415180a7046e1dec33d8c5304da1a246098acc814f29846ed80a703be013424e83311d1a38645be838318360352064ca0d03bd02c626f811c814b241c1cd8c550d55026e48a8ab71cd6146472c8e1906ce30e45d38127014a3a3202ec63d05ae1dec4ff806100d6070c63680c51529012652e8b7c8057298c04d803714b6297c07c802b14b603c45308a5f141a02c2015ce5b14ca007c30b8da117d60a8452d8a5f000a09e41f181a31b1a000c01b80cd1a020bf439a8cbf081607dc57f8ab11be203c46ed804d035e29844728cc9156e032404d89cf190e00ac52d8a610b1623940018037156e297c3bd87f10662127437b868f174e0d9c5f98c4108dd00ae74687fb0056386460080b7171e0124187805d033600f40de40f989be0e0a078ca5b14be0334064809b01e2000c01b80cd013625c43f8897109be307401340f194ca264c1c140cd94ba216a064c0370136297c52d80670ef619ea04dca630006296c00f8a5f006e026c0538ddb14c22fac150800504f20f8c0d186171b4236346808cbf05fa102c39a81f70a0a013406484df023a104c74680111c320352064c09b003e185c6d08beb0542296c52f800504f20f8c0d18d8d000600dc0648d0105fa1cd465f840b03ee33240538a6111ca321c0668003006e03240ec84b50fe22a741318b9c819b3a343fd868913962c345898e1918022f8402480b10199035601e8256819b017412640b194c2162c3bd86f711ca0cec0d580b08193297442d40b184ee2982053ca6111ca11dc24180d5009629943ac8a93078210dc090409b806e12d45f582a114b6297c002827907c6068c6438df1003e185c6d08d8d062e026c0518d01197e0bf42058cc90e6a07dc57f8ab10e72029c5be8adb18a6335c2e28c0119be298c70c8ba712ae136c26b84df03a23a3417784130416396c0108d95007a02dc2ca84350536080a053ca630136258c53280370006028c52f84b514b62a745d38263023a02960ec87f106e20d62051cb7d14b9026e04d8a5b14be000c01b848114c601ac3f88c1d0ef619ea04dc06914b901f631787ac80c30804532403794ce297c52d82d70ef6298c01b867b18a609b42e283a906ce10540308a5b14be299c3bd867b14c601ac5e5803718a610541b3826d15ba1c2c18882d305a201f421b8389079608a41f382cd0d12292203eca5f14ce13fc532406194c201840a6857905ce056c16689df020a0f9c6228229093e24d2015ca5f0b8600aa030ca5f05ae296c52e8799029900ae00f89cf14b6297c3bd845d0e820aa4253802b0fba183c47d87e4806f296c52f8a6700d6298c16b877b00c219ec629826d06ce00dc0a682cd0f32297404e805b13f20904532838900f901863fd806080fb2974261841f014e3114064406b93de06ea01bca5b14be298c62983670ef619ec13684dd09b20d7c5e5806b09862e9c18982d305a201f421b83890796118c56681cf006e087c07c407d94be299c27f8a6480d701a452e406194b6297c5338a6300c201ec27f8a6507120d9c034807d04da170c04e84c3137e0b34156805b020a02cc622842100d501f652d8a5f0ef619ea035c0a7045101860348a5c80ab09245e640478ff6011a022c54d0c8900b64e587fb06ee06d2010cc01053a321c63a8a5917d600b41c781e2803f007c0108a5b0046297a00fc061000601146808d8d17d60a8403e8cbf06420bf40ec81db08f211cc23e848100aa008452d8a5f14521dec2c588e514c601ac26d84d709be22f45328e8d0d122df45448c530e9e1a5466b85c51c320b341cc8369148e0c5404d88bd0162007c0bf409b990e09e413a8b9b0862026c1b48a65117a247c00e834305be30f41148aa7087a18d408d89e48137376c282804f128608ec124811902c62e7c01680111b2a19cc58c8256809f0da40ec81db0f5230f4027810301fe03340f888ff07ea046c1d6407d96fa2972039ca5b0b1623943bd85e7072e2f840ef813305b5011603080030136076c02a8a6303b222f4039802114b6) (q (ReplayFast.packedGroup 6 0x102013ca6514b60e2c11c8043007a171c1368315055e009c01f8ba0804f298452d858b14b21e040e3836514c2296c2c58a590cea1e0435b8027134a26742f78694808729842c58a590cea1e04001886516fe27bc50084a104da1c245108a15055e26f412c802680831f1c296403b94c6293c5c8402f94c600bc52d800304fe00de1b4836c805f298c0178a5d000609fc1b480370076299452d803d0b8e09b418a82af013a2404530858b0ef6007c00182390716137c26b84db096e1fec108882115f61b0424e8365080e057c166804e807f0e2c25b8b01009d00f656d8a5a8043335c66f802114b900ee5308a5b0ef6162c3b78adb04de12fa01bc689015900be00f8a61000611d4432847f0d1200bc5318a6113fa1a24432800304fe0da452d858b15b60c542f9871d0f8e2eca017ca6514b62a4c220877b14020f04359895314c609fc1b482ae805b031c206401f94b6007c0168a6714c221944f78b6a805b298c53389ef005a297c3fd87d0805b000c00f8a5f005a299c3bd86890e9e106452486c313de17142e389b313f627dc06781450f261e84344802f13961fec23389bb116629cc36388ef16062242017c369028100b6533801f005a298443289ef16d500b60018a5f0ef61a24359802b8522298a013ca610b160a94298837e804303ec221820a801329643c380088033008400c401f94c6296c52f801f00d2297453389c7013a0d9c3bd868909862b6c524826d059a1ae44fc80b3188a08a424f893480471ba437684fc803f296c5308a670006297c5bf826d14c631843ff828300f50026340852a8007297c013800914b6000c53184df070500260018a5f004600ac52d877b14ce0b5c03e867b093217141294003803e297c0138a630006340401182a314b61dec30b8da11b1a2fac15080090902137c65f8e8d06421fec17e8e190e6a104c6298b7d016208443448c750022300466b899b13461a541748d95007a1e841e98da915fe126c558822703be06e45038de7005e03b2014c8f30489002600f802b14be008c52d82d714ce1fec1b589ef0d12002401f89b30e1226ec3ed89f70bf2119c47784c6804f296c52f8029070600a401b80270046296c52f802d073600ec0318a6117c2077a01dca650c7a25ac052402d80ce1dec33d4029803e185c6d08003006e009c6808d8d17d60a8465f832105fa1cd4011802b14b6297c3bd8e6b008200b47468689139600ec70c8b1318ea01c417484b300c600a2016c0270736000c52d8a5f006e008c0208ab714c600b428c8a6103be12741d5402d8ef629944cf8c5518da00b43dd404185ae298c02e806b14ca031401fc77b0cf6171432240298006296c00f8a5f0056386474686171b4234046c68beb054232fc19082fd0e6a008c15183d315fe2ac45328e59057a12cc48a8ddd009a0d4c05b875300ae3a145918a6b06aa379401e8011183618c4014402d8ade171c1914027804600ac52d8a5f14ce009c16b807d093215ca013ca6714b6297c0358a670046297c52d804114b600ac53380271bba21944f78b6a804f296c011801f0056299c09c846d005a2df4600803f14b600ac52f846d14ce008c0468027086e0e2411b803702aa114c04d8a53176e08a457089ef08e20302020ca611402077a01fc01f0c2e36846c6802305462fac1508cd7035209e46438275059e1cd42828a5f14b6023414c8cdf180e00ac70c8043006d00ee29b89a70291009e0118a5f14b60b5c533877b14ca18f44ff8060804700ac52f801f14b6008c013803f14c603e40138a610056297c00f80411c32008c3f089cf0ff60c3c5f38e8d1bb6185c6d08003006e296c01f8d011b1a2fac1508cbf06420bf439a8505017612cc72d8a650c9a0a7c60082d707160b6c09f804906e616f4320812d19ae1bfc01d8b9b18ea004402683cd007a1cec050404983f60ca425f83048083000c52d801f14be00ac0118027007e00dc2598a6514c2298c3f881d906ce2e746208072804f008c52f8a5b07060104013804114b6297c3bd802300ce19ea020c04114be008c53387a314b10106011802b14be296c16b813714ca10dc1c48a6514ce28944e789190d121b541bc8653050d008e01b8a5f14b6000c53187fb00822adc4e580230082000c52f8689136e300452d801f005638644e58b130c2e36846808d8d17d60a8465f832105fa1cd405d805f14c2376c25980770a0a29940248e8d011611cc5be84130072150c63a801102520ba402882ff1b2a00f420582d90576095a045c0491d1a296c02f804100ee00ac259801f0006386430b8da11a0236345f582a1197e0c8417e8735082601c2011ca5906c2008c19f89a70946299428c8a6080e30a8463a801105d20f4c03840498056296c02f84b314ca000c01b804114c2297c0ec8a630fe2012432d8b9d04da01ca02fc0370082000c52f8689136e300452d801f005638644e58b130c2e36846808d8d17d60a8465f832105fa1cd405d8a630ef6017c4e586890ff6298c3bd847709020dac004806b13de052c3598709137619940558585096208bc2fc81bf14e5017e0138e8d00be297c34480370ff6298c52d877b01620bbc0c0899f18aa17142be88b901b9017e5328e5b003a12545be84130e9e1a5401c8cd718ea0044166855505d2365401e805f1992102c1e682ff05b22bfc558810106a6) (ReplayFast.packedGroup 6 0x16a2060c4ff14bd01862a789cb00a20e7c03040b18186297c041826d096e02c427f8a648107309c0618a63018201e652f82cd0f321e7c05c87b506ce027403c8083107d03260098a5a818f042c07e84a480b70b343cf805a8177083453340538176014c46a86f880a702ec02940ad8cea08ac4998547015a0aaa061c00314b5004e00980028183138c52f40bb919e234437a40b594be1a2452f87991491018636c815712da017e42387850db100560018a5a8027004c52f400994b6000e02f8a61002a0024136805d0006298c141865a80bf0024001805d14c60a0c1368c608013297c3bd805f0012001415f86c280bf02d453080c114ba01843bd858b00ba02ec02f80c7027e030c1c88a6309be000c1418be1058e2cc41a740c794c2030c52e80c7000a01741c88a5d14c6137c16d40c780ba0e4453184df17c2077a02fc05f0009030e00284b314c903063bd868907f902ee4c586c2816b0174554800280c3018405a403f964600fa05ac0050012000c05a8009000a190c53340b594c2114452f877b057e1aca058c39114c6137c0d68884814f296401a81d5032900b622582b911fe14240f4845b02260444532891d12622cfc01640418636314c600402394b2069c26788d5004500fe01f88fd0082029a056c9d310bd02ae52f87d1124a2752054c1e1172e02dc5358753164600ec01e80a782e20992052c50d14c1025e29a81a480f301e404b80d081470d7452e40a1846e07140f38551013e156204dc95b045501164e580450389023e4e582b70562217c5c5408b87f21122043ca610b12231c2cb407f8aa2153c466407d87160dbc29f8571075a055c031402b975600aa01bca650716150c2a982490925009e7358df11b1a066c4ed8319004e0cac3b085950a3a28dc303808f01ed00ae0158b8506aa00da03dc10f021a314203bca5d0e56063c37c407383962a12036c39f0b7220e42a385e280ab1b0402a89bc80c7083c17a89e2802b299c002800912321b82002c00514b2296c52f806314ce1e1c00489190cf6171c00a806d14c100160028a6100da296a00cccbf19ae21646d08a5b058a245c00c406d80ba000c52f877b14c619ec141826d18c1006630b8b84800b296c00c800514bd006652d806314ce28042c5805d000610ec00489cf14be314c5318bc90ef61054141836710d621a433d831516ea1f94164826d11ce0d1c52e8a49124613243298c6b059a006418380b30d720414193806d0b4a08a4124830a80e30fbc0cf406b80860fba031ca5b00c3298c001805d09be17c456d405d80ba296a00cc15d00321b7a02fc0090fc2059a02eca5f0ff600244e2898d1496246c25f8ada806f02dc535803680af0be431640379646072401b40538df2236437a4037806e00f412f405193962b02024c6b5170a01441aa804880570c5c01540419d020102028c31703c1013e65f840a809302dc5358b23039200fc01e820880870c6c0be857680833a1c2c1403f9d0a05d201ece85040900ee7468178806f3a340cc402f956206ba015c48f0e7500861c18a5e803f01ac52f4009803e00240018aa9005600bc01080090006243c56a87ff0fa2297a015ca6500d229740178009003e000c53681d903b600aa017c01f0042002452d8c270006298c1a3836714be2b6c03d87ff062900ae531828115a90086531802114ba00bc004801f0056000a010ca5b005e0082015c60b00560a140b680c305d900be531801f0012216c52e8003068e00bc00f84df000600241a389cb14b6297c3448b250ffe2acc56d402f94ca303c544816d1565009e7358e611cde3a1c3b481f28043000c52f8799049e23aa004c85b001100660b28b628013297c52d8beb0012001413c8c8704ea05443448a5d003e376c5308cbf1992009c56f8da1006e26dc0fb84811a02300418181ed0042298c70c850509be3a340178413003100de531801f004e298426f802f14ca0e2c70c80091bb6297400f802715be2fac0028279054234040ce8c8703da141426f8cbf0d122d7c6648c0100423a3425b8a9d1b42298401b877b003e000c14a8475137e051404383d5140900de2098018805f162c3bd826f0666201432340278006093c56d400994b629842c5877b00121dbc13784bf0cf5002600f800914ba00bc0ec800314c2298c2c5877b006e19fc01d84df0d861a5423981fd0b8a1b4c01383e109ca01fc19e88e5173e0b940f787c303ea05ea01dc01f14ba00bc0ec800300762992013ca65071629741118155096e2bbc220823d004e0ee441b83c114620eb40c18189036d00de00f8a650012061c52e802f03b2000c531845714b100be3fb800994b60024001824f15b5002601e8ddb00122fac13c82a1003e29845318d01033a321c0f685050d12296c5af8c0109be3a3470c8da1000600bc532838b088200fc5308a6309be162c23a886515b627bc4df807b1526171c2e28a19100a0f0432282490eb223a401b8a010d7900fe65f8cc90042104c00c403d803e298c26f841314b100de1be85ef11362284367401997d609e464382751736376c0298cd714ba29840dc8cbf003100be344876f0e3a2eca013c0a914c90026531800914b6000c13f8036801300bc52c867506d2000c13f801f14ba12dc26d84d70952009c00f84df005e29643c08a6113422a0405a837d14b6162c004834110c6))) (q (ReplayFast.packedGroup 6 0x12d4064849d00bd009e73584b501e219b448b8b850d1237e405089db012e0c645328e5b0eae133401f401b808212d40088a5f000201040288a5d00261e645318003017213ec3ff836714c2239400d89cf0596195c34186db004e004c52e865714be1e6453081850146065c04285b50fba0e9c0694027804e04d40a3881f09d607743788a1b145e027c38283010efa09a414640278026273c52f800100a229743cc86570db60b2c55c82c30006298c05c84fb0ffe0d9c5b98a6111ca0e7c0368215108e26a437e8269150a0c9403a883e80370044000800300822dcc0288a5d0026297c3cc8a63017213ec3ff836714c223943da839b01f6127400d8a5f00261e644e586890389006e4e58689012e1084216804700361b7436c8a650126055c30a83ed03aa0eba00dc00106020c1c1348b57014a026a008c0010082014452e8a5f0f322984008881f098a0e6c61081de80230004001804116e6014453180b909f61ffc1b38a6111ca01142a8854f0a8e083c60080110036127407d401b8082014452e8657096a017a008ce190002376c6f886171b4234046c68a5d0cb2004c6438cd500160bf439a878300d60c6c30c8b9b009a221c535833914be2984735839b096a03c46108cbf0036004463a891702622e146fc89db06321d5c0138b1717121cac3bd8124804f012c013404594be1a24022405f8002000c020854f14c602e427d805114c223941b38551041e004c2a38a5f14ba1e643ff80030d12106c21682ab00be297c52e87990b121d2427a884b013e073403f405f873e08ac27087c915c61dfc526405194c6000c05c84fb0fe203f2022ca5f14ba004c3cc87ff000229843f4839b096a30844e5841b084210b436e86d900be055c1cf85b3046a162442581d512790106001800114c2003435380c3018a30dc5d18a6306ce2a6c19a833700b2000c1a88a9b06ce297c3f280011396033c213841b000a02d452e84c30c1a2e9c0598269003a150c128830a803b02cc04e800315360d9c52f807f108e0e7c11a822900b62922002c0131396297c3f28237003a2b0402284c3013a0b344f680048057297c00989cb0d1201445a581c4803b297405a400d800229845b581008003000407780028003297c4e587fb0d12003452f868900022922006c4251805000600180010172298a000c02b14be1e643cf8a5d0f420b34344801d1396033c53280390aaa1c243fd8001001a000a000c001132200c44cd8a63159a1a9c11988a30176119c47788bf098d00ae00e8a5f0006298c01589cb0d122c4c178841114ca26a424a854316fa29740208a5f0d122d7a020c0b900f62924166804101721ae2020cbdf012227e2015ca6309be03bc001401d803a000c53180b9001900762818a58801f298c26f8412801b2fa453140078002104c52c400194c6297c178800114ba216a000c0f314c229941c58001092a017462d896903b203a2000c00f000e03cc53280f514c2297c52d801307161a2470c8c8709b6125401e8e5b1a0201741a58ddd1b421fec30b821108261f444d1899b18ea0a4c0208c0106362f143bd885b0042003466b819d08ca39ac3d4867b00221cd45cd801d099a1c245248001047e32fc25f85df15e21e840a9843d036200ac0f586ef0d1e2e1c5c48219042e2c5a020c0130d121e7c2e485cb14d206cc11083bb01a9003e52f82d6800f001c0798a6514c20e2c24a800d90b603a452e400780ba02fc007822d001a03cc53280f514c2297c52d838b0d12386426d8495007a396c680834b1bba32fc0818413002201043bd885b15b629240c9840b14ba17142ef82cd17361fec4b4811f04aa3684735861704222bc426689a9005601ec48b8d8d048e0a1407282f305d617642f5821301c210f407181450196073c0038a7081eb29840a7805c81e7296c00f40b3813a0d9c059407f80fe0012063c0f501e6031a088c8e50495014634480508063238c018401f803e299a020c0130081028646980a0809309ac002402b8056012c024406780ce0052055c0ab14cd0116009804514cd01ee03d801480ab158c02a410b8ab20012040c26d010104064f78a66807b086c004403b8ea600ec01e810104c9040e65f8a5b0026321c15941018316012c0b8403f809600fa054c04b015100ee025803a81ff0c3453340fd80961bca07dc04b06b1036602580d881f3130453340f780960e4a078c04b09ed03b60258c0e81d3012c61440e7882a299a06fc28b14cd03765578a66815f012c05740d78f46299a06ac04b09a903460258b2c819f13fc53340cd8ea2299a03ac04b00e90326025848c818b21ac53340c390d2299a060c92314cd02c64938a668107299c435842280f312d462788828097012c493892514b60b22025c04b0376297a016ca65096e096c1fb802c80cf043408782428097012c52e80b48097298c0258009184e0a24415404b94c6012c52d8c27018601e43b58a588097039c53180c90186297c041826d0cb6052c61383670f6a0d4404e8225068a019c03c84b707361a240258603018e0304532808b13962cfc5b683f3082e09740ab837516961b62025ca630192030c52d8a5f010609b432d87f1051e309c1b383370162298447280590f6a2804025807913961a2427f841b085a169c3b5869514ca2f8c3c780c5065e087413d80df0462063402281450342) (q (ReplayFast.packedGroup 6 0x2972001c00314b5002e00280fe80132dac002ca63003e00244a2801f000a2b7c5f740059a023634010801d14be0034002800b190e005c00c807105fa299463a829307c6013c5cd8431000e193400780131bb60e2c7358e1914b632fc018801b0022008400e8a5f001a002c53289cb001e00f41c58689003e002425b826706c602bc26d8039002a00d404a805b16862e2c0ea81570ae20fa415c82a7024601ba00dca5d19aa2fc43cc80290cb204c4339801b00ae2c5c5c48aa10e56014c03b83ad104a162446f88b700a9005600e8a5f001a0084532801f148e12dc00589cb001e00f41c58689002e08a41d680150d1623fa00ac02d0029004605c8008800b297c00e89a70009003e0108a65001229640118a5d001e0042011ca590042299400e8a5f003e001c1b18a5b0112003c3bc810901b2020424e8046804300741788a5e803f000452d401d89be002452d89410001006663a829314b2321c43e831b0b31004e00e8a5b0026272c52f800d0d122c4c000801700120d2c20982f1000a296453289a9092a0e34628885b14ba03b400c84b7012a07640478540803b137c0048a5b1282000200cc1d903b6296c45e8000802f296c00c82f114ca005c02e8001001a298c3448363003a024c08680b9020e01744e582b900f900763448b0c8033006452e80b4803300643fd80ab016206ea00cc01906ce298a00cc00d0986017452d80010ff6099c34489cb1806298c05c820f00c60ae442f4011815e000452d400d94b60082005c01314b5001634484108003002c0088aed00022984006802714ba0004530800b001a297c00c80e714c60d9c01180110e16000c05c8345174613745d6808301ba273c0128a650712007c2618b8f018e1fec215841901ae001452c801d0a86050c03980ea804f2eb452f808301ba004c013827114cd0036006800b0022107c3fd89cb004a29941c48023003e00045308003018603145d18a6315360cb400280b514ba130c306808b04d20072013c0c1010900960678a5e804700045308bad1146229c06d88bf11761a9c62f8bc0803f1a2452f40198016004452f8177019e297c0058011000229840bb80130f3e1dac001801f0d060b74096801914ca0e242658bad0ff610ac20f8b4314d201e403080a702ae08d430a401f80022984005801114be05dc26587c1019a172200cc01314be132c16a865e80231fec52f80130d12272c4c8899b082631d4149866705e2396c5328a590002298401880111bb6340430b8c8700063684080802110b62d7c5318e191cd6297466b819d04ea300405c84cd096e1cd45cd8bc5197e21641628af1017a007c0008ddb1a02004c6438a610022216c13a8b9b082631d452f868916be30045e28a5919ae0bc4532802114c6272c333810114ba32fc42c82c5017a368430b8293033a1cd400180b91cd63864472858b00721fec60189910c9a006c00c8d8d141e2084459855106ce009c28480370926019a00fcdf1153a0d9c0178269016e0c3c01d8b2314d6221c0cd890d05f6043c01540118026321c0218c010065002e00884b50022297c34489cb0002298458980c9093a002c0ef401b94ca396c26680a88017298c00187b5069a000453088e500161fec00f89031396297c00d850f004e204c108401f8022298c3fd89cb0002298452f8003017223941b3801f074e12d4064849d004a0b343cc879f004629745328a2d00921f344b24025804a297c3bd402594be1a2434a402394c6000c05c84fb06ce297c16687990f3e297404e84bb01a207640ed8629060200945d7401f94be002c3fd87d08023007c005c00114c2297c0058a590022008c06180c5007e18cc3af403f80060004530801114c62e8c54d8367066e0d5c0058a59186e2eb452f87790cea02341ee87f5113d008e0008a610b16002c52c8011007e00045308a5f01be2eb402080230c660b5c07c4023937a297c52c87790cea023453083dd0e4e008c46f81a080830004530800b14b2297c001812d025e298c05c8045059a1e643cf8a5d06ce027408281150081011652f800b14b21de420e404194be12fc088403f94be1e843b540118006002c52c8a5f011a000453088e516e6014452e80fb093a011a005c0030082298c05c800114c2297c00988e509f62dcc3ff800b1c0a381c46e805114ba1e64008819b142e0e7c2a388ad007e273c32b82cb0dca211c13e8ab90d061f745428085027a2b1a01fc00300822dcc53180b909f61ffc0058e050002298470388dd00220e7c472819b115a285c46b864d00a2297c52e879906ce12d401f84b5073638140018a630f6a0d441b38a5f0026026417b8173107e02b41f28075089e0194542403f860209a441d401180820004530805114be29743cc881f073616d40ef400b8016000c0208a63017213ec14787ff00b2000453088e5073603ec07b849d0021009e45a88b1098d006e00080870a362f6c458850e8023297c32580011396240c28788b711620e043eb400b800601045b98d8d14c602e427d828f00b20d9c3da8e190002376c6808a5f0c2e004c6438da11be2014452e8cd50cb21e6400582fd0e6a1e0c008801b0a9e2bac600831b00d618645cd804d110e29ac19c8027000601040288a5d0036153c2a88a5f0f32298c1b380b909f6195c213803f046e207c27584c5013e042a01fc0410036) (ReplayFast.packedGroup 1 0x296c0008a5b0006003400580048007000c53180b914c222a4003400580120014080400d80d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a000000480002000000000000080008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a000000480002000000000000080008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a000000480002000000000000080008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 103, 157, 175, 178, 205, 207, 218, 235, 250] 0x40008000400a000000480002000000000000080008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

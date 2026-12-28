import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19631461883) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce33c638c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4e01c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de3ac678cb)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1a432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1ca324628c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214426849) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ea3946a8c5)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6589b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x10616d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239471865)) (.fork (leaf 0x10e18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1131c5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1171a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1de3ac738e3)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c634c61883) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d83b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462855)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459833) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x11218f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae33c63847) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa334648c5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1141dd)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0xee19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce324638c3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161ef)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045f8b9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722dc4b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x18624c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c631461883) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10e1f5)) (.fork (leaf 0x16e2d459893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x10d18f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae31c61847) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5702e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca35462845) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba36c6a8d3)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1101e9)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1ca334628c3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021e434859) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1340e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c436851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de39c678c7)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c159) (leaf 0x1be35c4f897)) (.fork (leaf 0x19e324638c3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1121ef)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde19c17827)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1b434865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2dc59837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x19a324628c3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ba354668c5)) (.fork (leaf 0x10d1c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 34 1 0 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6704e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c69853)) (.fork (leaf 0x1da1b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x10e1c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d1a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d875) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10c153) (leaf 0x14227c1081f)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac728e3)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 33 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3ac668cb)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1b1) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce35c648c7) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61b43584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b837) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1a631461883) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce35c638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109151) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1b235c6a8d3)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1942a845)) (.fork (leaf 0x1aa334628c3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc5589b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c175) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x72064)) (.fork (leaf 0x1722dc54839) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39471865)) (.fork (leaf 0x10f18d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x102159) (leaf 0x1ea3545a895)) (.fork (leaf 0x1151c5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101ef)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc738e3)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca19431825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b875) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11518f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x38c398670c818e30843046) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 99 [100, 97, 103, 115, 67, 35] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x85)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca334648c5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ae33c648c7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f879) (leaf 0x105e04406))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2e45b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c631c61883) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10f1f5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce35c678c7) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x5a034)) (.fork (leaf 0x1722dc5a899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d45683d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be36c6b8d3)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10b139) (leaf 0x1111e9)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca354628c3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1dd)) (.fork (leaf 0x1021e434839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1341680d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b448831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ae324638c3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x118a2f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce31c53867)) (.fork (leaf 0x10f195) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1a432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x110197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e2dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1aa324628c3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x10615f) (leaf 0x1da394668c5)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1a433847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1822e45b899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b454831) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1111a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x87)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b452825) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xba1540e815)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101b1) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ae33c638c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x18e31461883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c3b28b40871b266c4ce827c830715a40f88183046d0e2e596880514d221521c4c53f0a210e1e4ae896516810e162a18ae716510e064878380870725244a18b408703244c140437f85aa09ea1bdcb290a7e02340fd43798a7e150438e4377820e042413f437395822aac28c4371811a2b6c594436f90b62cb21b6c5290de10dae5958b2106ca0ef413d829306010d9659083bd010203421b1cb21077a0214068436186d20d9c13d435f9662222c174435d867a0d0c13f434f9f7a3f32171c2e31c210d361718e0e86970b8c706434985c6382a1a3c2e31c1103c60788d24867703c4691433781e23482196c0f11a3d0cae0788d1c857b0af468b4327857a3452191c2bd1a250c8615e8d10863f0af468742c1858233e218dc2c119ed0c661608cf4862f0b046794315858233c2189c2dd19350c4616e8c98861f0b7464b430d85ba3252185c2c318f10b261648c6885fb0b2463342cb8596316a16fc2cb18b10afe62582df057e30f217dc2df18710be658f87ca85ef2c7c33542f5963617d2179cb1f0b850bc658f85be85df2c6c2d6412d963204b2176c94b16610bae59888a305d3258c49a42e78c7218ec5a042e5850a17bc44c85ea85c738140008e0685c306e459242d994d22c940298b2c858f020403d42c5933e268413e42c199da0a1c67742bd9a1634340a4c14916490aee67d8b7119f90ae66938d29056f05f459240f19a320a4468d40e181c23312005c00b19aa331415b800b05b60b7466a80f11916326c656800b19ae32d465f42b7993e2dac65040f1998a32045b18c8280170b8407882dd193a0b6c64782d918fe0b2463782bb05720af416082c5056e002c7e58fc917fd002e0058c0c856f0adc60d42c5858a3092160c2c118650af615e8c4285730ae462942bb858e3182078c2dd05b60b0c16482cb196232cc64f8ca11936322c6468c8118f631a462d80f1057e0aec61d8c3d186e30ac0a78c2881e3312c0788c4485c332d466142df85be309c1418c2885bf0aec61542dd99220a2464942db85860b6463e42c385b60b7416182bf057631346278c47187630f461b8c2b029a30a216ec2cb18b90b6e1648c6a85b30b6416582c718bd0b661648c6c859731540018c568593318c1428c64858f0ae41618c5085730af415c8c40857b0b0415e8c3085830b141608c22858b0b141638fc91f8e2ff2163c00b18150b1615b8c1885870ae415f8c3e85730af415c8c2e857b0b0415e8c2085830b041618fc71f8a2fea161c00b18110b0615b8c16857f0ae415d8c2c85730af415c8c1e857b0af415f8fc51f862fe215fc00b180d0af615b8c1485770ae460e82bb057a3f047df8bf4857b002c60142bb856e304215cc2b905763f0c7e08bf68577002c60242b998260ade58e8c0e80172c64600400980122eb400542b580122eac00542b380122ea400542a580122e9c00542a380122e7c005400780122e340054005800a2d440034291800a2d3c0034289800a2d340034003800a2d2c003400180022d24001428780022d1c001428580022d14001428380022d0c0014281963e2c6c59e427f963a2c6459d427d96362c7c59c427b96322c7459b427780162c3c0044275960a002a134caff0015096e57a800a84ab2bbc005425395da002a127caeb00150936542800a843729fc005421994fa002a108ca7b001508264bd800a840b1f9400341fd8fc6001a0fcc7e1000d07de3ef800683eb1f7400341e38fb6001a0f0c7d9000d07363eb800683931f5400341b78fa6001a0dac787000506c63c18002835b1dfc00141a98ef6002a0d3c7790015067e3428006833b1a0c003419b8d02001a0ccc67f000d065e33c8006832b19dc00341938cea001a0c8c6450005063e3218002831b185c003418b8c2a001a0c4c613000d061e2f38002830b178c00141818bbe000a0b9c5dd000d05c62eb800682bf174c003415d8ba2001a0adc5cf000d05662e6800682af167c00141558b3a000a0a9c59b000505462cc8002829f165c001414d8b2a000a0a5c0070b2600120a2c0070b1e001209ac0070b1a0012099c0070b160012097c0070b120012095c0030b0e0002094c0030b0a000208fc0030b06000208ec0030b02000208dc0030afe0002088c0030afa0002080c557001103d62a9800881db152c00440e989ae0022071c3d90011037e165800481b70b2400240c9858e0012062c2c50009030e15f800481770af400240ab85760012054c2b90009029e1448000814b0a1c00040a3850a0002050c2830001027e1408000813b09fc000409b82ba001204cc15b0009025e0ac8004812b055c002409382a60012048c151000901e60a7800480ef0534002407582960012039c11f000101c6055800480df02a4002406d814a0012034c0a30009019e050800480cb027c0024063813a0012030c09b0009017e04c800480bb01dc000405b80ea000202cc0730001015e0388000809301bc000404580da0002021c069000901060338004807b0194002403580c20012017c05f000900ae02d800480530164002402780ae0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x34b20dcc30d0372136417e82df05f6141a2d6c661164d16ae01f8b208b533bc477785a91dde0efc77845a985da2cba1e5c3cb12e62cb22d3c0010ff61f043c5407b850a02bc046807a88570a1c215428b80020a541f3828a82430a1c0ba8143024100260048b0a8b4b2b5c56d8add07822ca2172c6270d9a0b922d0cb31126e2ee449f423984722df411e451b964e1be45d986f68a2b2cd428d8b890a2902b614480ac8a33146459a45118a222cd22cfc51b1669167638f8b288b371c6c59445998dea2c9a2cbc6f3164d165637c8b268b271c7459445918e322ca2003c0070ef90e561ca8b2e8b1f00043c542b385662bda2c6c0050fcd15ce42a8b2c856b0ad42b940d581aa2c822c5c2890c3516264708b2e85ef052417b458780020a2a2c2c85f1659160e42e8b2c8b032164596457f927e2cc22bec937166115ee49c8b308af30a1c090439387262cba1cbc397165d0e761ce8b2e87c30a8c1f0439b87362cba2bbc2910d0d15d6142807a819f033c59040d981b22c82068c0d11641034e0698b2081af035c590430186022caa2b8c283005906fe0df8b2485ff0bfc59544dd927a2cc2166c00505990a9615284dc837706ec59241ab83562c8a0d2c1a5164501ae001806a83430684591456f850e19220ffc1ff165108061008b2884f3001c13c420384062ca22b6c93516610cc61988b2c86130c245954307860e2caa181c303165515ae34e8b228acf1a9459145638d3e2c8a2b0c2b516050ce619c8b2c865f0cbc596455d953a2cd22adca97166915663788b268aaf2a7c59a455595362cd2289ca99166911762898b3488af0a142f54319801215e2187c45708ba2cfa01fc03f16550b2e18c82cb19c6336c66c810f16410b2e1878b21196a32e41658c9f016a32822a9cec908963b2a0d1c1a31645141e2838c4889c313847c8455189c23e3a187c30f199d136626c8c74837306e4642454f94c628d22a6ce79068a39ea2a5cdaf0e5636c22a2cb270e4a195c37c45439d9224547654541800a09fa29ccdeb04d637a2297cdbd1b7e36bc6d88da31716366a296c71716510c161828b2a8a532c840688b65019d149e0a384468a432cac1848b550609147e594820303f6111c031847e8a2f291425a41c183822c92286c911121a2d02285c88f11260e261c48b348a1317cc19acb2101b22d5406a43118986059c246430b8d161a4413e42dd95f216c216dc1f303e209ea161c3a9122a2cba160c33516590af6349869504f90aee14185a081e32c9c37c8bbf0de9038659486670e4a1c6a06ec899112a09f2060cb3112722f9449a400b8576142407882bd0592342416083110616002c16182db05ba33a466c8ceb193e32d406e8c9f19b231c40608b2081bb31e464680e1193e336406e8c8081c3326c6448c99195e32fc0708cd086170c2c6548cb519790c4665a8311197e334c0058cea8a130ae469942bb9a8e35142848d35057634da284c2c91a0a0c9c19d831b857234c2164c31b0a120c3c66982c906223302284cce7061e33346628ce519b62db466c430f859232d465e42cb857e3292164c2bf061632aa15fc30f0a12142c16482cb0a0e0afa285c4d918ed14260dc8c868a0f311402a8c4689ff37dc0038df889e738c40028e3289e32cc471f880b1c8113b65988efd12d23bea271cb2b09c63d8452c8f6289c72c8c7b084ad1ec513867c6848b1f15136e7d682b51f5d0c4e7da80091f6d0c461858caf062606e416d8c8a86170c4426d84d90615136e0dc8c8889b331c45938c73079a2c8226bc4d71c4a0ac471144d7965a388c3e48e2483f707ec59444d5964e2aa4269c65d0de1134609e81c7038106f659281cb008e0e620dccc81011e320a03bcb25037201dc0de44cf85020a2413f44cd966a2aa43638a9c836f07840db89ca8983122c545851a8973299451f8a32896b28d45f08a2e89671bdc59344ab8cba1bda254c873050112965228a3286b30d64595449f8ffe2cc224dcf4108b63d0a24cc9d117a2274a24bc6ef164d124e1ad835304fd124628b8b34891f26344c7827c89172afc59344878922126459f44818ffa200c13e405580aa2c9223fc45108a609fa202c0b7017209ea201c405080609ea23ec93b166111e67a08a031e8511d649f8b3088e70994238c163076111be2248b75088511ae35986b916810f5e45883d688d32b6c1e18b2888cf1cc43968b408897248448d8280887b26644cb827c86670ccc59644399ac635e221ac7c312122ed4481443391ce2cba218c909176e241a217c7bf0362241a216cb2503862dd41cc442b8ca61922214cf75054a3dda213c26107bd109613681028847259c1d144219d3a3ac220ecf0705463c22208cf970821106613280fc882b2e7428c44138e422ca21fdc3fb1f4110461fd8f9e881f27f44fd8b40881b1eec483440b9e8211547a143fb9f360acc7ce43ef871a2a5a1f6c963120d0f7e0f482368387070c59243dd8f7e21521edc90717d224021eccb311146258c49f43d7915e09f21eac2b30ab5023e047860b16510f4e132824087a3145459a43cf85a60b3c13d43cd810a17cc59743c3964a051c25e82e086ff0b5c1bf41cd91fe073448243c1828e10fa1ddcaab15310ede35586b107010ed614386510d1619221d9c7c311fd0ec61208b8904750e8e4838bd712090e660de8b248723)) (q (ReplayFast.packedGroup 6 0x132c59241e583ca079c13d40ad811602b21b7cb2d0b022f4c1b74735848e058c11d4731964e1c94263472f808e06ea396cf310816183479c8f4b0dc51b8622786e08e4309241228b3e8e3f242448287bb0c020a0238ec37701a5192e325856e8e271c8c389469d96521c9434e471b8cba2c8a255c2471646092c2558b268e330f3406844c7964e092c12384b30cae2c8a0ccc1990965099e13384c706311c5e13280f88e271ca45a047119d823b5203ec07d0ae91c1670982a11c291bf613286f982f608da157c2af0b0d1bde59687bb121207e42c246b18d620e0448246f58f761612358cbb70c021ac20b8c56302e2159a379c30b145d1bbe79486ed9e723d2a374c7c714d21612373c2c304fd1b967b584cb1ed91b8e28384ed07f6172418d841106751b862268b3e88e7091c23946df8e4e0a0236ecd8d1b451b6e35b856a8da317bc22b46bf840a241a35ec7270b251ae622684b7088d1ad639386010b251ac61c082810f762422353c23716f608f2352c19f032e167212cc60508ad095e1228259076107f612282570479078e14081fd03c6272a0c5c559031612ca351c49d1646197452c89d28d0b1a1459442a18f4a0a8459744a989521d043a286a289531cf43a287470e8212a45a046a390ee0a0225fc4bf098615ca350ca65147628da34fcb2b093a00ec180469d8cce16720d5cb23034a2dbc0d5468d8f221ed42c746898d1a1a2413e469b87d20f9c13d44019346100459a469986062e44183442b8d1210aa0fbc9d303ee273217ac65b0b2d0216597808505e91a5e4c3898904f91a1e3ae868f0eb11a162fe872708262f042c9426f930e09ba341c035007a035a340c9ff14020a0233fcaa90a2502160428b208cfb1a3c5228a3884df1e5c2d3425d84ba09bc59f467b8526161a33cc1ef03da09ea33bc1410af119d61ff83fd04f506860d08b79034519ce0e381cb04fd19c6595829f094e0c02337c261048e058c12145178d1e145a335cb35154e262c2894665806605fc2b846618c3a115a32fc991132609f2326c6c7164d19263df858e8c8f20242b643bf9656252c1df8b2e81b32c8406c8b5f01a5191604180d48c873c8c79943499e2e3bcc1a446419d9a3b8231fcea51d7d18ee7528eb88c7339fc74a463585fa39a2315ce531cd113fe7298e6e89e313fc27845c39b6a37222e0cdb51b9d16fe1958d9e8b7b36246cf45b19b12369218fc31f1af1013e0278d548a7334ec6aa44f3809e353a26bcd3b1a9d0d1e19085391d010c8617e84f31cd50bf626b82fd06420d1c70d44d789ae395217ec5af05fa170c6f045af899e17046e544cf86b616fc6db435b865616f46d0432b865616c46c5432b863e16bc6bd431f858e0cac6b242c7809e0c7c6a842b9850a004c1b082c6809f0c5415c8d3c805b003c0068283009e0f3c016435386b621c443c8353099d186e53b87b08c332ba450b461795f629ca30acafb1429171e57d86be8a932bec31f44e395f6171a270cafb1111136e57c892485bf2be43d6427395f2255a10bc273042d04c62a48130857f0afc66482df09c6338218ac2bf062a136c6654429885213822e5c4290b95141e28385ca8c273cfc7a846119e7a3d42307cf3f1e9d183679e8f4e8c173c7479745f99e3a3cb22faceeb069917ce7638eda8bd73b1476d45e99d8e3b622f3cec51db1179674e8eb28bc739d474545e19cee3a2a2efce751d19177673b8e8c8bb70cdc72f42e39baa0b8a2eccdd705c5175e6d68dc08bab36ac6e045d39b5a370a2e8cd811b29002e0058d708b9f002c6b742bf8b9e0afc65345cf994632ea189cfa506250cee7d18312864f3e947d4431b9f463ea2164c2c91ab10bee1648d5680170b240058d5a85970bec69f42c98b9e0c6c19d832705960b2468345cf85f6350a2e6c2fb1a810c4e7d3831287f73e641fd44e19f1213822e5cf8709c115467c285508b933e0c2a844299ebe10a2283cf5d085113b67ac850689b33d5426c434d9df20d321a5cef70695107677a841d09da3c0220ec41d1e1914e673384f389ae394219bce21066d0cb670f832c8647387419144f19c320c8226bc34709e213cc70b84d71c4d13ce2798e3489e313c472142e39bce0b8a18bcde5062d0c366f1830c89ff377c17e43478b860d1c27f8ddd0a7237b227fc4ff1bf5170e6e385c19b6616fe6ce85bd9b0e16c66bb85af9ac20cae6a6831f857234e218accdf05bd0ae627182b906560c7c67f8cdd06290ae615c8d2a89c7331c26dcca3196d06e661b81b8869f30d40dc4313869e0c4c26d8fb286270c4c7dd434f869e138c26d8fb089c70c4c7dc442988523dcc2718f68885310a47be45078a0e3dc42718f668a0f10a47bd44d989b23dbc2718f6489b310a47bc434d869a13b4782434d883a3c421a5c34b09da3c0a1a5c41d1e1d0d261a484ed1dfd0d2620e8f0a866f0cdc1a484d71c5d0d262798e3c866f13c4725432d865a0cdc26b8e2c866f13cc71d432d89e23922191c323065a135c715432d89e638e2191c4f11c8d0c86190832309ae38a2191c4f31c6d0c862788e4485c70b8c19085391be90c8627f8e02862f0d3418b85391be50c5e27f8e00861b0d2c18685391be10c3627f8dfe85fb0d2417e85391bdd0bf627f8dfc85f70bec19b82cb1a060c8a17dc2b91a5d0b7e16f832d06420c5c68042df8572) (q (ReplayFast.packedGroup 6 0x2c9c42d855891272c9c3b3865d10b607e2444cae715b614541f28b34910b17bc41f43b5823e046c36183b4817f02f405f827a816b02d459048838b5217e21acce4f1cad00c6058816500610d5e1ab8359167d1f2e3e58543165d03fe07f8b5b020522064c18a690cf921fe768887d8fd23b8c20e487b940e3d0a43bcd5d03be357a20cc053083106760ce82808f973b241d78eca8f433c7c7928f3b0c26141c1fd87a1082217243e584ec90e72cc43ff896d0ad921ae55b856086b339e41ac8e7a90d3123c3cb858e86af39ec73c83571655190673c8b9b1cf50d26320834890cf1d243ea48659662229c2b64863900e0af2416cb2502f620b237acb2d12c61bd21c5cb2d0f8e0e2a430c10f1641217e229813f0e7d05be421827d100e15b20b5c16b02de09ea3edc7db1641217632e8a451399216e5e2849690b31b8408a811908fd0326064827e90af2ca46cc854b10ab368c6dc4315964232d418a46ef89da1f9c37748519e9613b2268c4d1164902b61bb80ac909310fc061844690872284452827c907f2294303845690770d9c14982cf0efd20e601983008e67042c086830f06ed14be6df852f1b32368a11fc23f16ce08da2c0c7330b020a0241bc461167d0fbe36383ee860b36bc3ef8db086072cac1828b8f060520d605780b104f520c676a8f4b1dce3ce41a5882f8fce3ca2416c4c305c120ae25e843e905312f422348278c52189c13e4825965e0a741cb40fb81f22d9407d4823811e23fa410c96311fd207e36c881d95b62a82150c2a116550e5e597839d16be0e5a40dc2a3168120663b7852c879b0f3459041a3964612740d148178f32000c13f48158d9e2aac550480390062c920d1c03b0345204e001828090231f0c2c7480f81c20a02406caa9154107fe594820316c207fa0dfcb25037e2d640e04805964200e41de80d68feb0ef43fa416d82da2c9a401c0470ff309b417044d5930a2b5c550416d8d9e135209cc13902da15e23fbc29304f51b267318e851c9e18aa12cc61f04b107ae36481eb1651019e068806701a51fd6595829f092a0c023f9c1a3012606923f8cb2b05320c223f7c10b021a2cfa3e4cb230cba29142b147a38ffe1e8a1f7cb3515b20fba158c7c905622cb218ac78f06291e9659582ff17320c1a3d1c96d0c4a15b2396cb25027a071c0df46e585220a02371c6e51e76184c3e586e285971e8c6a58b25164634dc0d582cb1aa6359a2fac6e50e59173637286e28b5316a42fa43498f4a16a41a444d98dca136220ec5a9083913c63d185cc85fb1c1427841b98f461c140dc82fd1cdd0c8e3828322899f1e8c0dc84cf1b9d0cb6382832c8bb71c142ed47ed8f460b2a027c1b90f46013a164c7a305910c863d1870503720c8231ac1b90f461c1431a45bf8f4606e42df435b8f4606e41ad434783721e8c38283471d2913ce0dc87a309e516be3d181b90b5d1fae0dc87a3099e372218fc7a303720c7a163c7a303720b1a18ac7a303720c5215fc7a303720afa195c7a303720cac6d245d180161742283c6e50a0d10a637284288b971b942e544ed8dca13b2305c7a50c1517e63d285f8869716a41a5434d8b523bb41a647e98f4a3c623f3c7a51e351f960ba817904f51f8e0a382028fc314bc6c18d8c8fbf1d143a082808fbb2c9c360872701e11f6e06b8b5301a91f6625e814305c11f5e0dd8b7f03851f5673c83531cf51f4e595834300720c1a1e6c3cd164d1f4659a86d915b6156a3a1cb270be21d0c24b47cf82f6098411f47cb9e963d3423c8f311e691f167a087991e851f0613180b304791ee60dc87a31a960c7a3dac3bf09b90d0619f8341167d1ece1ae82ab067116d62da85a305751ec636386cf165207ac13082408f5f15347368e4d1cad1eb67418e850a9a393431547a987f6172420887a08f3f16445e2852c8d931b2459345cf8eba2c9a17dc7971399002e3d185cf05f635243d3879f00150bee17d800a8f4f06ac69a47a59e26100478a47a399f616b467e46e58dca2c920dcc1b916411c163828b2a8b5316a459547a19f560c4a3cfc2cb0591180e30f860308ad1e6e030805f01a912ee25d848c83f3092c1a78558839307240fc89068f33283c50682808997132c25e8a308f2b05ec0be8a2e88e702cc2394793899612f451b478f99b6043c66c478d8302053c13e478b8c3e188c13e478983f2072448043b584fa10f433483b48197032c06383948d6b1ad4594478793162a823c2cadb15ce167a35fcb2304fa0c2c3288170806300c42b846bd83c21afa2fecb290bfa1af23c1c4bd09190bd6593872505e91e063e389f88eff0ab42c3477d81be0ebc13f451d8a7e147237cc08900f91bde13086f880132b4c004418991fe1bdc484818905011dee04781fa8ef3182447f477783b61c823b9cd5d03ba357a399cdaf0e6636c23b5cd4b09ad0f5629583d48ec32c9c39385f10b311d4e59387630e46146a3a7cea91d7a3b4238dc03f0e32166659385971776166215fccb5057d0d3e123871b164d06e61a7803f03711d2e7418e571cd91d266ae86af1abd1d1e7a08a0f1e8500be06a802f01a106ae6ae81cf1abd00de591827f0ce600dc0d546e98dd22cb239fc443172a111a39ecb230cae1abc2b34739922617fc48247379b0a3632325c30b0c9516066d787371b6106562c981950a590026535800883cf) (ReplayFast.packedGroup 6 0x13ca2d7c96f130a16ba3f5c96f130a1faa18fc96f130a0c7a15fc96f057d10e64c28438865726144b7832a8ba326142e8400b930a002c6c08d9687f7264c1fd4411932610424dac9911d3126ce4c28d7e935b26146be47a993223a6a36fcb2d12e216ec2b9459f966a167c5c3845c868f1c9436f4321930a26444b783210c7226641a345cb9326172c3d449a7924e0a243cc49a5948a1a3c51749a3924e11024d0c05f0735267e2de85c18b820c324cecb9705fd0a36595827f06ba0a341834687948a28d2064c09b04fd01be3b7803d8d821a1a014c029007a10b2020c06f008203224cdcb2b094e0bfa4ccce630c8239924c9cf9304a23e524c8ce8f1662229c748452f9b5214ba0ccc19f0331084e39582131651049e0938676930b35cc0f58d748fc32ca46cd8da70fc1256e59a895b0a21260620e86ec900320bc79c47fb8ff6200413e45ab8b560c0241cc3bd107125fe315897d8b860bf24bdc63b069125e66d7820f1b6125de5908083077a1f6a163c96f198a1e3c163497592062f9c480497384fa210c2c74315862a25be64f80b51941205e6c78da3102d037606e85a092d31d9c7384961916a1bba4adcba30921255e36586cd04f9254e33a81208adf1a4c2b749519cf2124c73d494f861a36e46e6494d9cf21b9473d494b812e09fa439c78b10e51fce4a5855a80db0e54036839c861b242c18642fd92160bf218bc90b062d176648585d885c7242c171432192160c8231ac90b0c690d1e48583468e3b2c843f9871c92972f1c2ab44ad895a2caa4a3c3cd08ae1b545934945877a2cba49fca69146d24f63ff8b309273098411b48978ad21bda40ec8a310390eee59a889707751c5e0298716926f263c45647379b7a14bc2a58736925f263c28b492788c6119413f47cf95ca181c47746f78f9e2d9c37b46b79aba1adc6af48cb8f76243c21848ab9cf221e473d48179b76360c2de47c19e3e3c92053c465014d06760b8819d0acd143e46588c7139513f61df869e87b30014140413987020a043cc879d036e1632053c463102d01e65948263040201e40fd40a3870222ac30083a2813b143c2828b3106ce2cbc04e80a10146029c0008139165213f43ff835f016a1f041ec8b25102a1bdc516898a87b32cc42828b290ffe0d7c59087c107b20efc4138b2513422cac5948815147212b4180803b164619f240ac1e714d20f023e0c0b5164a24bc0be84268e6b0a441ae44fd964224dc56b899502722ca459884fd0a1e14144538367165e029c0008927016a2c941368b27102a24e43e0873502ae053c0f187c89277022c07f4927926e2b5c4ca8b3109fa143c28288a706ce2cbc05080a3014e00045928b2d00a62c9c59889391012249a49cc373126a2a8249bc1390142029c5948b2d123a2c92495cb31101224aa19ccb2d06722d6c16049358da61b5413e4933965a1324029832e925324a42b7492f8c4e0af2496cb310ffe0f6209cc367027124ae59886230e0924a60a48669164a132421f4927965a15b41e584c9065d249659887ff06bd04e6597898b02722c9a48ec4c9078112b62568a451645245e592826102f60f0a489c24716462af4449490b9bb6078c6ec42c98592352c6a94191830e064413e48fd815202ec1cd48fb81be03141cd48f98552161a47acb230eba1f22479cb2b092a0a5418043c18a7e0f02478cb21077a00ec29448ef91fe2f8c48048ed946e2f0c51648eb805200f40dd48e985b6226c2bc48e79a6e14e45918d671ad206ac6a484d687df000409482db03ca2cd41f78b2891cb22a41d948e38a863b42470c2d905c122de44b8b3091570e0414087bd12111f9e45b89cc8e0b2cc445189670ad91bce52286f28baf2acc15945d38bae174c6d78db11b4e366c5c58d988c43226c29285148c3b2024517460b83d21f02129c9cd04a627422fccb350a262f2c2ab42c58c3a188416245a98b52182a1a6c34d0c150c8e1a685f8861b0c3419142c9859235b2305c7e70c1510763f38f2a866f10747668ee4865b0cb438283371cc11fa61968e5c8ecf0cb472d441d883a1fa21a5cee90695094657385471651078e0f182511641078e5918767164d05be0b78b3082e72c9c591865d14b2062c2b384b302e6066c0f1477f802a1dfa434c12910d102b601080ac913b04a44554139911e2272091c12302711e8e3d18b3090772b6c59485470fc5092e123824b069e159a3ecc1770fb11a8e123824b069e158a332c4950d45198636685ef0cc10b5e16b86648a4f14fc29342b9801a0ae2298c48b0a610ed609583b480630134018483787fa20ea12cc8a504b11b96438849310f21b923ebcf411e86126c41b45fb8fae2c922f6c6c50bda17ec22b400992de002244ac0ab01b6110234cc699165509be44a826e8f570a8458d87aa8a7313c429c48df84d61dbc1d846458c8a2c82442c6c511091e7e3cf8b2891b7098c59448d78daa1b4c46ac809100e09f2251cad70aad128625184a1167d234655381f6919f2aac2aa48cd95b61552462c3f707f209ea45cc6cf0a2502f605e8574916b3b9c1a548b3912218141d1457180a215c2458cb210066035a3bfc6750efd22be2d580d6913f223c44f48ad8caa15ba455c11d111a1f0c43445619576158244fc2c5113914760f4851c913b2aac363881c819f035c5b380ce91370fc41f9827a90b7)))) (q (q (ReplayFast.packedGroup 6 0x2af432e89cb139a2fac3478b2b062219640b883811662222c0bb81eb152a1b041be8b290b12149c2f8879882ef222c2b3824d02e22c9c55e818b096606743cc825b035207842938b29086225941c383830ac102660bf81768123024404c81be953f05241704a9d965209b45434a9b8ed62a663d38a38952f04341f04a93827a1112547c13d0bf707542fd45918b22166c5e48b2890f721ec7a044878a7614d42434a8d8b6a09f2545c197033e1642544c60511fd22063ff888093f3103c4fc42e793f627f4173438f85621f1c160437d871e0df422e4a87965214fc0a381fa8fc72ca429f87e290ab215450a4311893a0c423b5c5390ed62622329c65313991fae03b87ea9277041c49d48ab827a114c39f4659828a052c32c819d139505de0bb827a9023360c6c68811164d177e2aa8bf30a2516067318b2d0bc6177c73c8e7b115639c443887670b022a166dc8316950712b44c18a3693df13b47548f4b1d7a26ca179c9ef05e5053e0a7848e84bf0af452741058fde2cfc12f8104858f2c8465a82c6806f006c00c801d006d295e74385e4916f25f42a58b2690db15a445b8b348dc721b43714a51800a0d1a42bcd8d10ad28a63048904864f2cb4732854d14910c4e1938312920724145e98902897f015425f4a0585b6193a4fac5c114a20c324f9ced10695193e059864e93cb1fa473849df9da60d2a03dc1ef00f5104e5db8412902316c440b46398c52189c413869706771e5c408431b86360cea21cc4390c7113f627e8b208c7316f431c40bf817e295a4dac8571429162e2f886010b1522665d2845c8daf263444c464f848e058c52b4643857e135a315ce87132115be75a863a89b3263c36b864f0cc615ba214ca1f136a22ac315830512f910467938f351e9a13b421483270626104426c8f471e92102c78f864293673b4479c887d0839264e0f7837a92a72cc44b3862508f923a64fa8b308f531a4c4c982bc86f72ca4136837a82d705ac1d847879e82029c7a1461395b61e1a1b2c83706ca09ea2edc41d0f423ce42058f4b0c26281200bc017002623a22ecc1f10026254a196c5d906590b8e171832c87f717642ed432787f60c9a18dc3fb063517963d485e4935b1ea475749918f523ab2164c2c913650c5e6e98316931335a44d6487390e62cc2310c62116690fbe08e83ee846f1b3c11b4899911a2642434c9df166120e641c8b2a8fb3258c59683cb00a60cca3bfc11d10d119a6008877e815b007c05643f3913228a2093c3f3024d0fe64c489f2816302c44f2412387f2048a215c7d916490be636b89890cd210aa096c5ad02590bc602a82f083230ac417c415782ae0642540c1090396011c03548199652182440c42a7854e161a3f5c37701f91b4630386d085fb1fac17e489d913a0af253fcf4b14fb3e045024a7b8ffe28b253cc1fb00c6080a52ecdb90b81205e52e88168b9b3ad475e44cf9d6a1732186c4cf061929de4b186e88dbf2cb43e386de8ddb18343764a739136167a536c4390b6117fe0a285fe94c72cc44b3878b08f90b2e16589ac91cf239c4d649b59d0a26d2530cb210076091c0694a5f8c4e235252eca511b71296e76a8e6d0e9f22d4741834d0e9e17d24a1cb311286257c2bf4a5784ca090a52ac109039601aa34ec6850d3a0a02528c54b1b3526164c18a348b87170c17e420f9b5e36c41078984824f0584093474f936a1d3c43e404980920342527c7ff1465293620e8f3885e7015417945c38aa2170a4f9c6c313e5292e7278b2b165a39942a689ce8f8339e473d88ab0f81286e69b8b23164a352c0d58a1a8d9326d432086c8949339b450f4117822e2162523c29104fd290e6e88316924f3d044938f42947b0af42478a349473359c4d64a3394622fb45164a2b867a1fc2514c5ef0c05287e74189b4943b2cd455586d50a250b9e17386809437135c21c480b90162cc2301c6c50c050b3619e82cc9433199c500865b0e4a15da2e6c60d1d8217324bfc4391b1d154621c85bc88231544208463992fe18e250bc62b129a18e2418ce83136a3aa23d6c7ad1369173641885cc941f20bc7c08a0e942b37341864a1384fe0d741664a0f9e723d2c502c4ed0b950c261848b2a8e971d2c4da430986122d5c18345af8b5e0bf2501c60d105e1bb637685cc93ff3d044d38f4293eb209c49249f38cd222b216bc04d01620b5a093c1ed024d27be27185b293d3195c28d49e5806600b24efc9630ffe11d2330c6050cc127662a68e4c939f18ac31c43c58ac61e3442d415382a610f215ac249078a0ad24e4c6c30d8a09f22ffc12f070217fc21148db8f3a275a45ccb35155622e236fc4810dbd134e5938abd09a5084e6d782131b6108de0f586c711b608da4e1cb27157a197442d49bb850e23523a5ce65165a2cac727854d0e9526e616d8510932712043cb898d0c9126463cb8648930b084c13f47ad9cca2cb472c8e6d0f5925be2a3853f0aad25064b3894092170a24140486f944e144a31ac6350c711f06438828089bb2cc4445896309b91b8e39387250e2621bc14045c98b9210422fac993083a1b8c2fa87c08f43264c3d047b9930a25bc3dc45cd9326173231cc9910c7106e64c2896f121606e2267c96f130a133a2f2c9910bc910864c88420809f25bc027463592de261431a45bf92de26142df435b92de26141ad44f392de) (q (ReplayFast.packedGroup 6 0x67e0888302832f096c5924125832e067a007c00f02490c4616883108da31274541459d91221b4200bc00f002d15760f38a6e882b2cd420a85108a272cd42ae8be90a2501ee1b4807a865f202c197428b859e0a2a03ec0af00f9104e59484130b3903e613580f88bb3003c2ec46e78dce3b22251c4a3166925b600e801901891306011801f0189029604f80a5087d06860d08b22870b0e14260485990b22cba4abc1eb070a2a44288477995ca1de24a5c2910aa525064ee88fe92670704015894a812f025c101419982e2066247cc44916ee111245cc2a107291b9e76587cb0dcd21661498394837b012c1cc4117964a09940de411390b2045c089847e8cc7050c13d4645820e1912325c6630c951b7e14788f886072cb453486de840f1274181406580e20194103486f94d2260c476459f932a167a015c1c100560b82436cb310c4a25b406046a78d4e28c2435c16d10832de40dd46d98db22cd23f3ca45164600ec595473b965a1324029873b12651f4659a88a30db31b645f787d080f7020403d432f85622104197428b855a0a2a335cec30be6220c3068507062617242768f4b1e7220bc45a85cd8b9a3b5a2d2ca95164d167e53487ff11d9151e2458aa90b3d0e3631488270c4e1f9c1c687e710d612f41fa81670c520f5c313865f164202d459583bd164e1b3c3a18adb0b4a19ac59480c304da071c0e0438d965e2cac3cb83f502ce15a41eb849d0f0623543bf82d105622cb41c6854690d72aa459347e78c520f5c313865f070a1f9c593483b95522c9a415cecb1d921d8c3b288239232247c5a0481d870a2b6c28847f181561fc21bec3770e660df21f5c3eb04fd205e59080390212034a406c9630861040e411810287bb258c1ee45cf9da621f22acc3cd0b9e15623facb2105260a6441a827f06ee20123f3c6cf10191f6e4b383b28cd7207456b866b16511f66592867304fe04f40df45a7828e09b4103438d871a09f41eb85a6838f2c840e3867306ee1dce04187da80fb021c03e47439552197c55044d59552082e45184d4815b082c056419983160664140417f82fe2cd239dcb9706611a9e5f88a2e8ca7202446a848f0ca505ae20286a703e605aa06ecb3111aa0372238c24708e11cde13d83cf0ae31f942b846cb89e22c946a58d5315351a966c687e11b521cda0b5c24702d51a5e59689630ffe1f1c2b94687856e1a1a195c31509e2354c51c8d8f0656205c59345cb9e9613b42e5464d964a070442486728c67291451745fb811e24122efc35b13e90bf66cd82fc89e733143c784f28bb72cd41eb85128aab2c9c2f789c28a8f0fd4415406f80de058c591452192ce28a2062cd5d1abe2c943b980c481f3023c31980f889fb01d404981be89a707ac49c864d165111a63fa8b2a87a32cb43e389710ae50b1679885da846b25244354205856210fa0a8c15105a22caa0bfc53f07a105461028b35164e0544200888f117105461028b35164e054444785de82a3081459a8b2715561b3c0a8817f09860b140bd8b2b092a123411a886d0aaa0894598886f04a215f406088ab16420efc1e5852106ba1e6c382871687d711fc1bec2ab08910b1659080b5164e081459a815109860fac5948147111e0df42a385a5115621241568469040a2cd4593888f058a22e2234c05306ee1094046809908d10fae1028b35164e2aac36c8205111e2cd2126c88b128108165958151092a130c1f5817b0ad212320bbc37704fe021c07f416d84d62a7a0a8ca45164e054459a86cf0eba05b455e865d13161f9c28941518d1e0fd4522824d09a6014c593865d0eba130c0bb81eb0d821b34594826d16622cac0a88b290986260c1e087e3028e2a1c15586a482a3158c2b382050d2e18a40a88aa301822c8407d84fd011617ea102cb2904da014c261852707821f8c0a38a87055a0aac031809b06f60812352c0630d4917ee1ae87d889fb04ec2fd4205813209fc0ee81c482ef2c9c55e865d0eba130c0c58b31165605dc2b4831082ef05c40cd82810f3a272c5f58b27157a062c0ce820502ed0936522883b164e2af432e875d02fe273424c81f70f2e2cc44d486cb0d9a255c41384fd16622c9c2b18567033a054412687430be203042be849712ca25744a4873a93532c9c55e865d165607dc24c875d031606742b4831089fb2cc446a84fd0af91cee39d8b409077222c59846618c4a01ba269cb310c4a222c4b3847d0182289c593888b0cc2134c36588d489a72c9c55e875d09a6234c42e4557966a144c2ab81eb107523367a189a911990dc61b881fa95470f2c06046a582ce19cc0e2419f833e104c3524a958bde134a4d7c75d0cba159a4c3c6b3037d0cee4c3833a919f2c9c4e1865d157a17c424c81f7033923367a189ff135e05c2442c19d0931066e59386570ace066c28d4829833a274a2efcb350d9e2aac2ef446995b611a41368b288db32cd436c88cc8cd7051c41440c583aa09fa054c0c501510cce025833282ff05fc59a888f164e2cd4367866a8f3329144c589cc836f06dc0ce445b88c2116c59f40a9815211021becb350d9e233a0e8c1d1167d04de5338b40824b049409b801682ff05fc1688b2a82ff2c9c150817f08020fac55e885c82ff15a40bf425b84da0f0a0f0c627110906a602f833482ff130c0bf8b2b172205ec246417f964e1d7415084c3148a) (ReplayFast.packedGroup 6 0xbfa17ec35b05f922de7318e6d165a1dcc1e48e4c90d701fc13f42d985b2079c59281bb16f2238230dcb2504d6052443541898c72186c4ac410382be062207ec0fd0796040a17ec8b705f9153e51f854e88eb2cc41c1838708e918fe31f88e29343124c17f493b8ec6001a131c0b304c624ea034c8c3075e26840344815902a2c92397cb2503ba1cba420cb250992051c575826d00a62102397cb2504da1cba21ac88d08692bbe01f803b0ac5172e2e58b3495db18244b388fe937326e459a456f9d4218fc2b7469f8d821d6c34f46c98dae23a20afc15f0ae5131659385f11385118e7a08f43141a118c2d68b2303562c921e4c3270d92287a18cc3c9098a0c624a2c3cd0bde21664a2885895d72c9402984c90ff12ba6156891c894b260c2524ae79e623b042f98ed7110622d42fa882f10fa1bb476887470aa52b865548490897f0b2418a84f083872c940e184bf03810eae168817b07552b760b38023003e006c25e87d895b3078c3ae823c955f336c4308cd8849f04d40978133049e276c10880a7142120b65928053105929ee0f384bd1465276659481e7164a09b454e814701e624fe42082e08b970fd43d944df9cca2cb42ee85e313b21d9a100c82f0b9501c63ff893e80d301b403484df040101a6038806907350dc61288adb06e1286e3528a4292731f9449c494b823a044455743ed811e0fb247cc94b0dcd030e59285270782030c561482194f63b222f0c7c710411146155845111f117762ee85e1133239c2473cd830d4909a618a88e7143609a226bc31509ad2b560a38ab695a72b3c2eb47f9964a051c3fc4ad183d22ca242bcdc510ae2852408cd5314711d0e42b831684d32c9c6c1881103d21d0a12ac269041209545a04acb911e25ba219c2d50b0d0346597843305da03422bac0810ae90c361868e568a3b0f9428e4ac98ffe23545968b2b050e20dc13d47b792c61efc47f442989fe10a23c8c7b70f2225ca563cda71b792a6e247863292172cc42bd847d114a2352214ca9b08511d6659a81e90f651a7e3b487588b5b1adc48543c385261a7a012c8c5004a0f0a17cc9a505f223520d0c5ad034126763f384ad133a2caa562c0b316412b0e594814700561f8c5438063119d27460a3805513a20f0c51944a389462cd255bcab71649057e0af8584958318244b381cc832b2ca43b7860903292afe592805315772c940a18ab789920b8255ac205120d26764ce89d49513229454447b3966a14fc20a42a7855a0ce2147c28f054d1abe0e786af16450cce596835d09920ccc3d94ab183ce00aa557c2bd0a812ab627182f095070cf454149d5895a1f9c18049d180aa079c170457d93aa2efc4e8457b8af62f9c2be46a98cba1aa21fcc69307f119963328b2a810f021c59a48e183ce238253dc8231d9515065348a7a860b25e42a083048f0726dc2594495892a1e0a3b5c1d7167d19c601a83068a572cac1de803b0ce10eae24a84c30919024e597852b07560e4a03ac09300ea29620decb25039606f22e0c25115b61462186c7b91b0616f418a876b10222c9c2e0830d04260c1400280c4954f2ca40a3851e954b0bb4180486d96621ffc4364aa1964a0c443478b228577202415d47339d6a150c75e8ed51da2117e45a887d069a0b1222cc73308b2117c3f746898cba1a2254fc26502f602cc121c24904852a6e4cc8a1e952b39b43b9ca1f0ee639ea2c5c2130b15172e79c860f0b952a0e14c8306843315cc10c858294df02d42b6458b8a960c14594800312f209fa05cc98310b900ce1a383810b160a02008c0b90066004252ccb2503822d740e147db8c122b943ed4a29944e0c2c4fa88090d4d289e4cb8807146d27d6185843d1469242e3a4890b018926a615b868f164a0984120485783d22c9c6c1885687bb0f74596499f84fa1efc4b9467d891e19f2043c98b010d25de590810712ed25562a980030dcd233e499813d04fd20ee591865d148a22641858828903f0e043dd888b10191d561288adb08291d0e5948d990a96267a043caa90a2501fe03f80870ae91b665328a6b0e250e361c68b310db218a4451884316422cd4327828707ea07cc32f8b2a8e032cd416d84908db315a459888a316690e364678b29071a15a436c438d871a2cd41fa8b210c9e07c40f98b2b0cbf12741bf864a871b255459888cf16521d543a687570c4e18a41c6865f164e2aa43a188ad0caa1c021c6c38d028e2ca431483d70c4e197c41d881e8e031c042594955919e1b6459448cf8eaa233c0f48b310c52189c5938b350cbe2aa428948cf9662233c3aa8b270c4e2cd4314865f1552144a467c0b50ad219bc59042c393c23cc214ec29d05860e4a44cc65d148a07da448cb350a4a0f940bf40d18b120f3406848719642035406b803f0d45217e29f83e510bd1ece3d9827e8ffb291412545a38b4616dc15d455b89821f52251cad709462f1c2ad4773943e10a44388e788adf15bc76946f783ca1bda36bc7fd0dad124659a8899092114b60a481470a591a2659186890ac5196659083770ee609fa325c1670f0516ae59582d10b5518f6590810f0c7918e65978b2116560ef44aa44af9646296425742ef964200fc17745df8bbe2c9a309c8cf164515c64458638861b0c7c186432b823e192a18fc31f0655004600885708337066c59143038cb22c8a12dc8a30c25))) (q (ReplayFast.packedGroup 6 0x2c8401d83f5093a10540d28a5106f117165988b2116562cbc1de85c5095a29144ce87e716460a640d2866f165117165958b2f0e4e3d4c2a68f1f1d42225472784f11dba211473285c50bc6044408e8155029a24ac21086890c3a3e046a581ab0802296c6a98a390f6609446c187b9165236641828eb51b1a152c36086611b46065469b8a850aa6135c4b486ec8b8b015417885c505ba285c17789e316461a3c47a4a1796422ca4330864f164519ce54b8b22834b2c8c3128b2100de091c0d28673010623c2422c7a3108a214c3138a1693c7098457b486b8ada278c421418f94b6094429f818f16511c9e02a83f506222c8c3308917165119be562866e82db2ca436086010e4e05b240cc84310d5001e3ad87690e46001a267cf81099d189e59886270aed1aa63ae868f0d51063e360876f032a206435a8281031e210c5604a5b8802262c20a47af9cae178c21089690f5e179c7608a5a960b2c8c3ae865d031620a244cc05503ce24fa414cb230d1e291432e889910512c0e0ea842c8e8325f421446578e82195c24b486b8bda09f2338ca2b10d5010e0218670904320f442988208ccb062c3324b018d9e135218bc3170a962a12332c6810cc90c5e4bf83168d770a440ea86ba94e71eec1a348b98afa122c45c48ab966a149453943eb91560faa524cd830d49285e450825e904339ec524456f9c9e2cac7508ea90b9a3af445a834d0bea21f4768856f0f96285a3a7ceb514ca20f44108e7b1daa1d3a57acaf31d510c5e6cd8da315ea0c5a57fcaa904b52bf61e5816e95f7086c2ae406d853e149403649598ffe1a3c4ac4af988da261659783bd0102114a109c94f042626124bcc2b112f11b766cd86dd16512bce7278af88fab395c579443b9b362ca472789690faa02bc3a489851cad10de21b843b05c12be62ad8a950e9215422adce4f165639b454a8a1f0ab615423b5cec91d9623e41d683a50ed515ae0ae81590ad52bde0a384c9127d29267318a48839f073c2164af3933e02ba36ecd830dba2bca57acd830aa12bce4c28213129d28fe5328a3f14612bc60ee806a95cf25fc75489b50e952b861a98886885710ac1bf4aad955a16ca1cecb2f053e14941ce4add82d210b2229cb2f053e14941ca430d998a393c0578aaf061904fe22983e5027e14fc221407983d201e2395cb270d821cac28d4a89877e15fa0d0cb27157a03c42cc81a10b2d081e1038b2a864316f44be8e4f1656273c2ad832093232a2479247af8c561ebc4c842019d8217a476a8883116a0802541c53b0a6a2cfa505c8a716611a5e53486969343293c34a87ff0042008c4b188430afe15b41df8627104e123c2ef87bf146e0a845958585095a1f9c4d049e38d2628ba4d1c80b079615b24ccc1cb009601aa121c55f0485262655783208ef325c43bc495185b608fa2c4c589165918fe31f856e888b11045d284448fa3051c0a18b2906c21f423e0ca8316551e262458ae08cff19fc59a47059e82282c7a145e58f822cac2a68b2c8b272544595442594ae00d42f240af8c56264401ac9991cd9009e01a802703750236046805306ee02bc212459196621894382446d802209ea1eac20d08da0f520b6c59302da1642187c9e31345037e06f830e862b0c544c48d4b09ad19ae3048788858b3c7c76085f311063cc475e85cd0cd622d47a08f430e8e0b142328a88927f24fc59249859b06261459346ed8bce220c798862b1d822b9c76a8ebd116a3aa44178a1f0dda39b42318e570aa229724c2c94f130a152c6cd8550958723ec47e84408343078c0d0458992c6040a29eca010d020e042f885888a6f14dc29e8340952f1a3c47a48db8336062c140868111b52a2643e89551da128ae592805304ca01da3d3ca390f4e0afa4d4c1e51351286e2a887a70b7928560f384c3146927460f1834f092d16265978abd0b1126be4d78b2292f30e044ba48e18f721f82187c30f01b62a5a3c4c97111dd1bd63c486f48dc71b8c1a345779662258c452856c88cf243428684670d5615da14dc29b059921566d18a848fab393c595862b13221f5473684c112f2395c4bf88548093017402442bf857e26246a58642897f174425f400b80161ee42e9830511c126467448990935b3a244d645e59d1217923f4ce87135917763f485dc933f1fa473947678ece177218bcdbb062d26166dd8a1485930b246c847b98592364a005c2c9001516c63dc85b08b7b1ee42de45398f72363a18ac3150a7113c618a84f0857f0afc29c495993a22c923c8c79104f9030e0618b28919f2b0c59247fb919e2c9224ac3e309290a7614e8b2e8bbf1fec4cf431f863e177a471ca6913091ede45087b6903f28ac59546458c8a2c820a5c14b103d00461698010865704ac19540cf819e2c823f9c7f31669223656e8b248af7259c544419f8af62cc208dc11b033d04960928b288677223419d400f82ea003a2cec6c50b39178604785e08d132c8c3ae8688912b0fec727464d9aa6084c51c44bf8ba62252171c4bf1b8a19346c982e31486360c35248e194860b8a44aca1b05c51c6615f84f08df71c6437d46cb87ea192a182cb291b32152c5634213842625b435b830485830ab4160464d8016364c2e943fb862a13c4164800b1b0636442e983fb0d961a92027ccc50f1e013a0b0c287028605841ff848114f61932054c8950152) (q (ReplayFast.packedGroup 6 0x2ac0f48b31165602ac0038b2900aa012405a8b2d14d21ffc36883f91306013c02e86cb045210aa027c94b10860ba2024c049165e25dc590803b000e2cb43ff83bd16520fe402a8ae5032a013c0b384bd02da1b943d28a55111a0a6432c404f965a1ffc31389631306252c2a0875702dd01265968b29000e0fe45348983015607ac5908055166221b444087ff0c9e2cac13786d10076209c06083cb108e257c4b5804904be089c10f816705ae068c039804f00b203ea027c8c50cbd01262f782e503421c0c37f872313f1001e0038b30806f3af476085cd0be6117c1628ed1006e1b9a003c007165500c67c08a02800f02ac0038b2f00622c845968837077a00ec1238049158a07c439b4031800e2cbc05580550ffe00c42dc804f0c4a2c841de803b03d629ec1238227127e05240a3813d16521dbc0378399045e072c033827f000a0d1c209404f8d2600c42dd88430f4500c63ff80ab01b610044c6811101b610045908007165e0ef401d80ab00aa013c24e80310c95044659481ef03da051c136865f11320444527404f835632d459084f1009e33143d380071b0636346a584f314da3d4c2a580db131e2634413898b1f0202ac3dc86a50e861e3c3ff88951d42015476e811114f6089c2718a4f127e39ec429884f028e398c2b68d990bc615442108a5d13ca18ac421814d1d6a3b042f981450b5e34dc1798163039d051675a88531cc6396441081448223189c15e40db8ffe001c055805502222ca40f781ed028e09b444c80db02aa0fd432f41559652051c13688990ffe293c42081550d262cbc4b18b21077a056c05a89a1038d056e421856c828b3a847548ebd0b9a117c2b78ed1028a04bc2a941118a9602ac65a8b2109e2013c66287a70f72001c5978d830d4a1d0c6c6878f0ffe0ef401d88951d4206ac0f580551dba056c088811d050605542db8a7b044e087c6a5893f11e201242798147027a050c041867514da36642c9827b0cbe154441b8f53134a097c52e8e631a6e17744f285af061a393c2108e59139e2084755863f1d8617341a5887d0be60d342fa8aff1f01056e76e8e4f02ba0e340038ea1164222540558cb509e2013c66287a70f72360c35287430ece10843ff81eb1ea626941348e570faa3ad457f8ec11f0217cc3ab84b5145a29044298a6b1042398c7548e6d058a1d3c4e289c10eb6056a0aec007165e2c841de803b015601540ae849d07ea00c4325415d8ffe02ac0f589630c4e15b40b788a10d2624dc12f8227029222620adc723096500c6113821f009210aa003cb2b01560574590803b015601540038b2d09920694018898f131a209c0ad83f300de091c24788d50506089c562872d03e607c416d81bd079e259c44587b500ce0a320adc827165a015405881e111aa0af45518a33044e1cec07d8899055a056a018c0ab09e200c43308d37062a1ee4473874304d207ac5908625048e0fcc0038b2d034a3d4c2a68e650076225476e8eb50a86222c4b38aff12a6393c0608f81077e1ebc46a80491d3e0a1c09c415d83d22ca20adc0590cc504e641b846c80632c840038b2d016202ac0f58aff1f0232d4278804f198a1e9c3dc88e70e8606947a988951dba00c40ad815d02b20bcc1344031800e2cb40d28edd015607ac57f8f8103c232d42788b21009e33143d387b911ce1d0c7a984c9112a2af402a8031165a0b4c16782da806300c40ad826905b61974522868f134a0ff415688d515d20ce449484d9126e0d1412884fb0292186c35a828b02721112058c1650161056e2a18eb5165a15347328e4f0f5e3a7c41b82da800f2c8400382d7093a0fd432582d51409001e2e0815d02b6001c2e2464f8ebe290411a45c58ffe189c2e240ab81562cc22fec6670f010de6591875d0cba2914347817106f1138e419883d146502ae055815d02b20bcc2718b228b8b222c2db87ff0dae1ea4247825f096a1a844258a6b148212a6286880c85e312a428d40ab81562af402a85c516460bc43ae865d0d1e1f240a6818f0cc22ca42fe848f122e145a2fec75d0d9a17bc37845c58c9e2c822e0c7ff0296222c36b896310d223a453783bf09b200cc4308a608b23218c44e44e38c9e2c821bcc18f0ac50c4614989d485e32c8c34782f111e902ae055815902ba0bcc591864f16410bce52286a8832b29dc59640ab966206540558b230eba19745918a4511021a3c2b182f1829a2ab417741cd965600ec1de829f0a562e5c4cd41c58d5e28620cac64f164102ae0558159032a19ca0d2c3f5062106563278b20815702ac0ca864f16410656591875d0d1e1f240c7c14d05e60bba06dc0db15ba28ca06dc4bd02ce0712055cb2f1642015405580db16461d7434787c9029a0bbc2d984e305e22cc43ff868881b72cbc595829f0a4a0f941de803b0a56266c5cb8b2d1762036c40585910f65036e59486c10ede18242e085fd032a0a043dd81cd1202282c225839c81572cc402a8b2f0b8a2cb43ff86891646063c25680ab028e1c9c3d186271142097c130889881572c845958b2300762cb43ff83bd16521b043b78aff034a0de40028299068e0bfc20980ab01b6052422281e714f61a4c4d0418f8b8a2cb45978b210cde2cac3608aff06f21ffc3128bb10b76063c435466f8cde2ca2393c5910b951a263308b290a7e296c48b89a486f318243b786610d82) (ReplayFast.packedGroup 6 0x2cc43608ac5006600b42648053135e1f2457f89630ffe12d43138401091e099416d862907322afc121886503be07641b28225024226e40868a8281330b6c3e8846d0ce202042ba833d055621c40728330807b2cbc0f088d5007900ce59880070d822c8c3ae868f158a2cac32e8a4515de00cc4c183f905f21a9c52f81e1107e2cbc1118362806700a40038b230eba291432e868f16562bbc2648b311646198402986c10eba1a3c5628a450cba05c44d787c900ce2cac132822301322cbc55e888b03c2048c01e88071012235451e82ef126e13642d981490702152430b81bb01a22bec359879d04ee18f4019403d96622c8c091864f03c2222c55e80530eba1a3c5628a450cba05c44d78a31134a086c2478629007a1a7c2b68aa30ee214344ae83870e7603e43898acf056628244bc4123925e1b2204cc22302f205d41b240299a6a1fb459880071646198466282bf0f721e3c360875d058e1a3c5628a450cba05c44d78b2b15de1f2457f8f531c9e3b745968e6311c6258c3ff8a4f096a24bc31381e7091e2634132862911d232d44858865165e3a8429c83bf0a5e02640888029044a034c1b1804906ed00a63608099080219743ae8f810a960fec3ac8d99042a360c6d1876712d2108475a8121020e00a41bb859311f2001437683470f063c7a024c5450091048632e88af01a6156410f8788822304f40ea81be813319741118233045a14a43c48558800f019c2b4800716560b5c1fa849d0c960b540b3400796620264003856916522c8c3308ac50222050c132882c82230fd45958aa1164629140a88b2f106e0b5c13d82650245001e2b48006817f398c5968e4f042d02f659182dd04e618e4529856302e20bba003cb31165a258c0bd809916521b04591865d0eba0fd459584bd0d1e23d452287ff007e26bc0b8800716621ffc31386c10d1e258c44589250c9e044436b88e90c5224dc26c867d02922994535898716822b3c3584007965e02f41de829306ce000416a88f306020c1c21982b1017e2cc459687ff16461a3c4b186c10eba1da43b880070b06086443a815b02e502fe01e8629104e001c177893709b2160c10c85b302920d4c2e389870d7502f6598817b16562cb43ff862716461d74347865d148a05c404c8b2911ea258c1fa82d7097a2cbc05e8287028602fc59184bd0d1e29144d78143077a2cc43ff88f512c60b5c13581c103be1b045988ac515fe19741fa82db0ea2105454f88650a7614d43c487ef0ab222ba05fc03d0c52209c003826505b6048433e848f05de210c3df868d09fa29942d98869101a070c2c184e104121cf457040bd965e2cac16b827b06c2261413d808107ea1b0457f836116461d74347865d148a05c459687ff12c61c0416d80bf017a122c3aa84ab011e2c141a38a210de9048e5958b2302a22cbc1de805305a219743ae8aef135e1f04547817706ee0d0c57840999646048c1fa819702a22ba4597807b01322baa0cbc123097a0fd429f81471092149c1e08b2b166205ec2b48196834b200c048827e832f2cb44b182b104da14fc0a38b230cba1d7416b84bd0ffe200c048895904fe15cc144808b1442065c591875d07ea07bc0f6867906fe028424a85471051065e2d38a9d0e561b0457f85cb165d05b65978e9f1d521cca028cb2915aa233c028867882472cac5988b01166a048c0b68569034905b6091805316560b5c4c182d109862cc45808b3516461d7432e8151165e0ef441b819716522b943478a4511ea2bbc0b8846902f605b44148681091615f415085ab08f605445978265105a1f44380419796022cd45958b2302a22cbc41b807b01322baa0b3c5691409059645c89d282472cc45808b3516562cb44b1822f164600ec12f8b2f130609a43ff812315ca223453484890dd2081c1a98a010bf9048e59582d7165a1ffc1de803b02ce1f1c4b18b2900f605940f68123165214fc0a3826d14f22cac0cb822900aa1e94249858284d32cc45808b3507ea127459689630c96001c1c5425f96622cb413788e9166208bc591816707f22cb4594819700aa1a5a117cb3111022cb2114c4bd05260a6404c88ce844f398c5968d8315e5073e5968e4f1656287c43381ce842f26243a4832083cb0f9c34d81e506e108565948d990a962152100cb290a7e051c33c8a870186233c33a80451585058659481ed14f205820e7ce63165a33143b98aaf06b5072e7318b2d198a2a5455785bc838f2cb41b78583056220520dec17111b5068e245859883431e3c66284f31435065610a82170a65063e6a5863482cb01ec1de837f078609ea0aec3510549056e5598ab9168101663a486b700b100d63f480351359006600c87d882b317740378421040105567318b2d06410536023842c828b0d744cc827e826704244cc411196621ffc4a140fb92fa036e72c8e6d079101ce03989ce8157107431d8f3906921042011c97b0821008601180210b2501ce09781330bc9006600c801b0b2501be72787d4800f001c033cb350d9e021a02eca99062901661ec80c4809f05640c740078156013c0038b2306f21984598404f83d22ca2024c7dd07b1001e05581e9165601240d280ab009201645988007009e2ca202ccb2101622cbc41b82da809f222c32783f913062b940f0859111aa28bc51685711476299c34f850d08ea27f439485d68093))))) (q (q (q (ReplayFast.packedGroup 6 0xea4062812084d72c8c5228865096a26dc4c68269931e0f12078ca4503c62cbc1de8217073a0f342a281f901e2112c4df89c7136e2ae41a38a350f7629ac371858c831f34d45918171196a16f44be80db1d523af40e088b50b5218340b9831b02da13b47a58a4d10fe173c2a9863b0e92063a12fcf311e963d347a08f430e8e3cd42328990844f393c72b8e6312d2089c01a408d811a00a212ec9eb0bc22a72119c53f000611fc293846f03ce0ac40af422f9062081a0efc9f303bd08b60068b2f06c22be2114c175001a2cbc41b8361130a1f92112c08f0e2d088e54183a11049087e3e3877884372cbc0418065072508667a58801116a1c440e8c76b000607420ffc17303fd081e0d58ebd110607041034217965e0ef42294215801e11b2107c9690c1a18ac0ec42078c1a22d450741ff83c20c6a0f7c8b503be0c6a0f6c85102d90786276816c83b305cc38881d90625077e377816c83b325840b641d59c9e1d9a0e8cec91d961b9c1d683a503a106860d58ebd1106068430688b5032e20041898f4b09da062a0e6ced1066d070e417860e83833b0c76b41ab9d8217aa0d0cec11dad067e2e885d4833717442e941979efe141a0c5cf7f0b9105ce7c0850682db3e042e44169879a115a0b3c665164d0146264805082cb12640b2416184a20c3a0adc53d165d04460888b2480db01b459741598cae2c9a0a9c6c715fd052e36e8b2680f301e4594413582a216c2008c13502950036006801082a30c5429c4145828e1cfc22784c90d720cfc1a1825d154d04ce084804701f904965968a6911da054c2b9412389920faa090c94d0871024e3e3848101261f3a08bc45909920df409e873e81f30ff457440d192c62cc2058c79d141a272a04ccb2d12e2160a049c9631661019e0b8818b03360a0202ec6971659012632d8125139500f629d8271063100de1ae83410106024a016c87b0e0a206c3eb40199652051c4c94007805a0064003868f16462104594402d800e1a54598869310862cb44b187ff0eae15b2014c67515d209ea003cb31000e1ffc59680191652210459880070ffe202c00c806716562c8c52289af165a014c594826d028e132457581bb03aa2cb42648b290a7e051c13681e902ea05e41bd8a7904f60d7415340079a960064594800700ce14fc0a38b311466079c595826d005200ec49f884105b201340238b2d0c4e058401b80b50c52123c25a8633095a00b4597888b10d20efc054824702c61c7201bcb31165a258c00c8b29028e001c13682d91e62226465a84f11aa601743dc87e100ce14fc0f38d9b1ea6393c59583fb1dba0bac0cf89251f020efc5978ea100f6360c33a827b1b1a21240e380a50526368c107852b1d6a0c245428f1f10f227fc47c815914ba2b444ec81a0806701ec3fb402d877a01ec13d80a5062100a6594826d00ce14fc0a38a3303ce2c8c52289a5135e1a9c200872f0a4e21240f481ff14f2032200cc0190d2600a459586c1166200cc4318a5f03c220fc59783cd005900ce00c869316621a544218b2b0066078436482bd0efe0ac439d875715f900ce00380190d1e34dc3f682cb0f7200a40d58d4b09ae25fc2978169165600ec59886c115fe3e042a58f531c9e0fec76e8b2f1d42360c53683170ece108401984c915d6014c0e68d990e5a3c7c2a88a5d0faa00dc00c869316621a5442189630eae15b201bc74b1d6a3aa47608ebd0b9a17cc45a8323105e1e8443e8ed10f961b9c1ae813280671a4c598869510862cb44b187570ad900b612388f080332cc400c81e1005a1b0401987ff11aa2cb449b80530292099455b403380663a7c3c780190a8600b465a84f1005206ac6a58d5314721ee459880070d822bfc7c0854b1ea6393c59583fb1dba29ec01b854d00a621046cc830504ca2b1449f8149126e1b2473285e31d6a10842f3804900a619844d2898d104e2a8c01e40499a6e135c4bf82151b4625a43158ec1009218942b88cc502da16fc52e874a8093014c59880c11546259c01ec73b05561faa01bc007166228cc327888b157a00a4595803b0d822cb44b1892512861b5c4348a6f0db223a41df8655048e1d3437d4033805a2cac014803b16620ef4019803710161ffc596805309921f04396803c806f2cac5988007005200cc1de801903c2222c016803b146629ec0248b310c9e222c55e86c112861b5c43486d911d2236401b4049965a014c396835d15021f6414c87c1055626741988a2f134618a4247403d86ee051201bc6550b2d00665958b2f005a00a401d8067003220dc0588265048e2afc41a836480332cac59880070d8200a459780330356352c65a84f11aa628e46c18d8d0f721a943c78ea1005a00ec57f8f810a963d4c72783fb1dba2cb473187ff149e29a43138a7b00321ffc53d83bd00761b043ae8517158a09941238117091e13441b186590c52168c02440199a6e135c53683170b0225a421080190c5609941238ac509a2036401b8a1f1cda395c52e831f0aa233146cc80eb0ff100de7508ea91d6a00da00cc021003100ce5628976805b058c014c0331662001c591802900a61a3c3608b2b04ca2adc0a48937007a2c8c522868f135e2cc40148053099200cc132839903ba2afc55b8b2b0cba1d745778ac5005a019c1de88370132001c0338b2b005220dc1de8b230cba1d74522868f15de) (q (ReplayFast.packedGroup 6 0x3aa450f84ff12fa32d42de401f800e3714662847304ca02cc00f83b101563c7c3c78eb500e63a8438c8d35057e1ee41828a431b0636344da806f0016075421081ab1dba220c2b28f311652152c6cc8f53165e352c65a85bd12fa396445b8ea91d7a081c0e0849b0e8e22d409081551002008a039c0071b8a33142398d35057e360c6c689b51c9e395c75087190f720c145218e6300de002c0ea84211d6a06ac5968f311b3202ac78f8f5316463b7444180731a6a0b1a039caf31d5201ca011c87f0045031e75a8f3100e73af40e088b51002184412f81fe80633cc44ef88010c2205cc18d816d09da3d2c7a68f411e861d1c79a8465018d007e7988eb50062088476e801f165500c675a8b2f000e05e40ba836102fa3a846e28cc50e3211cc69a82bf0f720c14521800b03aa10847318b2d1e62366459180ab148a3c7c7a980b31b0636344da806f03562cac72783bd1cae00c40a68af31d523af40e08323003619141de881700e5008e3088022803f3a840038dc5198a1c642398d35057e1ee41828a431cc61e3c65a8151136a01bc0558b2f001607542108f1f1ea602cc1de88170c8a249c1038ea91b0603ea00dc01f003501ce79889270dce18344f981731dba200418d825f03c1006e148801b0982249c039414d9a6a0b1a039ce4f1cc62cb4594854b1b3215442ad897d1d523af40e083230c1a05cc18d816d09da3d2c40089f300e6277a018c7191a6a0afc3dc8305148636344da806f1e622ca4591865d01661e3c0f1821d02e21e2444983cd10e232d4083810901f6249c47c8ea90e223af419189f30061031e7928955039902ae0038473029a07440558b231662031c2cf8aeb16590746055800708e62c8c59880c7029a2cbc03d899502fa1f940008a450c3a24d426a414d9662031c5948152818f031c595413f87420e9c59f413d921225d41e58224818f03f40634037965e0a7c1de803682670a741bb40fd965e09941148837157e08b2063cb31165a02ac53487ff00ba015459783bd0a4a001c2398b2304ca02cc07e88a706ce0da43f283b1018e2ca40f4825d11d903f61f285250a2a03f415b843681fb29a43ff84a4818f2cb43e3896315ca10c407e81330b12041c0638291053a09fa055c0ab165504867648ecb074a0eb439040ab827a04840558505029a04840558505165e0ef4036800701660e742398265027a0ec410b83cd03c62cc44518b8907ca14945918b2d12c61ffc0e88233027e29144c581ca83a32ca40a941cb8f26030a09fc8890d8e1514225871e80e7154c039863a81f70afc6c68b291b3226d42a585bd01f504f609e8229165504f6090822102fa02ac28284f91662228c0598b2d12c61ffc5448b2b165e19141f2839d102e11fc23780bb04fe04f42238a7a8157001c090855f0aca0f9459780b30156132409f825703960d9c27b811708320f1c3708447028608b459541cb827e02ac595814d84ca0a2c55f822c827f02ac1148b2a81572cbc00383e50a4a3ad40908edd17122cc42058f311ea63a84662871908e634d415f87b916460994059878f1b8a2cb473189630ffe02ac12b8d830d4a12fc52181d50842088c45384f7151232d416381351656393c14f820d165e2cac14f8e4f198a1e3c00384731a6a099405980ab1b062cc40908b2d04ae088c65a81350ffe258c4538a8909ee3a8438c82bf0f72371425f86a5148607542108e6307ca149475a8edd0abe15945c4840b1e623d4c2a5894f00de395c0d58e6d039636640a3821b0d7208cc09f8a1f1d523af40e088b5069a18340b9831302da13b47a58a4d10fe07440a688f883973a8466287191a6a0afc3dc8d83097e1a9452181d5084232d409a854b129e01bc0d58e4f1cae3d4c59181cb1d523af40e088b5069a18340b98d4b062602fc136816c841b2ca46cd814b0876051c10d85bd1cae06ac1198a951d523af40e088b5069a18340b9831302da13b47a58a4d10fe3b2447c83750212201209fc59306ae04fc10683d5075a0ac41f685a684db18ec27685cf1301088e7508cc50e32001c2398d35057e1ee46e28d83097e1a9452181d5084236347318b2f07ca149475a81211dba157c2b28b8908163cc47a988910a2a2ca46cc89b50a6a152c037835703562cac72783bd00da395c1118e6d058e154450f897d1d52273c75e863b0382173c13640ab965e001c75a81211dba2e24598840b1e623a84662871908e634d415f87b916461e3c6e2817502f20d84524889114862ca46cc800b03aa10845958e4f042e360c1e68d8d136a01bc72b8a450356360c2a58b2d0ffe05f451f8e631ea61e545188d4b14d6190c5798ea91d7a070445a865d136e0d3442d860d196a20ac05f887f015509b645a8a4d069a184453f412182422caa111cb2f0a4a21dc11180c48243001c059826504da2cc4090826f1662001c132826d02422cbc292817502f20d8428e8b2902a509be1ef8b2902a509b6597800d106e08a44a841219d42001c6e28cc508e634d415f87190f72360c3528a4305c6363459783e50eb226d42ee84211d6a01bc0d58edd198a34d415f8d831b1a2cbc1f28759136a3a8438c87b90d4a290c0378e63165a2ca42a58d991d6a102c7988f531646393c72b8d4b0c862bcc7548ebd038222d42d4860d02e60c6c0b684ed1e96293443f85cf1d923b2c3e5863b1242) (ReplayFast.packedGroup 6 0x1bc2f387111662222c3ff89630022019c14086c31a960a443a486af078a0bf41ad8b2b1c9e396445b87b51d5221c475e8107021204341bb89f3129a0aa41a689cf0c7600c40398f1e815b2ca454e87e3028e14fc3ac83890116146405080f50886105c04d80b10a621f7c0ca407f8c1608e45948d99136a152c4f28cb50b7a25f472c88b7084a00d42f38711015a152c6c1878f196a16f44be8abd03d61d842a18eb51ea63cc47318b2d016601fc59680b30a96360c3c78cb50b7a25f455e81eb0ec2150c75a8f531e62398c2058b2b1c9e0ef4322894d139e3aac75e89f3069a18340b9831b02da13b47a58a4d1dba21fa03fcf1f06462cac72783bd102e1914493894d0c1a273c0b98eab00fd02b659485431d6a34d415f87190f721a945218e631b1a26d44f28d990b7a152c4be8e59116e00d43888e9f1d523af44f9834d1ea602b42a18d35057e1c643dc86a51486398c6c689b513ca36642de8b290a9625f472c88b7006a1c4474f8ea91d7a27cc7a98f31081618340b9831b02da13b47a58a4d1dba21fa056cf1f1dba031a055c6d71646291432e8abd16621ffc008896300ce1b0c1e2886481232b4c1c1407f86363af40ef407388fe11bc29d85351506128425b815c80e30d8406887551176237424886b10a4a0c0a02ec0b3078e043420c404f881607b200fc007003e02cc2b486fd165e09940c181f3009e04e4595404f803e001c0598b2f04ca060c2b486fd03e62cc459687ff08e62c8c522865d07ea12f40bd83df165207ac1d8896316560b5c1bf82db06c2000436f867b05260ac40118b2b077a078c05986a304962bbc02781110f4a160c1bb8493010621c2011cb2d12c61ffc2b486910d16288c18588430b0a057c30381c911fe0d1c1c284aa803f2cbc0038473164609940598b3101561974522801f1552262c3cc89d30542054c59481e900aa095c1d884270486159428184f90a0a13a406580230b3e2cb420c80ff04162b5c1e5808f0da61b54472806480472ca40f48265028e0174596873f08320f1c22d401f8046260c003801f08e62c8c5228b3100e2008c597801f00f6001c2398b23148a05f43f288e3165a20dc595407180e22bac596406591aa1bca02eca450ffe072a02ac07b1316001c2398b23148a05f43ca87e5096a18744038b2d126a135407c402d8cea1d62011c01f00462bac0038dc5198a11cc69a82bf0e321ee400f80231b061a9452184bf1dba02cc2138565166209941d88eb51e622cbc59180ab148a197478f8f531d421e3c59681d50ffe258c2108d4b0c862cac01386910d16210c2b68cb5026a084c03781ab110600b425b879302422634247871102ae060445a81f9100226ac3088f4314fd00b67318ea101563c7c00f8b2f00f63ad40118e4f000e37142398b23198a34d405984271a96190c3c78d830cba09941d881e90aca2cac65a81350426395c73682bf0e321ee43528a4300de0ef425f81d508423b740f182430a7e051c7988a451ea61fe401581bf009a19d4293884908b202440d281cf01063aa40678207007e1b6c4ff4027877a1ffc0f181e904ca02cc121853f028e291426584b515de1004293884908b2069404180ce8047007c29f81471e622cbc03d800703d211cc59180ab148a3c7c5988f5304ca02cc6628dc502fa05d40bc83610cea00a40bf8389165a148c2b282211b061ffc51f8a3309963b74535852708b23a8438c8d35057e1ee425f86a5148607542108d4b0c863ad45978b230f1e32d406c8135007e009c10987c900de1d8c3b2882b0bd21c4444188b5100218440b9831302da13b47a58927005a020c03280ac803f008c02980ab003e260c23c80071b8a331438c84731a6a0afc3dc83051486002c5918a450cba3c7c5988f531d422cbc1328eb500aa360c6c689b50bba10840388edd00de2cac3a583bd001a3aa41038837157611b41b08285010228a4161816480ab008c003847316462ca400f83b5148a2cc4597817d0d4e23545958285106e1f92011c01f1306001c2398b29164629145988265165a29a447186870d222cb453487ff16460ed4572805d0f8e258c421805502060714216401f800e008c76e855f0aca2e2400f80531e623714662871908e634d415f87b9060a290c00580ab1e3e3d4c7508b2f04ca02cc3c78eb500e60ec40ba817906c22cac727854d106e1d9c3f2842100fe360c6c689b50faa055475482071e8204fc4938459068600e40eb806a82ab287c7278b290a96366469a82bf1b1a26d472b84ff12fa32d42de414d9d7a070445a88010c22097c53e4073800e007c01185650abe091409f8ea11b8a331438c84731a6a0afc3dc83051486002c6c18d8d136a177421082211d6a3b745c48f311652152c6cc80ab1e3e3d4c3c78cb50b7a25f472c899f029a001c6e28cc508e634d415f8d831b1a26d43d680071b8a33142398d35057e360c6c689b5048a13240298b290a963664597826501661e3c3208a1f196a352c5158abb0b7a25f472c8b2b03720ef4006883712da21dc1b0846d00fe02040bb87f511fa23ec039414d9d5202bc103413f81663d043eb8459078e1062039c13f0599008e75a8ea1000e3714662871908e634d415f87b9060a290c0058d831b1a26d42ee8421003e2ca42a58d9901563c7c7a9878f1656393c2a68e570faa3b740d58883018e))) (q (ReplayFast.packedGroup 6 0x346e28cc508e6132402e8b2304ca1e3c1f2806307563b7411f823d15b23d4c0be81750492091437085270242004449280ac8243150c75a8d35057e1c643dc8d830d4a290c25f8d8d136a177473289e514ae179c6cc840b0a963cc4591865d148a054c65a80d101f63a7c3f4818e81972ca400c81e901f224e2048c54b003e150c75a8031007a15340038dc5198a11cc69a82bf0e321ee46c186a5148612fc798805d04ca02cc3c780cb1e3e32d409a894f0bba048400384731646032c5228b31003e099405980110122007c0188b310022001c6e28cc508e634d415f87190f72360c3528a43097e152c3c78cb5026a253c2ee8f1f0a863ad40f481f103e6366409c85bd1dba3a7c4be84211cb2179c4cf80af1106031c75484291c9d048673289e514ae179c088823d049209143eb8edd11061d2c3f484ce822300c42a6800708e634d43c78cc51b8a07a40f881f301f604e43f48edd1d3e040e4418ea9018d032e2a5801f0a863ad4018803d000e00345988dc5198a11cc69a82bf0e321ee46c186a5148612fc6c684c91e62017413280b30f1e0f942058edd00c608fc11e81750492091406886e1196a3a7c2938d99136a16f42ee897d084239642f3899f015e1c4445a834d0c1a05cc18d816d09da3d2c526887f1d7a3aa41938011000e2cc400f8473164609940598abd148a1b5c04881eb020601f4001810903c60d1c065410387ca001c018800d003e11cc13280b303d60b6c03e828b03c613ec0918107035203fa031c3e5007a0034264805d00a6099405982db00c60ab41458109068600e427d806b08de10fc0ed844f035e1c841d8406387ca00f400684c900ba099405982db055a0a2c27d84ef024611bc21f8107089e113407f872100c60ec40d782790dc2128415a40d18a4a0d8424840cb8a121662048cb230cba001c11f8ad902fa13140b880ad0ace06741a3828109ba1ab4355819308ce0242018c031165502fe5918555148a2cc43ff835f0dae0c2c13486f280632cb40038b310ffe007c239826501660d7c090801f000e00c42398b23027e001c2398b2301a21d8c00f80310ad22cb459887ff12c60d7c0658f310a9605f47318e4f1b8a331438c8d35057e1ee43c7888b196a05442978a4312d20fec0ea857f1292250c76e8d83026a253c03881030d8e2f142a58cc51a6a32d409a894f16462cb43ff8a3f0e320afc3dc81510a5e290c163888b1d6a3d4c519863314d6352c5a0850d159e175c382890313622824300870b1e3e17946cc8155017e089c08841039cc6007c00380310ad22cb4727854b1b8a33143c784731a6a2cc44458cb51b0604d44a78e571cda3ad41fd8719057e1ee40a8852f148607544b48071164603445dd87630ffe258c1af80cb1e6205f42bf89431dba040a09fc0b3165a15a459887ff1116258c2bf82ed0442205c5c4813f14d20974476413f965205e40be8b8904ca006454e87e30cea022c0648a7a82430ec40f18121000e078c018801f165a15a459887ff06be258c4458b8908e62c8c52286d7153a023c092807d02ae061c319814f0d450496487840c82432cb400880ad8dae01f43618157015903260a3853f0a4e212406441119d56081a081cb2d0ffe28fc4a48f53157a28cc31981530ec229ac36c8b410a1a165c56785d70e0a23644d88a091d3e3c7c2f2806f045d03460038473003e2cb459887ff06be05f459680d10d8602b2068cb2d0022024a065cb2d0f8e1f3c09240ad9646197455e8a450dae0f12049c6d700fb2c8c32e8abd0b4a01f203fcb230cba2af44c18a45037900c601880070166099400f8473164601fc0bd86fd07620f7c0f581e3165202b45728b2d0f8e2cc44458a690ffe162203fc031165a1f1c00f800708e602cc1328b2314d201fc596803114d2001c2398b2313061a1a03fc3b107be08fc0f18b2903d62b941da8093015a01fc59840ad8e4a27a203fc88b0b1100c600f80311556001c059826500fe0f7c11b8b291662096a03fc031165a001c24f84731646262c52287948063007c0038265016600c40bd83df16520ec40f186fd03d62cb42398b230cba2af459185551662004436b807d96460c2c522806680e310941ac4031800e11cc0598265003e2c8c32e8abd00620ec41ef823f03c62ca4591855503d6291459686d70616019c0088b308063001c2398b23148a007c55e865d1ea6331469a82bf05c6371438c87b9016609946c186a514860754596817d02ea05e4018828503e6006411e8ad9122609241228171098a32d43e28eb50a861b5c03e817101a222ec03888cb08020f94442407d9d3e10842f380ab092201f42048401107501f62a18eb50a961e3c09a894f057e1c643dc86a5148601bc3888f311cc60e24248851100fa3664076853b00b216f41ab897d1cb222dc7548ebd13e60d343068173063605b42768f4b149a073431d8d4b0c6900c6003801f198a11cc69a82bf05c6371438c87b90166360c3528a4303aa36347318b230f1e3ad42a1807f000e05e433a87e502fa11cc5918a45003e2af432e826503c60924122821d02e202b40038473164629140be865d03c605c4125821d048a092400f85431d6a1f9400081790cea05d455e8f53198a34d415f82e31b8a1c643dc80b31b061a9452181d51cc62cb43c7854b1226131465a83cd026a253c0388e9f0842) (q (ReplayFast.packedGroup 6 0x15427d80a304b2216c185848f138e1922057c00708e62c8c522865d03d6099405983b103c6007c596897102e209ac07840a3965e0a7c1de83cd072601341de80b311621a0c08380e701de043423f826708de0ac405d843104fe0eb40e9810480ab2cbc2928609042e1e141e687b700a901e65918a450cba2cbc292860903d60d8416d8217000202441e6805584b20c2a016cb2f02f605e4598802d000e2cb449e84731646291402a84010f29015672783fb000e05ec598807902a611cc5918a450cba3c7c1328031165e05e41b08f5302fa0ef47508d350fda02cc6c182c91cc63ad46e28759060a290c0ea8969084201547508e4f07f6371469a87ed1b060b240a98b2f0eb20c1452181d508420ef40598f311d6a08743228817062a249c42b806f1cae06ac03f86e70036352c26b4055847a2b6422e87890a220924122817115de03b4449853b06ae0f3431580cf0356041c084892711f201fa016cb29003200b402a4091965e0a4c42c83970f0a00f61e6803c80ff3cc438883230c1a05cc18d816d09da3d2c4008edd116901e600f8007166209940188b2f02f20d841de8473130a0e7410b87e5079a149400083e50f0a18240be817b165a24f4591865d148a054c24881eb04b200f43b18765146228fc3ca8a6b1046263c24789b712ea1e2c2da8a730b31014e1d4882304fe12e4148898f091e112c3c585b4807b2c8c0b885950a8a112c1a387bb12e900c60ba81f1047d007e018801f1652014c575401f800e2cc401e801f08e62c8c1da82650166014c1d881e300f2201c40488d51392169203cc00708e609940598053076201fc01e801f03c615a4591833b1306155437940539656001c239803d00fe15a40be8053164629144c189ed1469014e05780a302fa202c01880071652098c00f807f1662222c2af8569007a014c2398b23016619745228983146a153c50a8a67017e017409e8091065e0e3c08580e506ba14dc03c40bf92921d942b040af800e11cc591803d00fe15a40be86a71489028e0038473164629140188007015e098c03f8b31007a007c572847316460ed42b4817d1116014c35388d50b3a181c49883a311de244448686a710162b944c1808d142a028c39a838e815f001c2398b23148a001c239807f166200f400f8ae516460ed40be888b0ad21a9c403880911aa27242ce86071262038405183a312222434046cb230cba260c0b88a350a9e1d8c3b2813680ff2cac00f800700622cc444580b304ca00f4239800d00fe001c2398b23011a291203fc3b107be08fc0f18b2903d60fbc03f408d803e00c4003847301660994598817d02f600f459180af165207a456c888b0cba260c11a8a350a9e299c02e808c815f001c2398b23148a001c598803d003e2b942398b23076a05ec0be888b0d4e201c40488d5139217bc2ce86071262241432e898313861d4c51a854f0eca299c286407f96461554185807e8123099420c80ff079617ea046c9ed13e204f202ec05d1645018e59480190051017e5918a450cba2cc444589630ffe15fc5198a3f129229ac426880d00bb14343b183b70acd00f6595800700620034264805d00a60994059803d171215942af8091000e00f476e85691ea6157c2b2801f0a863ad4018854d1662371466284731a6a0afc38c87b91b061a9452184bf1e62017413280b30f1e152c0468f1f02a6018c65a8e6509be04d44a789e514ae179c44180af000e3b74018854d198a1c642398d35057e1ee46e284bf0d4a290c26f8e6513ca295c2f38883196a15a47a9855f0aca3cc43c781750442017c3068173062605b42768f4b100222d4388806f0fd23a7c07d807b027102be12b87d70c1a05cc189816d09da3d2c40088b50e221fa43a54091965200643f1814704c603e429f867501921f9408b873f068600e403583b102021dda02fc4c900a609940598f411e86116423280ff066a011402f846d079e0d74160408d88160f942a58007007a3b742b48f530abe159400f85431d6a00c42a68b311b8a33142398d35057e1c643dc8d830d4a290c25f84c91e62017413280b30f1e054c65a8135129e17740318e6513ca295c2f3808d04ae1b842938d9901f616f43f4897d0e2222d41a6860d02e60c4c0b684ed1e96293443f8ebd1d56292a046c01f0a8600c42a680071b8a33142398d35057e1c643dc86a5148612fc3c78cb5026a253c2ee8e6513ca295c2f3840b1dba15a47a9800d1e6205d40468d9901f616f43f4897d0e2222d41a6860d02e60c4c0b684ed1e96293443f8ebd1d56292a046c3e50992114442f808c80c72af4591865d11161ffc05f81e30ec61d941d8817d147e28cc535884d095100f600380311662007c2398b2304ca02cc065803d148a054c04880071b8a33142398d35057e1c643dc8d830d4a290c25f80b30062032c2a5878f003e2c8c01e8cb5026a253c2ee8b3102a6291455e865d1e3e150c75a800d00ba09940f581e903e207cc16d8d99027219d41e78001055a16f476e8e9f12fa108472c85e7133e02bc44181111dba054c2a58dc50022024c72781e30e820ec4754817b00c5044673281111ea605ec25d82570762121c0f1846f016201f2048c6fd047e08f456c8f5302fa244c2aa82350c261a8c4c6898f0f1a235406089650121018e7a980c6807b001c0598031019600f400f8b310a9a) (ReplayFast.packedGroup 6 0x23b435087910bbe18bc10482a10132010424583950a2a020433a4047800e11cc59180050ad22cc4596803d1a96054c32e8f1f1a6a1fb413280b300120ec46c182c903c63a84597801f0ffe014c76e8f530aca3cc47318eb51b8a0c2c37987fd004e36641828e4f14860c5426b83fb03aa363421089b500de395c5798ea9040e233402381dd085900fe597826502861764223802b109213f43be803f04fd010659783bd1126274c1e6818d073602141d785f70dca138430a824f110d00f6003847304ca02cc00483b1003e2cb40028b310ffe014c2b4803d008201341418b2f0a4a001c13280b30762078c1de801f0c121ffc2398b2312e21974522826b091e1a2c18587930bbe01dc4e3842f11260f3409988b08083001c13280b300120ec459783bd165a001459887ff0ad211cc00f897107ca149414f803d141613dc1b08865050e003c0a1862f0f161efc1ee843103ce111c015804080a72cc430f8576808311fc3be803f81060e4a01ecb2f0a4a18245918b2d042e22241e687b70046224c4db86f2804722943014009965a001c0028b310ffe15a42398b2302fa006c6c18175165e05e41b08005044205f41de801f165a2cc43ff85650ad202cc0118985073a0a7c03680090fca1b1436186c7000209f43c586210b760aec40b8535007e11fc0698a7b02160434250836b05fe027c54980408013001c0ba8b2f02f20d840be83bd003e11cc59180b3130a0e7410b8525053e01b43f283cd1112000400487630eca205c12c86090ffe25c4519863314d6263c4db8053006a1664539890080132cbc1de86090011008e00384731a6a1fb41648005044205f459783bd1d422cb459887ff1dba15a47a9855f0aca3cc459180b31cc63ad400f8dc51e3e054c3198a7b131e26346a5878b10e615dc42180350b760aec40b8e4f007e0c5426b89ff07f6034c3528d8d08b2290c29381d51b3226d4210806f1cae2bd4103401b880218ca004cb230cba291400d4005800e11cc59182650166007c5968971000a0024002800708e602cc1328b2d00460ec411f81e303d62cc4008809280132ca400c81e9084e182c0fe81470a7e1f9456c8a9d0fc6092453c800107fa023c07380f301ee142c13381251662002404e80a10a3211bc1e080f5013612dc0d987210772037c13f80390079002659687ff0a1625c41c482eb125a24ac43986310c5e252449a865100120bc40e3403d86aa01aa01ac78b151900b6495889e804700145968b3100221ffc445800702fa007c30480b304ca11cc59189710cba291436b803d000e11cc69a800501660994591831505c637146c187ed05921a9452181d5166205ec7a981790a8600c47318eb5003e07ac0f9821d10ae279403885e7004601540038dc5003e11cc69a8265006200140bd817916620c5442b85431d6a0b8c6c187ed05921a9452181d51cc6279403885e70816150c75a8d831a6a1fb41648b23062a1a945218e63016607ac0f9821d03d236640118e9f00de1c4455e876102a63d4c2a58f31005a142408380590069015678f85431d6a360c69a87ed05922c8c18a86a514863a7c037871106462af43b081531e62015469a87ed05920c543528a4300de1c441918509020e1e1c30681731dba07ba02ac2f51c9e179472b8e6d143e3aa476e80c6807b08f456c8249048a244c26280ad012605c41e6819d0f6a272414088710b760a4439e8107021e0424086863706ee1c2433585210562143c1f28072806b34d43f682c9062a1a94521806f0e22352c26b855112fa036c7548ebd13e60d343068173063605b42768f4b149a3b7443f402d88163a7c55e81eb0ec2054c2a18f311cc63ad417a8e4f0bca395c7368a1f1d523af44f9834d0c1a05cc18d816d09da3d2c5268edd10fd008e6c187ed05920c543528a431cc6279433a8abd0ec2054c5968f530a863cc475a83bd06c21914727894d0f0e395c7368a1f006a1c440118f1f064618340b9831b02da13b47a588011dba22d2011c7ff111614943c2852111861682002c007000a3b7416b8f5304ca00b411f8b3101660f7c594805502a63c7c75084731a6a1fb46c182c9060a066c6e28a43065a07542108d991a96393c69a8b231cc62cb475a8dc5062a135c42b806f1cae06ac579810280370e5c01e8394800b015478f801f000e0994059802d07be2ca4304823f166207cc0f583b103c62cbc6c1803108e634d45918dc506c20b6c33a800105260c5442b80050d221a2c185878b108620643018169128a122c398801b1ea610cc158802280372cbc14983bd073634d46a584d71d6a3a843f682c9060a066c521832d03aa1084731806f03562ca40a9854b1b3201e45918a450cba2ca43048b2f077a2cb44b8801b020e0ebc06b840d007e1b6c140401b9d6a3a8469a87ed05920c140cd8a43065a0754210806f03562ca40a98b230a96366479880590f0e154403f897d12aa396400d40799aba15444be80db1d523af40e083231dba031a002c00708e6099411f8b31165a00c4597836103d602cc1d883df16520b6c0f986751646291432e801f0c12078c1de87fd15de05c4048848b06da12ac1e68347019e00140758b0306ed0156597852507ca001c132802d047e2cc40f580b307be2ca41d8824903c62cb449e803108e62c8c00f89710cba01e414182d7009a02bc345842d1086)))) (q (q (ReplayFast.packedGroup 6 0xfcc445840b1712001429080571d3e0f4c02cc5431d6a393c1fd84f11a6a0c543dc830514861d9c21085e7164600b46c18d8d136a014c348868b01ba22fc460889280af2cac445804f11860a1c46a85a080ab2c8c00f800b00922cc41f9802d000a259c595800d0c120f942af8565171213240ba8221046201541e0852700520ac408988ef0a120cd4383870d00ae068c0bf4055800e007c0028b310092002c2b48b2b02ea013c74f817d09e234d418a87b907e600b472783fb0a86102c75a8dc5060a290c3b384210bce014c4da8d831b19014e72785431dba3d4c7988eb50faa1c4445a834d0c1a05cc02f83130e9627bc0b6404f801a222c29283bd053e04e41b0808111120e7c48a8520809b1824576879f056205242224049800a03f45954041965e20dc116400b803e2cc44b38005000e0104024888b00162ca413080f9006208fc0b58a870fc61f942028b23011e0a1402d823915b201340208007000a002c59480f904c200c42028239150e08fc3f2805b011e1f8c29f81470092007c598896709920f9428f895b07820dcc00182b111de0f6c548890f07021f7c263404d957a0d3c522803300860134200883b0be21d144e8404d957a2c8c52280330712255c4c588d100f9010e55e88ef0e720ac441d84011239002e00380410016099411f4033931a0bea005c0491662007c445804112ce05f40b18b7d009a058c5918b7d02ea0124598801f07e6222c0208967000a13241f2800b01f214fc1e0840506e60ac456c8aed08621c1c386851b0b32194446088d50b41002e05980490a863ad400f8b310082001c0ba817902f600cc74f8dc502c634d43f6804315b6360c164830514860f9440e8315001636344da85dd0842179c76e840b16463d4c5be817d1e622b6472787d50e2222d41a6860d02e60c6c0b684ed1e96293443f8ebd1d5202ac3a5404d81662c8c522865d157a1824003823915b2184c48984c5131a263c53188c111a6241c0db89ca8087007c5988041009202cc003817d02c62df444585211582259c39c8b2304722b645918abd1226197452280671182231c0ce86c30086275a019c3e507e600cc068889f0c4620241264049800e01040248265047d012600f8b2f008200140be816302ea2df4591865d148a2cac41b83bd0272101415c804515b22bbc07380d6808f23bc2968204808301045954043931a298a020c00708e607c40f9800502722cbc0f4801f166207ac006846d16520fcc15680010cea0f3c4b384c916460c2c02080b5008e13ec21f8149126e23540604041964607c40f9800502722cbc0f581e916520104598801f07e611b4000830b001a0ab433a83cf12ce132402184fb087e052449b878b11aa0302021c001051619a41508042808f259c5228abd051619a415086530181010e55e8b2907e6222c304896716460c2c522865d0ec2217432989cb131e1af40ce803503c6010c140404183e607c459880050082222c597813916550106595800702c62c8c598817b03d22ca40a98edd1b0634d43f682c9060a152c6cc819f1b8a290c196800503e61f9415681790cea3d4c10e822b02fa07c40f584c91e623ad400f854d079e04e45978e9f0a860c5442b85dd0842179c7278e570faa1c4445a834d008e13ec21f81af1a96357426b855112fa13fc50f8040808f2af41f9865d148a054c000860912ce0a2c3348f1f0542031c329885d13963aa4247898f0d7a0c9c31185bb006a0d1c3da871b057501067548ebd13660102021c8df009100160028b2a80833cc430880c702e63c7c027831a807b1ffc5918a3f0036222c32e8a4514f628cc05f83c114d60ac402e89068067222c3aa88c30a41009e0f48261165e08fc018817906c2261445540198ffe21ba004c6bf05de158a002c01f000a046c003847316462cb45988009165207a444b87ff165a29a408d83d10c5e23b42bb843c8013087c1da8842800b001c2398b23003e2cb4002856916621ffc0298009124a188c01e400980122ca4003800517122a74045801f01e609943f18019165a15942b4847316462cbc0138b2f077a2cc42b4826502fa05d40bc87e500661ffc00d853f028e29ec0dd80c9014a010a013c00704ca02cc1d88147003e2cc43ff805308e62c8c32e8a45004e0b84348848f0f2500f636b801186162a6a004cb2d000e2cc42398265016600244928011007a001c0028b31003e2cb400489250c461ffc029856908e62c8c0be8a9a807b0ec40f180ac8013007c5968005000e2cc43ff80531dba15a47a9855f0aca3cc42398d350fda2c8c13280b312e2398c75a8dc5165e3a8400483bd0762360c164803d1e3e29140a98d4b0082282c273850109ee2194311831509ae123c3528d8d097e18cc379879314861a2c3df81d50bbe10c47278421054200fc1b0804d0ff236644da806f1cae2bcc75482071e823d0c22c89bd11620f344494041800e11cc59180050ad22cc4596803d148a197413280b300120ec400f86090ffe014c4b8804705060134247842d0c661bcc47686a10d1622843df87b714d605bc3c885df0afe10c456786310c5a18bc15082090132010455c82550e2611ac49d4047800e0014598803d02a611cc5918a450cba0994059800907622cbc1de801f0c122cb43ff80530ad225c4023812b023a22843df87b7131a05bc2bf843104a2) (q (ReplayFast.packedGroup 6 0xa143b3803d00360cd42478e651016194c24c89690072295c74f85e70c56220c38888b510021844475892701923d2c2818a7c807f39947278f311d6a0c14521896914ae179c441862b0e2222d4400861102e60c4c0b684ed1e96097c2318ae71d7900e61508b2b09920ef409c88c90fa60ae448289070f360ac40b0402f80162e2401c8b2904c200bc00280f9165e1324595800d077a030c2808200805f05e40ba80050072018a00dc17d164629144b3879500362a6c4c780c90c46242c1df802e807300e40028aeb165e00e400280f900f61f9201cc0b3166200fc45388a1114a001c0058569005a054c7508b2f1a6a1fb45918a450cba3c7c76e8f531e62001475a8dc51656393c006854d077a0fec02a80390ffe202456488d51cca123c4e480810656352c2f1816511f6108450684650b5a255440885e70f72220c1828a4312d218ac38888b5100218440b9831302da13b412f8ebd1d521d2c4da8d831b1900e6003804d04ae2cac598803f11422c8c0058569114a0c2c597855f0aca001400f8a9b00a6188c2da87d713fe0cfc0258039023201ac06c81dd0ff901567a080539656393c1fd80050a9a001c598800b0ad200b40a9854b1d4234d43f68f1f1dba3d4c2af85651e62371418a87b9060a290c3b384211b06014c6a584d680a736647508b2f1d6a36344da8e570faa06ac10388831d52183450f817309fe0c4c4be816d0aa213b46ae8877043101365978005165620dc3f2808100162e2415c8221077a007c07380d4807f02cc00f8b3112ce002c003804f005a18245978b23148a157c2b28b89000a13240298257165600341de8837009a094402a8057100e272402c82850c3e17b40b4867508da050c2bc8849087e0254158843100b600fc1de846108b6029c1a083a5022a09941f08325157500fe512800700162c8c00f8b3112ce00b45228609165e2cac1de804d00ae00145c485650abe013c0298257001a015402c861f100e27240b484c904a20a1433a883708da050c21f82b1086219740b2857d09ce0a8401f405b86ee21c202cc8070ffe202c1de8b23148a1974564848f06160ae4040836910e20594030845b08ca038c199405780aa0134571800700a6095c00f8b3112ce002c2b4804f0c1234d43f6802d1646291432e855f0aca00146e2856d0afe187c2478315146e1bcc6a587b909ae0c1452180571d422cac72783fb0ece1084598801f000e002c4b3856d0c3e15a4027802d091e2a6c34587910de62914128825702a6197478f8edd1ea6157c2b2800509923cc475a8dc511ee163c150805907fe050c21f88490b5a25fc4da805b0652099455b405b8faa1d2c0d58ea91106053202ccb2f106e0ef4006846d06c202040b2839b074a116a02bc907109a06b44e6857d1572116c50382a30aba18e41398a7080ab01345718acf04a200145978b2b106e0ef4003800d1c9e007c5988967001615a40278609164600b478f84c91b8a015402b82850cea01642364057900e27243ff8a450cba2b2424788d5061602041b4832b146a059435e821100ae284202acf4107f615344b38569009e054c304854b1d4234d43f68b23148a3b747a98f311d6a15b430f848f15360c5451b86f31a961a2c3dc84d70f220c1452187670842016c75083fb0ece10847a08d991dba15a47a98f3111ee163c15080670d6e1d242d6844b00a9019e4bf89b51cae1f541038ea9064e1d046c1855080b73b2c48385e7109a220c732820e80b3050c22340578aba186453a405585560b32026cb2b000e014c12b801f1662259c0058569009e2cbc0168b23148a19742af8565171200142908ac115da013402a87ff100e064413287cd04820b7413982df03c61eac02b811f14c6082405e8639144a2ae44e640579646291432e830b001101565768ac10a42259c0278a450cba13242b6857f0c3e08242478a9b0de61a2c0d68253139a15f402b8ab9140e0152026cb31003e2bb41588521000a20dc1de800d12ce002c2b4804f005a291432e84c9088a01340a481430eda1dd42368361050a0204247816500b2201c46a830b139222b202cca450afe28dc3798211035a09544e640578c122cbc290879f009a2a2c0a482f708b619b41d284db124604bc4d38265005501563b687751681014e00f800b165e2e24002817504422cac09c82b90102039c19a404f8c46191a016c00b0abe15945c4801f1662259c00284c907ca00b45948261028e14fc1e08527150e147c0478053000a00b4594826100162e2426483e5009e030a029c04b02260ac4594888b120e2cac48a8145007201ac0eb86e107720f8418e8698809f08a4595402d800e11cc0164049965602d405b840508fa0f3c14a8aa4805b2cc400f804907e6259c002802d01f2013c05a840513760302027c0491662222c00f896707ca0014264802d07820ac42188915000e002c2af85650a4e044c227814704c2015459582570dc20d041dc83e1064a2ada016c0b3000e002c2b4801f1662259c0248dc500aa0fcc44583e517120014264805b04a200b44b38b2b111618241f284c9009e015c0a18ab4805b3a7c1e985431d6a393c1fd84f11a6a0c543dc830514861d9c21085e7164600b4304840b00b2360c4838d8d056226d4224805308aa2f0c18581b5035a2af41a789d680b7001c0058569003e2cc40248dc500aa) (ReplayFast.packedGroup 6 0x22f44b94011965600ec005400f84fa1944185843d0a9e27d405f8a6700b9000e00384730005002e253804880072ca40008009003e2c8c59883b512ce222c01483f3009e09f2000c00708e6000c1308005165e2cac006800106ce0da41b087e5157d000600181e904c2008c0058ea1001200140038b2f16622c8c00181e9112e2cac72783fb003239942a685e308420ef44c18a451a963b740008f1f0cba11e40118f531a6a3ad46e288a511462284185806514521bcc143880b002e290c4b4862b0356220c0088b2f16560ef478f8b23148a260c00784791ea6280416180390c1a3b240ec40119d961c4445a81c302e60c4c0b684ed1e962004161813901020592005c00b011e2a1a005c01f000a001c598800304c207a4011800b112e2c8c0048423000200444058013056e201c18589670d161e2c485801500360074028401b800a007c0048007165e2cc4591800303d2225c0058b2b004609840008011100e202c009830b050a108c15b89670d161e2c485801508da157c00d829900a1006e0a08a59165e2cac1de8069003619dc03a812d04fe04c440f84b1004d005e3f680171b060b2200bcd9b002d009e07484ae802b2cbc59583bd052601a43e9801b051e0abc13f857b0276094400a401b965e13d42728397075209fc09d8015812e2962009cb23148a260c0098a348023260c4b3863311da15b4345878b13da0eca005c01f000a00240038b2f1662000c0f488970002098411f803102f20d84008811f16462914019898315922cac59783bd0012001c0f48261047e05e459180150015005e470864d158d004e5978b2b077a2c8c522898312ce108c009800f8afa0a843e9800e8027276c4a04011965e05f459583bd16462914019880b1306187434388d510860a1430287e508460a4c3e9800f13b627742bd400f9646291432e8983165e274c0b2848b01060e5c1d48a47007100060038003000a2c8c0048a450046007c0138b2b00020a1c0204001965e2cc40f4889716560a7c1de800d0abe1594522826112ce0044094811d000222844038a2702de2a6c1168033016a26a40098141001e095c00b8ab1006e107c17f80cd042e00bc27b877b084500465978b2b053e0ef40068a45130607a459889670f1601941428605114a226c211856d1016006c3e98083128e0044128862106ce0d841ba87e5042a19dc13f841b083e1fc414d4011965e020c006828511360a7c0f48b310af60044158802d06ce0d841ba82150cee106c50940278012260c00381e9112e0984598823f02fa00cc30e8807165600d401340399646291448f8919011a112a016c00d11362cbc14f83bd073a161c1d4802c806b24d426a4023800a001c598801f00122c8c1da80290f162b94304800303d2225c4b389830cba29140328285114a1b142bd8ac10a4205a4485856d077e0824405801b13ce15f44e987ab1572062200dcb2b165e0a7c3e9802e80070014598801f00122c8c59483b500521e2c00d856916562b9430489830cba29140328285114a1b1401185ed0af62b04290816901c20a04001802f13ee279c2cd86eb13a500be59783bd0a4a0a7c10b829d07260d9c1d7802d842a09fa014c8a10fb50046597829f001a2cc40ba879506c208b440588d507e2004200dc0b3165600245918b29076a2b9400f8609000e2cc44c1865d148a00a4522865d0012260c002800d16520ed4572801f0c122cbc59881eb03e207cc16d80e1079e0d840008293005a235418580350de61e5400d8a150806123401782af11be25d40f1844b02ce122c1cb4029847200a40f1817b02fa1e5430e8171100e2354421878b139217b4560880e806705ec0be86a6805f2ca457286090d0a1a7434087bd0afa07d44ba401b965e0a5c1e7801b061600b6011857b128a13ac1574029800e099411f401b859e2cbc1498001077a18241ce821707e20f34157802312ea00d42254011855e15ea005c65d02f605d43f2868706c202044f081648013001c23980b3000e0014005802f165600340168abd1646291432e8b890992006c0148b2904c2051c29f82410fc629e40f18009050a17bc33a8159092e149c06487450162204a004c00700162e240148b2904c22a1c047801b0482078c5988569003e259c0168b23005e19745228abd0066222c02780110ffe0014185848f0012010c3fe8a350b6609d430b8afa8023030430f80108053006c69a87ed000e002c2b4801f005e0c543dc8b3112ce2cac72783fb000a1534445804f005a2c8c32e8a45157a00cc2a18f1f1dba3d4c6e2815307e62724185827d1536123c4568d4b00be0a1c40586530932052426b8e650bc600a400f860900162cc44b3888b1712001446e8913007100a674f8aeb007d006e003800b0ad2007c5988967005e2cac72783fb000a15340068d35062a222c027802d157a150c3f68b23148a197478f8edd1ea62e242648f311d6a37140be817516fa088400d8007001608840ba817d1a6a1fb42b4801f005e0c543dc8b3112ce2cac72783fb000a1534006888b009e00b4591865d148a2af401985431e3e3b747a98b8909923714304815307e6272402f827d1536123c4568d4b1cca202c32984990292135c2f180391d3e00fc29f80290e2a1c3c4778739008e0ac428084450df2029a00dcb2911c22a1c3f181470052290c0478089008a))) (q (ReplayFast.packedGroup 5 0x2659a888f0c661dfc50e830a8007000c5954005966a005c00c4003965e001c00d800f1646000459a80110006120c242847707ee1bdc41c4003803a2cc40028b23148a003c2008b2d0ffe1e5400d826100022cd43638003003202dc0124005964629140078401000e2cb43ff87950036051c13087930056352c76e8001166a2aa478f88951cc63cc469a87ed1b8a3d4c25a80190d221a2c0f583d712de155c53c89331b06249c18a84d700420b24352814b0012178c52189e500e1000e0008b3515522c8c32e8799148a003c20081f713a6001c13086c70bf213340d88707000a12d40bd848300050016002830a803b2cb4591800f07c6100459887ff11da079c1f383e9080a2cbc1de8001166a006c0a3826105d60054451801312c609445548a450812101c04386330aae1e540f586d50da61ec43488157005607ec53c85df011e1fec21780a9019a0a72004cd9b1b06052c004401b80022ca40078401002a2cc200cc6330d222cd455486330d16176a007c001001e002c598400f80022cd400788a31661003e0008b3515522c8c4c58a45001e1fcc33f85f904a207ac36a86d3165209840a3820314f22cc446a8793109224ca001ca450476000c0fc81850615000e001823a802f1b543794015966a2b6c009c013166900263528a431d4201bc5978e6316563ad40d581a111063aa430680db032e0c4c0c584ed1e96200445a87111d923b2c3e583a912360314004401391461fca008c2a1053e19745548798801f05f40bd8b2300022cd4598898b010e235c319400b966a228c4ca84a28013162c2e14005830a1662001c1e3048e0662000c007000211cc5914001800e000c59881e9112e00240058001100e265c4f688ec8003002c003801f0002000c598888b001217fc4b38261000a003c08f861f0c0a17bc4598a63121a252445f88c3117a02e40098471024e0042009ca45159a2b7c4c1865d13ae056c4fd82e7081e0e442b580130c6d003e004800b15ca007c0018b310002222c0f48261002a007c00380031662259c000888b03d2225c027827d050e00241308005001e11c405a801108fa22fc45e80b8801f003c52240158846023c5434013834e125a005c01f1662259c000888b009e0024005812b0252201c4cb87c3086a004c06e400b803e000c0f482610016023c3048a868017007c59889670002222c004842311de002c08f8a63117e22f40048a45130619744f389d6801700040038b2b00062cc4445801f0012108c4b3804f04c2001413e8287002a00ec23880b508fa22fc45e800b0171005600f800700062cc44b38001111607a444b804f0012108c0078a448027) (q (ReplayFast.packedGroup 3 0x2cc3d84003800600040058b308007000459a8aa9001e10042898001166a000c36a86d311aa2cc2001c00916460014522800f0802001c3ca814704c2000459a8aa90cba274c00184c90a2607ac363800d11521fcc2ab896f005629e40b082ab0ff5003620081eb0daa08fc24186f28013000459a8aa9001e100459486c70a2500165958003001e00140a3800108022cc40098b3504c200340f240059662003c2008001002a2ca2001c00f08022c8c0008b35000e2cb400d800315562cc43ff83bb0166001459a8aab08022b2c0a38b31165a1ffc1f18ba111da079c22082b10011001642e8a450f2e1e54002848309a5) (ReplayFast.packedGroup 0 0x5938b21164a000459a898b1552000c12381630a26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000801000000040001000000000000080044000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000801000000040001000000000000080044000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000801000000040001000000000000080044000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 86, 90, 103, 156, 174, 204, 215, 229, 235, 250] 0x400082000801000000040001000000000000080044000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)

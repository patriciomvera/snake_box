import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x124898)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf37c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf625e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12689c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10ea1b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1298a2)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x122814)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e00260)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xdbdb024a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x103145) (leaf 0xbcd722e2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ba36c668cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe65c5388)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xecdd2254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123896)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x106e06262)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444680d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf25dd256)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x128820)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c4f897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12e8ac)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe75c738c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x102dfe260)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2ec568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc658523e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5d64234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d53a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5582f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10960b264)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd85a9248)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c124e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x120810)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f725e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf95eb25a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe9dcc252)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x131832)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d2394718c5)) (.fork (leaf 0x15e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf55e3258)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220430841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x106151) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb4d62234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeddd4254)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd4da2246)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc5588f) (leaf 0x154878))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x126645274))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe5dc4250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1005f93f0)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394568a5)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe05b924c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xc357f2fc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04406)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf75e725a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1035ff260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1722dc5a8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc758723e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f8ae)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb6d66234)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b826)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239454869)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x104159) (leaf 0xd7da8248)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf0dda256)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdedb624c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc157b2f4)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x79072)) (.fork (leaf 0x16e2bc53827) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c48821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe95cb252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10e195) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x122894)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b44682d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e003fe)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10615f) (leaf 0xdbdb035e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce38c51863)) (.fork (leaf 0x13e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf4de2258)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x101dfc260)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e43b869) (leaf 0x13583a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c578a7)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb4561234)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xed5d3254)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x107607262)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e639471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba56d236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12c828)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1288a0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee35c5b897)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb836e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc357f23c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xfadee25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdcdb2362)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12d8aa)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc8250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b44682d) (leaf 0x151872))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe3fa)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec578ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc6d8623e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1662ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd5da4346)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x10960b414)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe45c1380)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12e82c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xea5cd252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b1360)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c7250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcd593242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1025fd3f8)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc568ab)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12789e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11f88e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb5563234)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x108e0a264)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xdb5af24a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x102145) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1a233c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe65c5250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45588d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10114b) (leaf 0xc3d802fe)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12a8a4)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12681c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc05792f0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129822)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11b806)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x124818)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379420f8de688031de4527877687f320944d743ef9bea095c6fb43ed90921d641f343eb8f4e24243bd43b38eb20eca0dcc1b9132d0f9e434883687bf1e943d389ae87af068c111435986b227f41ad41d983b2088a1e9c14707b606ea1e8c797149e1e521cdc9910dbe0e6a1a3c34713350ece3ec885f10790ec63f1821e8757095c21d43a58802268a1cdc991109214a21c9c22306c61cc43ce4391932e051c1ed829c839720140e5880a871b051c1b9438b8e7620121b7c36f0e190de649183758366265a1b7c6b106d71abc1b143678f32292c3ce43638f521e8c11143618a5a26421a9c33108560ff21a8c81306a10d1e1a387ef06a3205c111434f8a6226421a6c42b085a1a321a5c0f901f608821a3c99b0fd6073c3f7434585b20b5c10842b98f920ae21a1ce171c4d0a861508c7e86830a8463e4325854231ea18fc2a118f10c761508c7684cf099c5cb431b84ce2e5218cc26717250c5e1338b90862b099c5c7427384e62e22189c273170d0c461398b84861f09cc5c1430b84e62e0213bc27716d50c0e13b8b68860309dc5b342fd84ee2d9217bc27716c50bc60058b5a85370a6c58442e185362c1a16fc29b16090b7614d8b0284eb09d4574427d84fa2b6216dc27d15ad09fe13f8aca84e309fc564426d957609b41388aac858f09b4554428d93120a32161c83514a620e215dc7d90573217c41942b18abe0a962b089ae85471c9c472875481df03bc4c942a198e6000463a429f8d2a1a5c34c869b04461efc3e189ae853b06bc4cb414b931a05240a5428180f201c213dcae115c6021e26f8087133509de5af823516c109ce5be8b7f0293265c0a485a5133d09be5b689e116dd099e5c58247171909965a58b49163e2764590400b961a002c148829b168a099457c8b091632002c14d8275168a09945a38b2d165e2c7c5908b15160e0a7457b4265966e2cd457789d515e1002e14f82a105362c2c1488afd05022bb413e8adf04f6099c137827304ee09940058e251c4629ba005c00b14f909961328a8a84ef09dc54a427384e62a8a137c26f1565099e1338ac284f709ec56842a1961a2c7214fc29b052209d45988b33163e2c845868b1916122bec14ecae915c2273c571426d84da2a5c1138a9884db09b454d429b95fe08f4580429184ea0a04575427585220a6c13a827104da2af455f8ab715562ab45538a9b023e2a6214dc27f15990a4613e8ada85030a0413f827b159d0a0613e8adc84ff2b140018ac684fb2b4c1178ad484f7099c13a8ac084cf09bc1338ab084df09cc1378aa084e709dc1398a9284ef09dc13d8e231c4229b213dc00b14f509de1328a8884eb099c1388aae84cf09bc1338a9e84df09cc1378a9084e709cc13a8e211c3e29aa13ac00b14f109ce1328a8684e3099c1368a9c84cf09bc1338a8e84df09bc1388e1f1c3a29a2138c00b14ed09be1328a8484db099c546826d04de386c70c8a6484df002c539426d84ca2a02133c26704da387470d8a6684db002c53a4267950609964c68a7e8017262453840098012285c00542638012285400542578012284c005425580122844005424b8012281c0054007801227ec0054005800a26fc0034247800a26f4003423d800a26ec0034003800a26e40034001800226dc0014235800226d4001422f800226cc0014227800226c40014223931e262c4d54221931a26244d4421f9316263c4d34211931226344d241ff8016261c00441fb8016261400441f78016260c00441f592fe002a0f8c92d001507b6495800a83bb21e400541d98ea6001a0ebc751000d074e3a7800683a31d3400341cf8e96001a0e6c749000d072e3a2800683931d0c00341c78e0e002a0d6c5b3000d06ae2d58006835315dc00141a58a1a001a0d1c50b000d06862848006830f141400341778a06001a0b1c501000d058627f800682bf13f4003415d89f6001a0adc4c90005056625f800682af12ec00341558972001a0a9c4b7000d054625a8006829f12cc003413b8962001a09cc4af000d04de23b8002826b11d4001413388e6000a090c4710005047e23780028237001c23680048233001c2358004822f001c2348004822b001c233800481ef001c232800481d3001c231800481cf000c22d800081c7000c22c800081c3000c22b800081b7113400440d988720022064c4370011031e21a8008818b10cc00440c3863a002205fc31b001102f618b800881770c5400440b9854a001205bc2a3000902d6150800481670a7c00240b1853a0012054c2810001029e13f8000814b09f400040a384f60002050c2770011027e1398008813b09c4004409b82c6001204cc1610009025e0af8004812b0574002409382b60012048c1590009023e0aa800480df054c002406d82a20012034c1190001019e054800480cb0294002406381460012030c0a10009017e04f800480bb0274002405b81360012023c0990009011604b8004807b01b4000403980d2001201ac067000900ce03280048063018c002402f80c20012016c05f000900ae02e8004805300cc0004027805e0002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x268a1fec3fd1345101e20389a286e70dcc4cf45b5800e1c32173c2e7133516ce00087168b6322bc4ce45af91aa267a2d6c8dd133d16ae46b899e8b53095c4b645a7800a1d522d2c8d3133d111e46d899e84c7098c22340d181a22642294c5291321168e29589908b431b344cc459d8d9226622cdc7f113350a0e00082828b2f092c43e435586aa26722cac23502390b96172899a85d30ba44cd42eb85d6266a177c2ef1335164612385ba8b1f08bc03840cb8196264206ac0d5132103360668990819f033c4c840d381a6264201bc227006d06d60da899686bb0d744ce435786ae26721adc35b13390df61be899e86f70dec4cf41b18362265a2c3c00300d50efe1df89a087730ee44d043bd877a26821ddc3bb134115f611a857c84f3001c13c43c1878226822c1c8b1133915ee459899c8af322d44ce457784c625f2004c009130115d649b89a28ae722ac4ce456f9276268a2b5c939134503b6076899281d703ac4c943ff87fe268a2a3c5471325132e11784ca8a97152c4c945438a86264a2a4c5491325158636889988a8b15144c943018d96266216fc6c7133109fe18082df16a62d545a58b4904ca158416f8b5304ca2d245a58b550aae2cdc59d8b25161a09fa2b0c99102022cd459d8b25161a09fa16fc2df0ac215ac16f8b0d04fe2c9c58782dd0a0609ec16d82710a360b1c55289c3154d15ae16f8b21164a2c3413f4561963e2c94586827e8abf34cc1f28d348a7b0a9c15482108a77265c0b98141053910be4c8848b085d14764198a5110710f4e4d083bf077a25e428e432b932e04f40de81b880730cac108402d807200b41e940f181e2264a28dc51b1571102e2058dea8a6f102c6f442df85be2d0213dc27b15c9140e2818af28a6b307434e8c1e8a6734cc40c8d348a6330743518c1e8a5f218c4c9452d98b209ac62b4527985630744fc8c1e8a43338c3d58ce48a3f264406689d7019514763b2883287bb248c1ee899e894f051c1bd405980b2129c4c941b7836e265a23cc26b0de2265c4c983e900ae0a7221bc143132d0f0e1f1816907850dde241877884d726641bb826b132d0dde37f899285e313d42a142d1886e268a148c2f91032266a13bc377133d09d6113847884e7166434b868a84df338c1688ce484cf20dc52b8832801709bc28e826704e609f45bd827700162c3413a8b1505e20994594400b85e209941488b2d1686002c5ae451d82e22e92137cbb9176e14741378ba88a3b09f45bb831306360c0e0b88ba284fb0c0c28e82df168609f41488b2e8a3b2d6416f8b3f166a2cdc5ab8b4b13b62d2216fc27d16562c3413fc26d162109f61368275162d09b616f851d0a3e09f413f851b04d9147e13d8ae68a3b140c57a451b8a36264c55a84a7156d146e55a8059156d1456632800718cd144664f80051941143e6568765195d14366b188651ac1106e20d899d1b8a243c6e1441b9b860f346e2440b8816379c20d8de4881726742058de7082e3792205c40b13450b8670382631c110a6e70780091c210a4613a8b1b0536140c1488af884eb0b84286827b04e914362818af684f72b8413d8991010a2b8a0b8cb99173605c44d0450b99221cfc6494509810201f44cd884513210ec61d8821f0ec220ca283c13f037a06da282c9970382012c1ba450395de13e457841b396922d2c2b8856b044506be3af884909021de2037c997035e01bc0d945018916212420044ff847a088227ec329050e0d7a27dc4171262101a27bc6990d2e0d8a271c7b5135d13863ca879f0936137c11187af135d137e3d687b3044511fe23f847889b336a41c78daa8993131435883de898f1fa44cd44c58d661adc1b14417882e130e20d899c8807100c4d144c18b8e266220dc9450836268a25fc9930a8a057c0f0c5510445077e0ef81e1042112f639e880e897714bc4c844b982d212de09481bd0335016602c8996896b26741e5832906a90e161c28387044112ce19f833d042112c61e383cf135912be3de87c70445057e4c9854502be150a256c7eb133512ae456899c83b3203c0ec8804895308cc11044a581060332251c56d0ade26ba24fc8e711c6238447282230ace12762b489ae893336a44748daa879b0f344d0435982560d62155c2ab077912564d083bf14020ee2249c9750fca20ca248c6430c7e26ba1d8c7e50761123632b865509131d7410f440b9bca379c205894713350f96414882304450de64cb837907ca11de4f281b488eb1aa44d7447397aa2faa238cc1d046e307a237c4e90d1903ce079899288db268419883d908bd11ae4d0833108d30f6c22f4467901e28ac406444190921102232c9970372279c1ba446391ae292c46d44618b0615f21dbc9a1076e28241dd445f876e268212acdd304aa3752224c849089107660b181d888bb0c9c203445b8eb220ea22ccda91b5623cc47a822288af097c07a445581ea264a229c2230e4a1fca228cd071a35113e6b6824b1add10ee6f8843a889b2814202444b864e0ffa224c759107629741f34445933225d4366444192ea1d6441b43ef87de37ea21dc3ef1bf10bb6176899a87db11041f6443991c623844d74437880e27d41fe443591b2267a217c9910dbe14aa145c28b085d10ce3c787870ef510be396899c885b10640f1840285db0bac4fe82ec883f265c1f18374881f36a41c48daa8817) (ReplayFast.packedGroup 6 0x1cc440781d30f3d1ace1b182230e621e7a358c7270ef91abe6c786a99b4236c2351c29104411a762e4850d07de14dc181843b06350e061c089ac8cf71a64111467997fa30421ebc99309ea202c0e583d70a8d19de20684068ceb1a6434644db89b61fd225dc69909da1a320acc991090a1dec3328159144612ea23ec4d1099506b625581ad0af1114e23e827482af1ca43bc81570f010d1e4cd834706a2136c2294673890a154425d466f93420f2c24a46699326153c27585468ccf10641ff43c387960f0a256c99b0e52253c25644c3891624343bc44218842130a332c15902ae168a331c99d0c32189210cc219043a0a72330c6d90c661b4a32fc3dd07c61e5232ec58b120615ca323c5990d1d190e0cb89df033916f60b4846882270d8c35285bc8223044c08889ac8c830b7c51c85a08c7f13a42a7854c8c7b120413a463782da084231ac6ed0dfa10e20afc15f0a8a056430c446388c6267a319c5c50b86087a318c48304e9129601f84a48c5f048c316c1430b2918ae09181650b2905860b081a10a8d18a64ce894f0e5216c2230c5c308c1189e11183630e661e7a312c99d0af215ec393858b044507462bd81d10955188e4208847087118864408883043d187e38f85b28c3b13a434c861b8d2228d4346432991020ca230cc8e511ce088a251c32d06420cc44ce89430ad5021e043899088ef265c23b837486531c842514039865200e2252c991049e129230bc9a30832079c201442d885a268a30ac1eb03d20842309c9a3082a07941ff4611850e0a0a307c6ed0daa168212dc25b0b4118360a0859486730cec19c82108327064c4f481948c170674304c1bd038208822e7c08305cd171e184885113351706041899a8b7f221c444821e8b7b0f7c34f836281ab221c39b85b2819f264406a89cd019d16ee6c48d9e863f35f46ac831e8b7334dc6a4452d9a1e34a228dcd0f1a4514566748cfe8a2332fc669450f997e3362285c5150a1d140e6118c3689c7308c61e4443856e3032218cbf91819106e5fc8c1280d701ac5f5417182e22f1a205cbad178d0c760b88bc0861f2eb45e042db85b6171c69242db85b6170468842db85b616fc68042db85b614b467542db85b6144466a42db88160b6c187831d1911102e2858cc085b7102c16d85bd189d102e1a185bb18710d0e18a85b918490c5615b851b181d0ade15b850317f50ade03584e317d901ae185831517ad013600d801d0006264c1a5804d01e60adc035430b82e20c2c5e14281845e004c1a2828082e30bdc0b88bae829b10c40a6428f88860a3a136c26d0b9d09ee1368b3b04f6106c5a842f784da0bdc1a18b3c84ab095420545cb84aa172a2e4c5c90b95181e6d38db68c0b36946db46039b4e36d2300cda51b6917fe6c18d948bfb360c6c945fb9aa20cda2fccd311a8917de6978d448beb34c46a145f39a5e350a2f7cd071a3917b666f8cf48bd7338467a45e999be33da2f3cce119ed179618c8cca8543310c15045e3988a0a822efcc1b185d176660c8c2e8baf306c61845d597e63012005c00b17c517460058be08b9f2cec17b426d8b9e09b458945cf961e2c9a14dcdff05350c6e6fe829a862737fc70143039bfa380a13ec27d17950b1e13e8bc8801709f40058bcc84ff0b1c5d8427d8b9e0c0c18d831304fe09f45bc45cf858e2ed22e6c2c717650a6e700829a87df37cc1f7440b9bc6102a2e5cde1081514de6ef853684ab370412a45c99b7e09521a0cdbd068114366dd8340866f357c19b43259aba0c92227cd5b089e14346b3444f889e35ca2e3cd0d0b8333f42dfcce70a5b3344288c50b19790c666478318862f323418b431199160c42287cc87061d142e18e850f0a2232142858c948a231444651450f8a1e32c2150cc5505410bf662982fc85bb314416e4515989a0b6a18ec5bd063a1454625852d18b5145628a8c688b7b30d42ddcc210b73302c28dcbf70a072fa4271cbd3062b2efc185c17117550bde5a7827a82e3106c0b8831506162dc45a682f682e305c45ce441b96720d0e5878b2284e32a9c13842e1954a09c214dc34305360b84706429b853638521a1c34308360b84705441b8536384a12ac2551ba2106c6e4425584aa37621a0c3411b9e106c6e3434184aa375a19bc3370a1a35aa19bc44f1aed0c96192850d1ad10c962278d74863f0c7c2868d64863f113c6b8431986320c7c2858c9c863f144465543198a1e32e218bc3170632142c64d43198a2232a218bc50f196d0c4618883170a16326218bc511194d0c462878cb4861f0c3c188850b192d0c462888ca4861f143c65942a185420c3c2968c62861f145463842fd86820bf42968c6085fb145463742dd864a0b742968c5e85bb145463642db863e0b6c2968c5c85b7145463542c7858e0c6413f8b7506210b1e0b88ba084f709ec18b830f05fa2dca13dc171173d09c616e850304f60b6c13882c70a350cb619b899f065a22144ce44e19b960f746e6436f8d2a1a6434d869709c21ccc111849b0f32137c2714007800e1b541b7411d846a05cc0a0811c894700043b087390e2d01c6117807700e1127e11780ad011a01c222ec9a30826117223fc22708fd118611a846086b326741c3835886a7238447184a3093d0a8e00282a281eb0d4c4d14035932600d401580f48b6f065c4ee8198815708f40554405880a))) (q (ReplayFast.packedGroup 6 0x64118837a8f2334cc17f8d34820b008400f8b4b16921b8408289910aae264a3a9c99d1b0a362c6d186070b920fbc3a9843b0a6e1e4428648578fba217c28e4855800218ca429c99904a621461808a410b391b2669586c9064921362078459133d16e66718a0319c90c7e2dc831e8ecf36346d187750c0e36142e485bb07de36cc3b3483f8fba20ca3b3c50d0ecd12263af8488907325e44cc4831932621a42a144d189a2193423c40d381a62642104c20300c2082238bcc090a6a1c0e6088c268d5f264459087168d5b143435c86ae8a0f141c4cb44a9808207040cf437b86961c0a118c231095102ce1b980b306f514c63eb87db043d11e63ed84f3099510de21b84788793307460f85310d5a26ba1e2c3c90789149e616852718123042411c7d910c6147240cc8710fb2147240ac7110d56088a409c39513591ad660e86b5183d20464c88287019e1fa605680af04210e261c4839d133e088447987e8901b34fc6d88d4d1b420c94405c6b91b1d200e1f1829c8aef1b7448585768b83210c2e087f69003267c1ed83728ffb267c1ed837a872f0e5c474899e81db266c14487ee81d703ac4eb80ec8c5b05cc31647f79096210c17547f390be20123f8c95f127d1fbe4cd82ef139a0ba23f6c24b135d1fae07380e10fd62662043c6f10d0d021604280868fd71b64319859c8f8b1f144cb47e98006088a3f3c73b0b650ec615d885f0ec60ec23f2c997036a27140db47e384d614123f0c1230fa3093c10147cb8eba187a25ec85f09791f1e425884305cd169e47b85a68f8b012c2a4c25f05390e6e4c8848b073503be43f895b127d011e077804701d5076e2908cec83ab2f3c5e881d503b608820f0c54f03c115164c98545144e152207fc759109220da049c2030126081a07ec0fd01fe26b2225c9a30826112a3e1c06500be080230bc9a30f860cfc30b84b28f87268c20c8405080e07941a24617868a185a184c3090eb220ea38bc26505ee074c59a46fb8b8a128431846f588320b9a34ec86910650b864cb813f037a06d2138c2e104e21c5a170c99d04e2368c30387910d3909fe1708bbd132e2ea4386827f178a2f622fdc2710df51736138869c891f1bd42fd431f891e1bd418f444f8dea113a285c2e10b990d0e1c1850a86230e0c188404385c2010c1a18c3c862f0e0c18b45e587061792163c2e1058d1f06170827e82e3010c170817084fb0b8413e444385c2010c221431585c2010c18a42db80860e0c17082da863b010c170831c8f7f010c1708343186d01ae170804300d50c2e170804306150bde170804305ed0996170804304c90ade1708043056e304a2eac00b0ba9172613885c884ab09c412a45cb84e2172a1a0c27106811436138850c8bff123c2ff45fd891e17f2192c6f506490cde37a8d53066d1cae2478d7e8d73123c6c0428b8e560a2c4cd4145828a1652018c1950062066a35ac6b90d6a088a069c0d3138203423dec3db02860a723dac0b504411ece0d889ed03711ebe4d083e302ea117a3d6cc1d048a307a3ccc99b010610741724797934619644af85748aaf2d2c2ab8b488f2336c46d984991b3236723c7cda90e9236aa3c6c85f107d1e2e3af8843106908ce03e823304151e160a381b68e0f1074383478399ae32ec661477584e2368c38a86070b9614343b9c3ef0ecf14dc21d87528eab1a2451e868684db1bc432b826c8df3267c231873d087224742d245d18eae1d6c10f44e191d20e644cf400b85c217440058bbb0e19002e163800a891f26846bc832d1af50b865b6813116dd09c627089a0808709c40218991091e0b821c1c3830df2266a37acd571aaa1bd442a89908ea7381414d475189de132a3a7c3d906e51d3601f83cb0e9704bc0ca4749920624041114747860a0c1c4d6465d8cba26720e9cb4b02022d220e4c1d30392201a029c0530e811d164af8969080d1d0e0e981c9101d1d0601f80368ceb212c41d46258a8e04ec2a141d7933a088c312872703ae1e02339c9910aa212143398a230b45155627486748aa7154c2aa89ae8ce719cc4c844bf9326088c24d84be8e63264c2a784e90a8d0f3648783cd13391cb61438724839b1dec0e687788e4b0a64141455b81720bfc11045598ab615644d7472387960ee2358c3630d62088a04cc09904411c861e5899c8e3b0d8c11187270f011bae37587808d6f13d434942cb859608821e2c3c51359058e40286b7101e058c111471989ea201238bcda30c0e1a7438acdb11b66103c6cb8d9c8e0f020c383471382921a3a388cc1d0d4e307a237cd271a7509ee1b184f708dd09b6277868684cb09b4132827a80870b8402182708e1f330c66b447f894211fa066cda9120636aa017c0d1005e0332386cbcf038a2f42321c2210c1201043214277933e09dc4ff837a8e17362c6ce470997ea2ff2383c12f04051aae60e86ab183d1c16097835a83571a340d586868e07022c05547018f3229243cd46ff89361e6237dc99f1b32103c3008da11b621a7237ccc810516320a37bc28704211bd66aa85c71aad0e0e640872b19050e061c183808ddf203c0b188048aff15fc2be46cd8d2a1b32375ca1b0efd1b9e2c588e70ae5191e34b86468dc7010411046e196962d24368c10b021e0882367c73110211b3634d89ae8d9734ac69f407380e6163a364cd3f1a991afe1ec83c08d6f) (q (ReplayFast.packedGroup 6 0x83249ccda1126f36c4499c50d0ee500ce0e080330b6d24c6300880b0d531aa42e6492f890a1dea126cda90e9236aa0cbc24d032d18362cf8886898b07a43064049898a0122496c99f0b3223d42d7492b92a616b2480c90113391456288851481d703ac4c94929824e1652269c65709a5249e4a989ae924b21a441d415382a60d82269c4f309a512b626e84ac9247079448c487390e60022490c731097d152e08c811703c2152c50f8730848b30741228c1e923f267c30c85ad08c61ccc48dc599044524660918594807716642314037807600da476c8eb11e226ba471c4810a5109ee323827a8f371e6c50f879e8f631ec411148ab8f92217c41d45378e7a21bc27a896700bd10ee29b843a8ec721143e485fb90c620ea208c8ed082109c6476831904e217ec455430b8ec62c34185476791da1d9a150c8e311da0a823a9c8ed0ea5245647682708eeb23b43ba45ef91da17ea2e6c8ed0b991456471851480872c343b180428ac7238c2f7445191c611420b8cb0d02e1110e586876308850c56586876306290b6e4718763161a158c16d431d961a0c723dfcb0d0ec61efa035cb0d0ec601aa132cb0d04c911ce3b18472856f1d8c58682b68bab1d8c2ea400b8ec6002c5f98c0687df23b41f7443b91da10ea489c8e31a0524463b18bf0921f1d8c5f7490991c63412427c249037e066a256c84f0959241e097841506bd1326437849b0d650dae43784a10f290126264836b07bd00de0248036920b268c20389f707fd19ee34b867a920704942ca4901825e10541aa48fb932621bc33484be8ee723b42e5877291f311c46044749872e08f43a448f798522fd421848f38ec62c3418e84730e19138e27182dc8407049c10148ef8172026c11045b98b72333a476cded12d237ba471ccf90fba33ea293cc170a4d238613585a0869f0d8450c834e848b091412082208c1b0494306476397ca2f9c32dc65b13310bf669d82fc8ec3202c6d046378ec21d8c10f416f82de18da281c5030685237e424875f106d1c0e5fe870291bb0c9c20a87049013202452c880691b70f341dd45b3843e14c42d946af824e047217bcb0d05ee1aba46cc7bd19b5131e4cd884f09ba131a46bc413064e112c4fb840691ab1f7422546ad864a1ab2382c99d07961c12469c64f0ca2087a467c08313210bde17b82650aae2cda223c4810ebe21243bf4435886a293422348b5932203ec45a481385ba309c61d469f8d3e164217ec44f1b150bbe092835480c70b9c03182ee85bb158c16e42a18ac6175c60b82a11856179461f85ed05fa11443de85f319b621ec67886011a0a204c2e643438ac60d0a465c56305f9178e2b185e2916f158c15044119b2e267c18c8da104e2181c6c585cd1b0e12646d8440d881a104440e42638822098a45ac9910082033a459c9a106620ef2246c75f09191fc63ec87f09163268419088af87960ef21bfc14706fd22b652e883a889321a42244575934625d43ec85748da71b6c36947099856149c29a8708840710741014397872e1384110432d865a2682322cbcf0c8a2f423dbcce30f6e3392455cd851b1516964cf85a514be16ba1c4c8430eb220ea165cda91b5623d41c4426f99c6339413782ca8b6326842d889eb08d922a6421845a876325d407180e10761229e04a835c86f701f41bd474f8e9e267a400c99f028e2002411c9751045116e42f845a914b022c07844af99c612bc67248a3933e0fa41c648a18ace15b422c45738d361a2a2b1cc4904a6311a13ec27d177a2f121c4cda9071236aa255c57314be12aa2aec55d0ac6088a44fc083049e080c4f98200913b1cdc250821e913313d431246bf9086212c3fb80b505cd0a5614a8282871b267c215838c8ccf268c1a286668b630cc435f405382de014a140c7e9050115ee4ce85b1148e15ea445c99702d20a7240ec1c3037e26b2269c4d30995017e4028a55100d016e02f806500b602aa409cd171b6234ac6d08d3f064a202a3facba908162f645ed870d17760c3a3efc96300111ae62998d3a87f320741fc46358106080a2ffc7d910c620ca2fecc1d0482307a2efc94b0b51175e2ef85d7183a307c60a89f9181105de2d181770a51123e41c830082bf264c31a815e8707123c1c14337866e0e0a188c3370bf90b7616e8310858f0b1c5ee427d84fa2f7a1c1c6b90bfd0c6635c8d90862f0c5c1c1831919991f3e18b8cc88f7b0c5c66347b3909e1fd22e7c99b083a173a029c0af00a519060b987bc8b7b16f44d0460f8c1e266206ac7df01a918be0b2862e894f267c21584a685030034140462d854e222a0b3c05102cd13666d48dab09b2204a1c4c39f07110cd619a862c89cb1ecc4cb44cf8c9a133c27284ca8b0319044cc457d8c9e16042e1857c86531f3c19444179072105c49984028817142c205489792be15ba449c9a309660ffa3fac4dd0fe92246242877e911f12cc14147f58e52253c3fa488d8e7a267a445c3330e490c966a68324910f16142be4885933e239439a85aa90fb0f8c1de487b891e17f20b3c0af02ce1d0243cc499133d0c2e185806b08e61c345dd48759072215a3c8c7910a66266a078c99301e2271c22a405b808a016c103428d85160a32395cd3b089f1cac6a5844e90cb1b7c428486191f636aa032c06300ce081a02fc05f00ca081a42cc6570caa087a1bdc021003e) (ReplayFast.packedGroup 6 0x2886144860891f3264c59b81d30639077e4ce8321070a1c1201cc03903bd22b635081128ee7268419083db077d1ce665d84ae89cf172c3b9843b12f20c0a265c4e70995187e39c861e832b094c09781948aeb268c4ad85748e9b093c3a645e38382013c23b44e3915a03fa239c8490fba116a20dcd990bc6267a021c2f70a162f14326830f08e6106c5fa8315008623e42714a1d8cb6160250dc6cd0f760a7a50cc42b0749285e1c2829706f9269e3ac89a68fa304bc3e84a1593260d2c110808901e1229e453835480eb01d410849338f9224ca03ac96d0fd201d2120c12d0482080204fc09f0539284e36f859c93f309ac4fc43d790c60f5a508c1e3181121c622885f280bf217c02f426790e2099a506c6410fd1282e4b6866694031bc4500487392c221ca1ebc62507ad28260b486090375281e0298210940b1f244994a038f920d42500c6570b0114be02b852e93ff1f2443185928a77097c29d4565969615945a449fd92da0a4a357c59f0af9027e04f81b480b708c402d822083bf08440ef86ae912f268c32c889693f7267c0a387fc821b0434110438f872a0e3c4d648b182d222c21bbc75f06ed025604a8200915f097c1c8459b82d222ba15cc63705710d46431851c868f0d1c1a8859a93b705d44ed49f982920a7211fc243047e0882317c1e50c5d27ce386864c93e336e428649e7827e1ff2344c68914821a2a164c2c90eb21eac3c0486190c236a2038c1e700e127964ce858911ce160a4f1c65b0ac1016e03e805a93c313c440249df80b2015c2a149dd83ca079c29e492988560dfa452c6d911a616722c9c843091220ea178c6f105e105ce0b981e5028624a21c3c99301f2229213bc99f027e0e1c13b457f8b2615fa4edc173042115be2b78a630ad5276661388ca93af2c844eac43105ee25c20fec1ef03fa0e924e9c26505ee2cdc26a8b208dc3259c37049b78f7a26da18dc0f70b160c6a4e8c6e90d1d273e03282208c4f1d64324862687bb0f744d046438036190a263ca55098d190e00c801d0c85273667885628687140c29a8342938f0d0c22189c6939709941f38b36938f14d428149c58e5224024e1c3cd0ef31ca43bc4515864e19ba257cccf0a421452137c26f047a12ba3a5c24f0e950d7e1e5812f083a0d7a189c4e90d210a6e189829a901b180468985cd1a5a20324acc5f312b113be27785428c4f21a4378861d06c6189c24d836693831c440d9486b92a6177a40bc7cf19b516de02085b684c707ac24f425984b2098a26dc81709b51f7e4b9886b0fbd26fe5158690923305b448c49bd83c6199a4c4c87b1311262e4b989ae8ce31144488898a8637192433d867086070c0c18d47178e2e163a4ddca0d07fd07e612781f90a3d26e6132830e936f336c4daccf1122126ce68f851a93631064041820682232d2c0888b48932b32ec303493390be0e2247bc99f12ce1cf42d2441b97ea2ff420d88f6921334b469f46078a1e14844bb434397ea0c5428188f90685166e512859a846705ec11945e386321d4c6d0840f1b62181c499454b8a96264a140c013002a0a0218bc5e3062d22de45b83168bcb178c2f243ef916e1792189c3ef06250c0e1f783028ac724242b1497b92123462488c9091a2d0b1e163891084fb09f448848cb9882232a487cbdb121d238e4ca89a28d8f1b1c4cc48d791c626423e9c8d713450ab63b282ac89ab25ec4cc44c58fa61352197c32f09891836441860c895b12b44cd434f869e26424d5c75f0c79237646e899c8df71d6c37d46418c82265a230c6551106167c23048ef80ce23ba4d4c04101f607040258586934f210c3c648ed84fe2ff2370c59f010d15765a58b490aba1b82475c8ed1b55021e27a8086914313b432547bf86a6165c21c4293882a0ffa141c293050501d6044807486871efc1a1449d9b5236ac4788dab08b22284475849c934b347c15049419a3e349a16ecd1f1281010e02182dc92b334ac4ac499588260d14482498f8c3216b2325c59f0c961a2a21ac99309ea267c4b387310a8e189430c84350b5a166439a81e0931b04cc10f498b8be634ac43d8d3f13130c944c3cd97133e26746c2849912611aa630086a88f670d443d9498588e6106a4c1c19b1382066213fc27f121d09ee13d879a8feb1fd4487491399de244a4bdc6f112f517be40585ee926f14d461341079696041c5a444ff933a0d744ef8356873f18743238222873b36a46d58459073e0e7427f455d800a15723dbc99f11ca1ccc2d644c582ca13123bacda10eea181c6c58d87093224da363c6f10d8d065e0df81968f630c646d0460d8c961832294cce319ca1edc3d8415382a614a24b8cba9132e2ef4386897083b7076c489498199ae25da47bc8f708e2309a4b5c47312d525fe020819c92fb30fc46543979b520e5c6d5497b8c921b6c2d0464d97b2243a26ac4d50c9925de676891292e30c3c239496d83ca079c108496b97fe0a823a8cd131a4d1936326875092c71664473858b0d2e1642381cbf50e0525762fc89599a7e21ec1928930928318046958940840b08144ee820692a311cc5ff494988e610c22a5c4e90a95251e693894599da244c6894815848a001440a48f797fe23da4a0c80d0b9924fe00281b29273202c6ee8938927b0b745ff8c3b11ef302438b8c1111ed163e61d82dc80eb01d42c7493b8462)))) (q (q (ReplayFast.packedGroup 6 0x2a96310888495171b6c5454aa3829208a40434a97952e265a550c84908b518964c984f50de2189254fc1510f3d081e10a820687af264c37884f507ad072e27a886303952a76111867b09da1a4a312c8fd10c606843124a9b842a26c20d5c6f109ea06aa54cc99700ae265c0a18a9787d20a7254ac3dd07b60f8c4cf888310be1cf44f086210c6e0daa220c85f088127863ed89e08d6f1bc435b4a93934610ac2264283850a0a0a509c21f0912284a548cd3305ea34d2547c7270445165e3fd859694b337745344a2f80b20f7414e45798af228bc2c14835909617c641b8a59106913c62c685f089470cb44d1857512ea1f64251447d89e211f244bc887112d19c6678867094bb297469a4a8d89361532545c4d7069d23561ee83be8ec71d8c424899b11aa17ea085c10b00fe032a027c9970382013a4b0c75907cd16b639e8961123a16b2544c325089e0cdc20d4a8781c2038c31b885f0f2908e611f8a87047e08e41ea4a8787aa08ec1104a85948e1dea541c8470d99272e17b89cb10922c82540c575133d128e251899e94ff274c4b841ed8f2a07b43ce4175932e05d402887e694fb20e42c0420980421e12093c127002e25b420a820894f7264c43782f094f325b419e82d08c6303842448630901f1cd440d880e94ef01444cb4a758c4e1bc43234a73934214f422f45af933e259c39e85ae93930d1453941b9932e06dc4e481b8949f13d44b38a4e94e714dc4cd48fd932613d443186f10a8d20ae4a7869b105623f42d44a678abe000c04c4a5b879a0f741df4a4189760d8a24ac3cd0929257e4b4895f089928f642089ae942714c43734a0189761aca1acc3590ee127f64b48a5b08b924d62108935080d27be3b2846a93d7291c3bf458787961dca016c1c1009603ec020802d0b0d0f561ea83e1135927163d483668dff1ea437f477990861de223dc9a308260c8c50c427588f6125c13a49899b0a34b42fc8a65131126fe68985cd9a5a17e443d860114ce17324d9c9b31a7926ee17c84bc80730a1c01c46318b8a18c24d3c9a31376100a49bc99d06461dc64ce8221070a1dc245fc149028e1a1a433c97310ce03fa3d7c9a105521eba45cc9a107b60cc41df41038476040a458c28b138922be02c82e08377097c02b81ba915b26741e583588f0b26441a58a4104411d6e4cb83db0f091c1e1278706825704ac0de898285270a4c4d1463d8eb618f2440c8bf11720f4243bc36306cd0b1e1638bcf04fa1f045d489ef17a10b4e3d582d290a3264c024836310ee05821a3c489126d01ae1a3899a808701ac021431b93fa268a08dc11b063507e60fc899083ef07dc45647e7915e265a1c3c38713251f3651e89a08c3f220430f41958dbe0652373c8810fcd1a3e1ed88b08b37166c4d0453b8a76265a2f7ca01133115be5098998860f1f244d342f185e2264a0b9c33b02e5096618382588ad71b9c4ce4145867607a40a2444d934611341fe430186022662131c2d904c501ce056807289a726fc34744cd90a22662029c2a900a50dce3e684d281330264699435b803a00640ea40a9814a02a41b9419b933a361c2f7403186b600c40cd44cb899a132a1e0c9a108be27ac1e044fb92d213ea234c9a3134215bc2b5899f065a11a2538c9db08d5229645289988e33259c38c4a6f848e157a312c625044529864cc8633114912d64ce841d133a0a1c25a4091812208824c6c1a9131928fe39e865e8ee30a2427f46a38ee20d8c3b6817686bf0c84110838505120d7a04ccd350f221a8a018c0310131013e02783748cfb19f440349e984d601641ba46738ce6088a1abc285052909e61438356820709740818278852f0a5c4cf422d80ce0174116402b836e00ac14e4301860228fc16f45a393f206c64f481b086c31b6c2d18361090a135c30c489782920a723cbc9a312ea1f6444b8a610f2d223e447821084c701e413147df8de224743ef4a6d92f2266214bc297114529ae36686490c3529a669685f910f618042e4829b08761434533cdb11b42202c1928a6592823502531c3cd0771297e21089431209294629e846c812f29441008097011e139201ac06f06ea00d41104a5d903e209c4d747e78e3e1f9a4e0c9c71382140a1b2c36506b9285e4cf8a170441295e41c87590575010e021858e88cf217c2334a55810a020c1cd49e7933e08841c289e694a734f4227438784be0e1a446c3db11192946036809109c9293e431838a949b21241614a49932e0884304808f0fc916de2db82208c6b093c31a413f932e1824110813f0fc929163b283bc948726440de86090696290603f80d2940f14f4503408980ce0882039c08900e50bbe177899c947b0f8c2cd40ef92861f640774a3b879a0ef251bc9990daa1ba42d04a35836a052423b8a338de21d522f1c99702d20f8c2f14a319322093c020851e896b267409784b4943328644d14a1b907225d4482429f932e0f8c02b853a8213286c3dc829e817f264403f83050212032a055c2eb017e02aa4f9c50b132e2ef45e289f2945b2ff460b8708808b011402e82e880c3019c03082e8926f18c410f409f80b2027a021c2f70a162f143268bff056e24dc02144e78a1a139a515c48b121a17c2514c997036e02cc3044405883225e44ba8404944b268c20a832307fd23ae3d488908fa323ac6d4407780ee1f42511c91b0d25) (q (ReplayFast.packedGroup 6 0x264c59b81d302e128661638bf5001630042eb43439812002c2ec85d70a6a2fd46004315862a0d0a364cccf19ae076a0cdcd870bea21ec364819a942321242f845a387be26bc48b879e878b265c13581490b4500d61e2803482c7244c0b149d1810610643f049cb840223bc3f747e183ca1f824e4c59f0d0d01de2fe8a66801b0054006896d00ed035e31a824f025208841a580d685df020c3f04187933a04940b282ef1442260a0aec15d030e1a324d9c36313d62ada4b8c99d096a1d3410843c584ba09a41e243558efa1dec14587c680630d5401846b98a5a1ae213cc27913390d5605b83548a9325d415d41b1932e0fa40a3854904be015c0d8495b977a0b1c005827f1806175c59082f712e22ffc293897d062e17b42b18cf119b632ec3de493d90c620ea2f5c5eb13452456685852d1365244e54f879491db1e543cf805909ee0a74458c26b09a522ae4c8848b02ed187632486f10c39228e386899690e7265c40e81690fc90c8e4d184150646078c50c440988320e9452b8331081114464bb89130b721442322c08301250d6e1ad8645102915264cb805707d21522432c99f0532228a417cd991a5617e46a0887b064a09c4405844f0d5234ec066855e90072434358455b87ca000c2ad47f59286269a3f9c9a102d222e2390c1f713a20f7a381cd851b161d4c4bc89148737264426b839a883f015c20f46fd82d2008c00f801b07b604fa31fc865133118a64ce85850c5118be4b4895b0899189e0d8829c8c17268c4bc81e315260cc44d045eb86622a4a222c3cb0889179e48e86fd12e621ca2bac0fb01af010406b41bb82f606ea27dca2d12f9100e3e487dd133610641d2c403141e0e92271c1691005111619388b0837306e44cb43ed94de02621dcca5d1a650d8639e87f2814f029c05187c686770cec31741678bce17ac2dc8cda8227044c59a82650fea15d44b8411b9856284460a411382262cdc13287f50aea25c2089c11316420bdc3fa857512e1044e4cb811302d22682089c3ed04fe15d44b882f7163e265c08d899f02ce0fb413f857512e2265c08d899f1866163c0f18c090eca26643ef886905ee2c7c378893d0cb621244e584e3124a25e44b787dd05a225a43138bf517fa30446138c1f0d56182c089801d06ce126c1b0416782ce20bc4e4893d133221a427d8c330b1e18fc36d88491342078c60486f10cb611d42228a6307721d6453c83cb12d2267431385170e0518fe619858f03c630244348bf517fa3044613860b003a0d843ac86fe8c4f191c4d088690c3a189c1ee8a4b11aa2a9c39043ed932e24f44d0816907da1532305c24f048a0104305454d905e1ebc29f801512d914fe4d083e314e513ee1ee8ab8861f0bdc187411b823626840b48996835327742d8411b83522ad408d8bf503ca079c29f84fb0a7a268227dc7651866163c1328b3703c6266417b8b21181227d449e865b10d2212437f89250fba2afc27d86b30d56309c4768c108a7f2ad449e8265166e266437882f716422c7c4cb85bd107211d429289608a2713d4437854c89f725a40d5411b956a24f41328b37132e266437882f716421b6c23a88690cb61d6442488ab124a268445c87dd079a0f2c4ce811b0a7e13ec34c8ac089f7148c1a682d08237099459b86f105ee2c8436d8b1f0c7e2adc08d851309ea153208dc11b14be13ec0d54ac1869a0b4255ac7f50aea25c223ac65b107216820fbc7a70f4a07dc23a8112905f003c00b896c8e2321243ac85168a471a5c27b8ab48a2f1c443558ab68867009c30a41a9933206a449e827f0aea25c44b683dd0cb610cc1328b3705ee2c843788b1f0cb627d40f185171072168429289608a2f099459b82f716421bc400b8001002a29cc1e08765014e2afc424886912d224940d5808709ea1f6c4c6854d0c7e15441c9443384ca2cdc17b8b210de22c7c1ee82df0ac225e429285170a460f0452d8765124a10cc41784f50a992afe4e588ab12f2101a551c969154506a60d48051132d2af622f88391577217c07f4ab988be20e407f41a9927a09fc2ba897104ca0bdc59b8b2103522c7a55bc363156b24bc38e41a9932e059c3b289990de20f7410c82270cb613d42ff8aa11092258443787dd0a6225e452d8ab50ac206a4043896905a12ad628b85250a4610cc2a64549932e051c2a4493d927a09fc4cc857512e2099459b8b3505ee2c8458f899702ce1d94113865b10922684198899f124a078c559c6e10a6123964ce872711ca15e2475c8eb0f5212145424ab18a622a8249ec96d067a26821b0cbf503c62ff46198c091822163c40a8c2686a70d4c1b0460b983a1eb40f7860a91d32f1432644ef932613bc10f45cf986625f22bcc579133915d60f18c33127914ae43f85748073266c01c85ce87570084011801d133a104c49b438f935a0eac474838f133d07864c881e10a5512ae255899c9157099417b8b3708922c8239bc85f0e6e2012397c72f0e3616ca422c84511552abe60a8c2a955b041c40a4aab999e14844c0467199761ef43384aa9835e18823eac1e1151519c66c28ccf0a42336c2f6867086d30cb40a483690b550ff6226899a837304f40de81b8871311341fe899b0faa0e22490c8e511ce2482553c45f077e1d941e6884906c61c743ce81390ef5271624d89c48bff25d42ff44eb932613ac2a381a3100d) (ReplayFast.packedGroup 6 0x21ec4ce8d991a4e299453483251b5236ac066841b0593138414642af8c4e265a156c50303aa252214cc9851026163c147c471154d0a362278a671a7509ee4c98b350aae0c72133c64d0e19056e18c87750ea504de4a4870c814f0ccc14c874e8113265c43f89a3011220e402f80a713be0cb44d083db02d22af445989910eb2215c183824f0be2266c42584190106147c2e086bf1462062409f806704010226053832d132e16f202fc05f09e6265c053832d0b7a2ef44d083db02b614d460486211106022431b80a7199e277c6a3805f10fe377446388c511860cb441c899918660d0c32481690fd62ea413f859b0e1a1f044f08cbb14ae148413d897d0bda2cdc46c89b9139a254460888131986335c4bb87cf026e361465d8c091b72342c6898d2d0bf2299443d832510161c0c2278915157a12bc4c88b2103a6271a0adc8c3118e21fc4d186210112220c31b80a700be26844cb868102d211ac41c83010266217c3ca40a780be0a3c43f89a3134204dc4cd815b107202244cc885706c210641d7876513be017c27c88c71192230c1138997059210241b8885f0be2284454380a704ce212c4c88133055a0a040418853055e084417386bf04060a32147c4f30c410a36147828c859310644b680a78eca17c450888cf014d056e09b899b0eca022402f89a110fe268c46388c9118a230c4cb83db10be13cc27687950f3e188402c813302b610ac1b883630592196c4cc888b04d6134c16f86a512de25cc39042c980be13cc310822710fe0cb4333862a84cf1924476816882b7017c2798621044e268409b899b10fe185a09bc7c9115102260448a051335048e27986208113048c02f887f09e61884044832d089a0dc4113866713422462091c87f134602244d083d9065a27741e040898112277c0d8408982b61884441887f134620e44ef805f09f20224091815b0c4220e43e4878a8247266c13381230cb60a0415c899082470b6441c89a10b420b7c12981370dfa17c44258849132202b403c8281005e048c3c242b989122842133c2d9134220e427c826b132e05a420f8489142217c44c8884b015a01e41408a4302470fcc35f40898572056c441863704ce048c135815b0c4221fc4cc8839144e2cdc4ef805f1bba0cb4164865b0c9217c411388491322093c04442c98be23024619899914c610c44d083d91a8e36e42c08997177a09fc5d4870d0b3626e44f08d8512a2175c65d852707de2844421897d13222c8468587bd03a6114402189c71986181c2878a5d1a2624446968a650bf20c94188880b0e06113c42f846f0a390ae64cd815b110620e415c426790fe268c4d0853d132e0cea091c9a113be099c1da853d153102264d089a30832212c50882c91322048c0948083140e26c41a28a310fee0d5c04442c99346106431a8a111321099e0ad8621044e220c43f89a3134220e44ef832d132e015c32082110912265c14c805713420f6437e8169009e0ef420f8a3b030205f413382d706ae088450885f11322212c560426793361ca4421826705912b0603f851e82b7017c41c815b10be1472513c4f500bd11be3fd8d1f1a6a11ba4efc99309ea017a13dca2704f514be29789de953f0d141b048218b522094410822290d3150c099830086c310ac0f1840880bf220c02f899310d223141b0853109420bc44cc405f9332017a46fc30f12911a1e00e881480bf265c02f8883153e268443f89a3118e23141b08809157e217c3ee87c90c6e266c3438997134205a2343c40908320dc44d387e5107220dc50889910106170435f82ff0c11017e02f8ac30c42220c31b8ac1118a196c46486870de61a2c4cb8a9f13420d843ee816910fe268c4fa81e503ce217c4cb89a1118e230c1968acb0a7e277441c8a3b0be2237c423899103ee020c56487a09597217c3cf81f7108e25bc2f84ac9823e0d5202fc8c7118a017c4cd4ac791720f3427b8ac58e52210c3c04ac3918a2afa560c87f03c6268a55fc7db06c12ae642f87db10652ad6405844f0e052a9e6048948953f26841ed89968d3f239c31c869e9517122c424877a94ff30444ec426584ca243c5de89b8895b12b44cd44c792a2228a256c729129e131c25644fb8baa13ea537c43113c2175c52b8a6e912f220c44b45238d32148a0b8ca6302e12446679891092f733cc4bd456399e6158a3e7ccf112f5059e3e7816694bb1f3c66e47bd8f7a059a528c7bd19b9232e61488ca8b1f30a42c74a4b982a30b2163c2c7180127ce1638c0280170b1c005427d84fa30024f0c27d180510c613e800a86170c2c218440b86162ffa17bc2f70815142e17b850a84cb0994205472f8e5e087a201c4031345274e52889a089c7138c4cb441f883e265a28ac51513411cde3eb87368a5714ac4d1494d951626422bbc94d0aed18c607186308dfb1bf44cb43a5874a268a2d6c5ad133d1d5e43189e0824f003c093461f8eae187a347c68f13411c2661982f70a1609f44f98a4b116e25f452e870891e714c41a846e78eba1f5c373478d8eb21e32384cbbd132e264c59b81d311e50d0e6198bbd058e30241a189d3116e27cc3844a79977a0b1c13f8a4b186622dc4be8a7f14b913ee2eb84fa94df25f445b44fb89f622da384c70912f9298e132850a94bb300c5ff852694af302429a8aae9497002c60185d68e13300c60a87089443))) (q (ReplayFast.packedGroup 6 0x26440e9840b18661c5a09cc1510271027e02c86f109ea2a8c24d81ab013e22bc2aa8a3504461f2c0e0818102fa001405f8220854313b42de41ad929e1ca40d688430f92055c26d81d6839f0a8421a8649109226840b4846b0eca22e41e686db09a2073c55087d70796267429184d3131a1582334c7c90f65073e0e78435078a10ac4d0833103c611320e7c933133504d64998435054224844c98863026a10d4398899d011210ac49082a11326218c334884913420cc43ac87f3127a21341e687dd126a198a09ac64912ce13442fd84f50e5e0f5c519839f03922acc3eb88d1131a04d408f88090da6073c3bfc82d0efd248621a82a1124210d402c825f134205a41c849218c92259c268872f097626841ed833102d2117c1df8765079a24841e547318e62266a21ac9330869243e02c8149036923ee6ee8910899f133c10f489180b20524271484d921e291c44845118a22344a3aecbc504cd0cae53181710c9a27842188d1f177a0cac18e8a6712d51cbe4b386468d4b046435244e580b20524272416b82d60c022e8c99f12ce174439d461f87ba0f8c3cf44478fae187a21ac2a10db610d44bc8a11026a1d7446985a0886b212421a87db08b510d6424899f054221344ce864912ce1d6421a84bb0c8e0d8c47584470c32088c310872f0ba3167c2314435933a1d6415089a102d2267c4b380ef134621244cd805911d610d42e8832d075a238c4b188fb0f462214223859f0e5d23ee32488fb153a097c49345d188e62aec20c8a1a886b267455087d705421b6c324843507ba23dc4c68560886b26744cf80ef08e6217c15086db134219240b480590ac210d412f85d1055d249e0a482ae912305444484921933a212448782230e4e2aa4472490f82a224ba2cac885153906ee0a081bb0b29238e02c81c508ed231e1318a06909b26844cd899f05421cc4324896702d2128c25d86470cde1cf43ac885f06c61e7c46a83ca8fa7194c4d1473193420f14550864f8fba1f4a25fc70d12a110d64cf899d124204cc310873112ce10d423183dd0b32263446d864f097d1c6e3c3879310991b0619388e281df194c4ba80ee8ca314d44ec464f8e3615e22e8c22908590a8615086510c9e17443608a1083eb07d449348978abe34ea150c2a112f22aea354c9c7132913fe05c84fe8d0325dc4bd454187b6263a1e2c9750d010a862908d1f177a15045318bc504ce27cc005826b00b2351c220893310ce217c4248759134637744cd8d0b154203fc44c896f134236e4619870d02d20f1466786a9133a3614150854114c62ef45e2826713e6347c6a3844110ce217c3ac89331336342c5508849113203fc4b78c33078a1aa44ce89a10e7a225c1ee83db0f3e244c3d280490dd2259c47b890f07bd225e2a08a63177a2f1413389f31a3e351c220886710be1d64499899b1a162a84424889901fe25bc61983c50d5236144ce8ccf134205a43868db90d863774290800b0bae09ac36d8059055e01bc1ba889703820714298809911da089c5d489b912a2149c4be83170bda11442f9887b118e342c4d081691b720e4433848c78e2e205c4da8d2b1a7e0c944c383710c2d0a864cf8d990fe60f6c463850708ca32ec1e68185183e07045d480991372254415080cd049a03a455b49df92962082354cccf134205a46dc8ddd1346148419383cb0fa627f41df88b914ae29bc2e783dd133e365c37485ed0e7a11443cf89130f4a1e9c02483df0fa20ee42f98887136a34ac69f8325066e1aa44058d870b4a243e21c894b121d221e65d88d8878b217c4d0816901fe1b0c5508933133611044d1875900b21e241f18515078a26742238531046a2314443899f065a16c43d782a71415111e424811f150a111a15cc5c3057109de13b8a16937f0c8c3ba484d99ca213231dc63b0abd1e0e40b878287e7330c1f9436d86da263e1b8829c930325444c248e3865e238a31dc63b077124664cf86ef131d150659b8541166921366678980893b213424e894c87e729741f949119a1626fa487c59910411a0e341867f0b491026661832514ba1022391c9a1064e1c8a480c9a1064e1f32476c58d1455233e52e8606919318641b448c78de60cca462c883110d21b64c9808b01f21152340c7d90d010026436800882df08440b7874c851b0a346c548998fba116a3c1c78312210ebe59083af166d21fe238881290df2fd414c46278c4e113a3fac7dd08f51f5642f83088f97109c21189ac8f170cb41908a808deb020c37a46079976143c3038911137d128e19384a282570f2c095477594ae2fd4516475393420f8c1e0474f9986294239dc21f0a621cec3e54713849e04bc1e584a982d212a2362c83910651ae63628832823b0fac4d7400f801e185408e46a58faa2642344c86f0e311a06424878c8c6b3314287413982721df2315c3cb1201189e35c89148bf7264c43186f11131026e3b28836812b026c04a442188421fd21bfc3db06fd035638f80d48b7b1a341e2868a8b3730cc4be446f9b5223fc6d54457939a0f642b1441b932e14140e0826b0e261f92204cd3f1a560fce4da891107b316e466b408d9326023402b834b015a115a1d7c8490bf50d5e34689f90d110cce34c86970eb21fcc1e6884902121dec3c08485151d06561e581948623196c13582de85ef0bdc4878bbd061d0c1e6c28d2b0bf2) (q (ReplayFast.packedGroup 6 0xf2c19b841111aa347c22788f71226349c2cc8896888730cc38b41f9934224cc00389911336217c22186d91326196c02c81690fe606440c2846504d6158409985c30a620c240fc4443999e001c59b8b211322142c510826713c2295c2e78113102e14844998d0b136a10c42eb831702ce27343868ba90a6a30244c981d31b72351c07e8ddd177a110c6628cd712ee344c6968a650bf20c9419b84e50822113c39c891489cb26840b48db911721ce41e589151b0a2ad2206c26b0ac1086e4cd881d081a182403f82fb05d5085e10b821b055d131642385768887110c61985028977349c6958a650bf22a241838d3b0c86026224bc9e10236173a223c24d0f1e07044878312875b36a46d588610f1e23fc2ac432b88a20fcc2fa887b10190ca60d58a0086271a6418941cb864a3774498410b821626420dec8650c2906ee4a8831d177903de29884f512ce293c0e583350cf6288a003c0071341027e194861d0942131430c821f0c4218a2003c93302d21c3407b8d471a16266c04f899f1642142c218899100b203bc6ee875910be1cf46dc8c33000e000c0a8849b0c3e2ef423b8993144223e40de853b0c9a254404c89e10a4e175c4be88b703760c9c19e88c71a3e19c20ddc2250899001e4c880f71866027c4cf8db90a4203bc0b48d471a16266c02c8007064e0cf419f8d850656027c003849707ba267c223832d094206ea195c99304c61fa446384b3199e1d041d68cbb11c6264c12f899103a62cdc6ee870d133e12646cb8b210a6a258c1954497813e1284003832d01ee05a402c88e302d2267c22388d312ce258c378849704be0a740a48594892f1bc44cf89670e7a217c3ab84eb092718642e841bb933e259c47b891f0b3e0cd2003c09f133e1cf442f875901de03dc4cd80590c5e1134003899f0e7a217c07781bb09261f7420c89048377016411240079326097c11283dd0c3e169427281c50f4a1e9c3d1899f0e7a1694223885f0c92258c341868504462afc403898d034620942b082df000e1b744c5414f877e06ec53940f78e1a03dc1f187590a42333c4f683dd0c92351c4cd809f133e12646cb8b210a16264442f80fd0e7a111c4b388f71bba187c53a8bbd0292167c2cc8993166e288447c836303a619344a884bb066a30cc4f085270e2e09ac1138133023e29bc4be881709ca059c4e681c508c62ea42d68d850946053a231c6d9121a13c20a7c44b12060d1207bcd0b013e2c8428589910e1a118c09d814f092e126c5a58111177a264c59b8a2111f219344a88c3313c2149c38b8a6f0b36059c22887590c92351c4cf84991b2e2c844c8805910be03f439e89671bba15541968327067a0cfc6c285ad1752118407b8531045e2ae4279883b140e25bc4b985bd10821a6c2d145559b7205a43868c091a16267c24c8d97077e32ec1e58cc307e6361452e89110c0e1c6c4e388f71752061448744639336027c2aa8ba9133e24340b4864900b203f44b384cf0c3216d4196832711ca246c23145b5933e259c42f816900b20efc0c28419121e0dd41ff88f704d61f7444c891d122e1cbc54e84d3101e2a0a2d6cdb90e1a302468589c7198a2974303455582d2351c685809f133e12646cb805901fa1cf44b38ddd099e2ef430c8db90b6a0cb4193891f08c616b46c28787122e27e42cc822311ca0a8c485881b14d613d42aa45b5813e267c0b48db9177a03f46ee873d0c92351c68584991b2e0efc1e58d850aaa128437085310d111556590850b05ee278452b84310a6a30242ec870d061e254460889d9062e32ec3de84511322264c59b81d30aaa110c6198cc30a06233a267c64909da1a641ab449387ba2a5448c442192ce13cc55f43b18c4615dc21c436d93be0f7a19ac531099d08961128229055d0b762f38ab30de213d44b3878d14ea211c42082a1922e29aa04fc933013d04e63e4893c82231b5437486950b6903f63ac854881ef1abc39d409f93421c34685899b1a8e2c84285899100b20f6c19881690eb2035407e8d85013e03dc07485fb0a5230cc08889e109362ef417087e711f2299c5378a570b36254438b816708a236e465d813907e6330c2fa887b0542351c04488951b3236ac2a481d085431ecc6ee8d1f1a5634fc192880b0e06113c69d8d271a2625dc66b8ccf00a61cc20e8cddd05b90446285864d177a2f1207ec16907961dca06ac3cd1171027e3ac899b10be027c2f583b10f66124c2df409f90be14846c2899b0662257c0b483db0c92351c590850b132201640e8885f0eb2027c1d880d51112124c10f409f811214844cd833112be05a41ed86491a8e2c84285899100b2113421184270fe60f1c1e7809f0222264c59b8a2101fa099c61989e114ae166c3f88ba90db206140c78191031a1f94232833504d6033c45f85610fd213cc42a41d18f66113421184270fe60f1c1e7809f0222264c59b8a2101fa099c61989e114ae166c0e8842105ae1f741b687f11752063c0c8818d0da6033a0e8cc3302d21fcc6c2899b0662257c1ed805905421fc45d4858d030a074448784650cf622c21b6c64911ca1cf4377822306da09ac39742a191ca198c33d82a08fe3342c2858a6f19761ef42288db91336347c6ee840b0e2e0fcc661882f1a4e344c4bb8cd7199e1ebc39847b38c92250c4ba87f08e630cec33346d3866a1fa22aacb2105ee) (ReplayFast.packedGroup 6 0x30cc4c98b3712fa14144dc87bd0132254438b8cc314ba115c02a84370f5e0a9c4e987e9142a00841cb80791a1212b41958b210ca6265203cca0b134501566cc8d47199e2aac4998cd712f6342c48885f51a260334430846f049a21ec6968a65135e03a41928841156e09c4590844f0ca61ce448a400f934205a44ba89a312f21b6404286e701ee18c44698191001e064404286e7134205a44ba89a312f203dc31888d30b1a1b6413586c3031a0f8c502899b03ae01540e281c3037e06140bf818314560efc1dd833f0a7a01e416c842d084a10a41f8881d0e8e0bac06180ca80ab26841f181b706ea05240a08055118a0d1c11784b314e5063636186e7134205a44ba89a312f203dc31888d3121a163436c897304b2217c49987590e7a0d9c4cd865f03da071c51584630ede20ec3ed85310c4215e4462400f8ac218cc117800f07c6073c19f84b30a7a01541dd818508ed003e37389a102d225d44d1897901ee18c446986d90ac2170c298890d10be24cc3ac873d06ce266c32f87950f5220ec3b4800f065a0c9c23689e511020762007c58d134205a41e083bf079606140c684ab06f2297c01382d7001e0d120e7c9a107c605a43a983bf0a7e0a9c0c6800e838f1e9439e826b134205a44d181c5038e06dc1ba843903ea05041b483c1004e26f20c8c0850dce26840b48975134625e407b863111a6073c4b38461066a087c11784f304e6063c02983e300ae12cc1df81850c9d063e42f875910ed021648689a102d225d44d18979133e0cc41ed87f308d61d640c286490802174c2e285c30d861de44cd8085028e10ac23b8433152502164bc897513461fcc0c2818f032226843ac816907b624344b98259039e1f940a484d3066604243be877b0e3e212c10f851f010a11e2200c97912ea268c4cf87f3030a268436c8169080210343ad4401934205a44bc899f0b0e36144ba89a30fe6061465d83db1b32163436c870d039e1bf433186d90ac224344d0897912ea268c3ac81690bb61de44cd83db0fe606140e787e50292063c0c8897304b209ac0e3846500b218c442f86710afa1a14416877b080213dc1ef88951136255c2b987fb0b511a161848aa114aa147a338c85f0a622ac41848a550a3d198e51584631642121c2b08535177a002c60485d90a162f1432689e114ae17946dc89a112ea37744bc8d4704d61bc420f8505186623e46678099049a25f44a88521126617b438b8d0b0cc510ce05484328cc7330c555832a8c9f06d41ba814904d61d522b9c9570ae515e639e80ef1266266c3ac885f02661e743ca876f0ed622ec41d864f0af117ae37887d70cc106f64d189a1133e0cc42f587af037919764d08641152e03ac539814909f200f44af87548ca7264c0e98b371866271a19cc99f0672219410846299326218c17846199a26347c18341cf9326218c17884e5000f073c00344df92ce192437884f50c3a06ac26f8a6a8c0f2ae434e85e98fae29822dfc99d0b7e268a2e8cabb12662a844bc864f133516fe4318327079605a407f875912f2136c1df85b5933e10d451f45518936154428945a5981214d453f43d98a42333c46c89cd1b3226742078d871bba330c55583d9122214cc68f819a8b2b09944a88bbd137115de243835485471ccc3d182a28ae30cfc0074559909625821d6c86108de0ac41d645559976333c29089b68a9b2c8447c413791f204da272c64909c914de38b84f199862aaa272c6f114f9136e4bc88b889932cdc5de89b8898b267402f815f08d912fe02c839088db1da43b6857888d31eac3d489a90e9109664b784c483af0f3c12c41578c92210c4ce8729129e0f344e18ac50ad6055c0eb82230c421eec3dc81210ac21b544d78955105504d632486f104b503de09a80f6888f166434f444390b6210441b4117822e1a921ecc7cf07b225ea1cfcb4b0ae22d2216fcccf102e047a16ecb2105ee0c3c4a88717013e1b220fccc1f0d4e3072099c0f7134205a208fc521136903de00389a31286194c4ba87d908d21d942a4409f9976330a003c00703c607e424d800705ba267c32d81f9134205a404f83e312ce13d437886e110c60e7c39a872706261d9438c80f7039204cc08f877f05bd0c4e22f88db076e0cb447242dd813e001c4d0816913ba11b204fc1f9143e128424d86f1000e196c16e81f90936268437880070cb61fcc1e683cb013e02244728967073d027e003865b03f21bc44d0816909360f6c2238b210a162ef45e2870d0c9a14d424b8ccf110e027c6858521136a278408d84311812176418b85e908a21fcc1e58d8519761d646dc8d990626044c6618cd712ee104216ec99f0fbe18743ac84f51566259c16e872f0992186c1cf86cf12de245c40d86cc8627126c378865b0db20614487831309a6158434b85d3100510466a3882311f5027e0fc8411129e07e424d89a102d21bc4003865b06621fcc3ac8ac7079a0f2c4218729013e1e043c384f50f92134c1a684db0292132432e87fc882314dc4cf41f9800e078c4c8800703f2264c4d0816900a626842a6833d12d9099e65d89950a1e25ea0fccb211322142c510826703f22ef447c84bf133e03bc4998d0b199e278452b85cf1976236429089b50862175c18b87bd139a1d6442f84431986335c4bb8d131a8e34b42fc8a65134205a46ee899f0e7a36e44c48325064e))))) (q (q (q (ReplayFast.packedGroup 6 0x25e44ba8a0507f9012602487a50f52259c4bc86e907be10e44a58821038e258a007c0070c5225d44d189a102d225e45de89731bba003c13f800700aa030c28a8d8507c6259c324849900ae133c0678d9700e20cfc24a8c3301ee2ef4005800f17521f0413f89e10bae295c4ba89a312e625e46ee800700aa030c65d85e5134230cc4be87bd02d2033c6cb83e312ce015c26785151b0a12646dc870d04d61bc4282841f00de2cdc04c81c51372258c4a88529010a330c52e89cd01b903de397800b17521f044f085d714ae32ec2f2897d0f7a268419f875903a619240b4870d1a8e24cc685845101ca2c841878951010a16b459b80870292248a072c849156d03766ee8d471266342c08f8d1f12b101c63ac8bbd0016003c5d487c104fe27842eb8a5712ea268c4b989791bba001c02a80c3197617944d0805301ee0cf4619897d0f7a192425980dd0e5e08bc3f4832d019e365c0b483e312ce015c26781d30a2a361424c870d1a8e217c499873d06c6266c68587a1068a114448b810100e2192436d8849136615844758121092501c6590830f12a202142d68b3701ca01c2080c73d10be259c3248259111605241b484d3010e1d5434a86cd09f2188c22a845b0202165a07bc9a102d22ef44b9897912ea268c6ee800f04fe001c02a80c307c6259c02b84cf00a6145412c8753077e29cc153822f01ba055c505899a81bb02b411789a102d22ef44b9897912ea3774007827f000e015406183e312ce015c26786e704d61b0c3788505083e01bc30681c5142a087c4b1800501b9033e4d08169177a25cc4bc897513463774007827f000e015406183e312ce015c26785150c92096402f80d511ca1d640678235086e1cbc111872f00be259c42f873d06c61e8448b88cd09a61d5436684f310821cec3bd812108a5033e4bc8975134626840b480d5177a25cc6ee800f04fe001c02a80c30a2a017c3ac81ad133609644d0805313460d140b489d30fe60f3c1e383310eb211ac1f1896700ae133c324885f0e7a0afc06789a3066209ac37880eb0a8200f41c440cf8e5e0d8c3d08917119a134c04386cd0cba092c134825d019d03762298222819f1f2c33b84b0818719245d487c113c2295c00585d7134205a46dc870d04b2351c667852110be24cc3ac873d06ce1e540f68d0b0cbe137c59b89b912a2169418b85ed08a2030c12c804912ce19244d0816900be161c45e88cd08da1a2c390845b0ff6177a061ccbb0aaa02146618aab1a26262425183cb077d0216619871680ab001c5de800b001e2ea43e0827f13c2175c4d081691b7225d44d18979133e366419883db0b0e11ac3ac8cbb1b0a01540a3842b071a30cc054873f07de02140de81b11336033c4c9408599762ea43e0827f1bba268c6a38ccf0a42217c49985ed07121e7468581130c2a1ea43d184511986009c35a8aab08ee125c68981c10aaa09342e6405592ea268c4cf833b12ea268c4d0816912f2267c2358055054e0cc43d780c30109033e421813881871f2445440859346282c4cd405592ea268c4cf833b1266342c4ba89a3134205a44bc899f001e2ea43e0827f13c2295c0038a7b186625f42aa8bbd0016175c65d85e50a42333c2f684510dfa021406186490a6a161c6c287f3079e0f1c23583db1b3236e46ee89730e1a09646a3805504ba060c0fd81ff0d2a0444269810102921f940e0817d0302026406785530ada2cdc126817e819f266c6cc899f019e1fa416e80a902aa244202ac9331a1625d44d189a102d225e44cf800f17521f0413f89e114ae001c53d8c3312fa155465d8ccf11b22ef400585d70bca14842f684510dfa021406186490a6a30242c38d850fe60f3c1e3875901aa0f6c6cc8db91bba25cc38682591a8e141407b8099037e05f40c0805503f607fc34a811109a604040a4888b01ba154c2b68b37049a05fa06ec7c113c2295c4be81d3133626840b4899f0b0e36143f983cf078e11ac1ed8d990e1a2c84067830f01ba1fa44a88b3701521c5c0aa85ac830724cc6858975134626840b48979133e003c5d487c104fe278452b800714f630cc4be85551976333c46c8bbd0016175c2f285210bda114437e8649010a30242c38d850fe60f3c1e3875901aa0f6c6dc89730e1a09640c1885f1346267c3ac816901aa1c3412c86990d2e0e4c533800300a9060e26981490fca070404c805482ff16544d241558f9602fc1cb40559a8e17d443d8933133632ec4d1899f066236645d48ddd00aa330c089844d03a21f2c430846f0fd901564998d991a8e2aac02a89110a26218423782a50499001e4ba89a312f2001a07bc9a1133e1bf41ed81690a0a02645de800b001e2ea43e0827f13c2175c4ba89a312f232ec52b85e50a42333c2f689331a16114442f80850c9230242c38d850eb203546cc8db91bba25cc38682591a8e1f940a484d30d320ccc34a869b0d2e0e4c590830f12a2169446c8c330e2e330c55580550656144c43082b0818719244d083db02d20714061885f134225e44ba89a30eb205a406a897304b21a6419986950d361a5c084813307261c040aa81f1147a1dea061c4d30292243c3f28a7a810b2ef4005800f17521f0413f89e10bae25d44d189a102d225e44cf8cbb14ae179460485871b0a0cc43ac80d508d60f6c6cc8db91bba25cc38682591a8e09ac37886e90a0e) (q (ReplayFast.packedGroup 6 0x15aa042c08507ba197c34188f7131a0c02042c0ef044a0864201404f92ce192439e816904be1d6c3f381c500b2258c1b383d10f521e8c27b891d117a233454e86e906d9003e005899f03621d6442f8007157605a43f3805904be1d6c0e283db028e1bf40ba87970c92098c2158331071a27ec0598a290e7e0d2c11e807f0f3a13dc1b184690b16164433f85f104b6212c065818102f222cc0a280a90421002e003800f009e264c41183511406377468589a1166a298c3eb864913261f6c378866104fe278452b8535177a002c60485d90e1a2ea44dc89510b4a0c5c0b584f50a5e218c17881351a8e0f8c61988690e2e36e45598167133e11441708d1f19762ea46048c3309aa1b1c38b8b21131a330c1f984d309761a5c689855d0d5101c632484d1057215ba02ac6f10b01013e038804f13421bf4324800f12ce001c3738759157205a41f187970662015402f80031352106c15a867b0d1e28ec4724055813214d45de800b1812176455d8b210a161c345e2864d13c2295c65d85e50e7a03f46ee89331a16217c02b82591a8e30cc02a897d17521ef4187845112a21c5c1f98cc30bea021427a86c7010e1f7c2de898d119a04243d040859a162ef43868653132a344c6968a65064a0e0c37e8db9133602640428d8510161c0c2278d3b1a3e349a038cd970a6a2ef40058c090bb2001c55d8b210a161c345e2864d13c2295c3cb800f009e1b9c3ac8ab9197617944d083e30e7a259c24c89331a1603f442f80570c9209646a38c3300aa25f45d487bd061e11444a8871707e6330c038844309ea1bc436380870fbe16f44c6810914d6245c3d04071975236e40b48ddd1a161c3432989951a2634b45328a690bf20c946c2838302b60c9c3e6812b089e0ad44d480991a76347c693404f9342001c55d8b210a161c345de8bc50c9a278452b8c3312fa0d0c0078053133e1bf407e89331a16266c3248797181236e465d87bd08a2029c4998d0b000e0d0c55d8b210a161c345de8bc50c9a278452b8c3312fa1e5c0078cbb0f7a1144038899f0dfa05a41f480fd1bba074c32486d909ca2cdc0dd871707e6030c470804e818736e4029899f1b3224cc4cd8d47013217d452a833b08320d14061890d0eb236a46d5824d08d215da061c0851b0a21ec30084e71b62368440583251a7e347c69540a797520c3c4a8871707e6027c06184f50de2215c2d084190cd60d3426983a50292029c4b640c3975205a46ee8d0b0e1a351c32989951a26093c68f84ba810b014c19d834506621f341af82a700e901c60038abb1642142c3868bbd178a19344f08a57186625f43cb800f00ae1d64499899b133e0fa40b48331026601c45d4830f12a20214604809f1a1632ec1f983430f7a114437e8d9901fa377432482591a8e36e43f9858708d6361415a89a90132030c22185590de2183c2898135019e13d4430846f072e26bc0858965030228d2067c95d1a3e34aa061c653132a1862038c3bf0db219240c288e1083d003e324800710be1d6455c8071000e2aec590850b0e1a2ef45e2864d13c2295c4998d0b01fa1d6455c8521199e192412c8d47001e2684373896718660d0c4be85ed08a201545d4830f12a21c5c16f809f1556344c6968a650bf20c941c1806f166e110c27a86f10fbe0a8453a400f801e2682038c99305e20d4422187d700e22634363407193261bc427a864904b2021c34889650ffe1fe434b862510a21b3439385a680df2c84285870d177a2f1432689e114ae25f46858ba9061e254438b82df1812027c5558d131a5a29941928db902d2074c6ee8049122a113c18c87670e0604ac3898099063e347c28d40558c921fac31988a480932c844e38738801f24cc6858ccf0a42001c1a185ed08a22aec590850b0e1a2ef45e2864d13c2295c619897d133e1bf40b480fd1bba30246a38db900aa36e44998d0b199e1484003800f068617b42288abb1642142c3868bbd178a19344f08a57186625f44cf86fd03a603f46ee8d4709ca2cdc0dd871705be027c5558d131a5a29942fc8a890092347c183405597520c3c4a8871705be027c5558d131a5a29942fc8a89122a1ce432981351a3e12ea024c713013234ec68f8d26801f1c345de800715762c842858bc50c9a03f46ee87591572217c099800f0dce1cf41e8891d01861184318821e801f268461989331a16333c2908535177a002c60485d9000e2aec590850b0e1a2f1432689e114ae267c0b48cbb0bca17b422885871b7203f46ee8d4712fa15540248ccf15762c842858bbd178a19344f08a571266342c2908535001630242ec85e50bda114407e8759157219246a3800f11f217ac1a8404997520c3c4a8808519862aac6898d1f060d003e6ee8d0b12a21c5c6618aab1a26347c1834007800e003c4c9886305e1003e0078975134626840b4804907c6015c14f8225043201bc19e88c713361f24454404980aa259c324800f04be001c4d0816912ea268c4b9825910be24cc3ac873d06ce07b44cd865f0f521e8c131804900e212cc0288477111607140a48963153901c642f800713421d6439e865f1266266c0b4897912ea01c44b181c50fca0874114844c80e326844bc885f000e1d6439e865f02d20efc1e5879504b225d44b9836703da24cc4cd80490f461ea44b3864913462a7446088bb08da226420c8a1a80df) (ReplayFast.packedGroup 6 0x17142608531006e097c0a3842b094e1f140ba838510be0c2403f80dd05ae0d1430a8571045a0d241724037808a2ef46dc84c1000e26744cf840f1b322cdc531899303a6268c4d08d471a16266c6c380cf197608a416c8d1f006e1e44125897900e20d0c6198b21016623e426389e10a4e169438b87bd07e6114410e424b934605cc4e940379336268c1148007133a2684067899f132605cc01b40dd9336268c209847b01ba018a118cd13041908a64d18007133a268419380cf133e266c07e8045000e26744d080cf0b8a170c298822912f2217c28e422993460c9c3d7831a83ff1b2c22883250bea1d841c181bd03f5042e0c181f081fb0a9c39640cf8216302459b8a630a6a066c5de8db91342267c003899d081e36644c981d31a8e268c6c384730eb22c8411288f913c2131c0788a570b4a0c5c0e780fd019d042e42f80450b8a170c2988c09166e298c29a819b177a36e44d0899f000e26742078d991326074c6a389a31b0e1d64112883b13c226fc4248b2111f2131c07885a5062e073c06780fd92f214846048a630a6a066c2d28317039e333c40b89cd1a3e07fa022c9a11346264c4cd804504c603f416b89db0fba217c003899d133e1d6407c40fd800e26740228323133d011642f89a11346266c02282d705b2276c3ee899f000e26743ac80f98796136c419403785ae0b644ed899f064e0d143f489d30a7a0fd401b80fc819f36e4067899e81e330cc38b40458c9226844cf8993000e267436c899b0452006400f80210216015c02282870ac209ac32087e9142a08c44bc859c808b264c02b80f90c922684003899d1336268c20986d9008a18b42b0826b141a03c2085c007133a268c1148cbb0f2236e46048b3714c614d40cd89a1133e103c6cc899303a6351c6858d87199e1d642908225021627844df89790bca01c42f68b21177a114447c84c71a3e07fa106c1b11a4e21ec0db820c8463276c4d189d3086e1582114c00713361b644d189a11326267c32483db133a0c9c2098169115a24dc3f18560844b02cc59081690796136c508410b9346347c08540b38e1a02ca10ec5f310f61b2c106c601064a24e20ffccbb1a1616942aa81b110f618040c1829b02fe14346d88761064a06b46938d131556330c6198716839717cc365887b039507ee0c18db103e307c418141d983060c0c68f81d883eb0a6c0f8c50d02fd07ae17e81d683b31b2c356817e83af361c4ce81b90e2a14340bf830304aa04ee30281bd081e365a088c13b022107466c581b8839f333c29085ec810b32ec04241c78632368a0dec80b0c0506e64058da2836f34b46a041b19a5617da0d6cd2b1a81066e21885d8832310c42eb418d8baa175a0c1cddd0b9106066ee85ca82ff377421d417d92ea268a0bcc4770c9d05c650589a282d729c44d0407d804201f2027c04f132d05960b4858682bf18ac4ce415b864e1e2a0abc6e511d9055637a899a828b1f642014143823e0ada099c43d03ad04862c48446823f0bdc205410194ce026434b841a80fb0064127812f00fa0402085cddd0a6a302421885d9133e26744f08a570bca17b4228819b136a236424b8a2482131bc42a8410183c6105449d40fd933e0fa413b40f789fe03b2053c99b0826044c12786f5010604bc053820c81df1bfc19440dd850e1852067ccbb07b1030e6998d350abe209c24840b382e21932053c2890461017e22885f4809f05940a187e48073157c31c863a805b32ec278402786ce28bc3cf400f82d2097c016400b92ce1cbc52040079342001c007899300160d443eb87db009e09ac180802700720f8c0b4805f0016003c4c988231346001c1a887dd14060d844cd405f80be238c4c6899310c619244b385fb09ea1bc44b18869154a2a7202fc99310c60bc2027c027001e264c431804f001e264c0b48863001612fc178404f85e21e4c44888f68073002c0078027000e264c41189a3133e0cc414b842b10020f8c2f181691406266c1a887dd1576156401c82bd058a0984170847704420f04459843d030205f405f821a8057016417840279342003c4c980070eb2110c1a887db0fae218c0058259014e1cf42f3802707ba0f6c1b588d30c42183c2d183b11255009e003800f13260d443eb87db0016029c3ac8443004e09ac180802b000e003c4c98a0306a2002c41189a30fba0d844cd402b818626340594027800e003c4c983510fae1f6c00580a70eb2110c067899306a205a43ac844312c2280c4cd87dd1046268c431825900be051c19884bf072200ac1b3815f098a1a3c23d802703d6013a067c0c30166052402c82ae8187264c2f3873d0eb2218c12c80b30942234c310860f0df2254c2d140b39326218c178408599860212053c9931406266c1a887dd1046268c1b0899e8073264c4cf816910c612fc178400f9342029c0b4800b04be001c00780ef1346098c01c85e303720f8c029829f083e14f450384b3068a0a0c110834b00fe2aec3ac83bd030205f406585c70be1029e499899a810b2aac689404f8eb217c442b884b08da0cbc347841304220294051892900c60e1201cc2590016003c42f8759009e001c55c86e70e7a05a428e80850eb2001c2f8884b1082002c00780ef1346192451b885710be259c39e893304c6096402c8a7706ce0f440f687a909ee1da43b6891d076226bc4a588210072))) (q (ReplayFast.packedGroup 6 0xefc1e5400190be00044d089a3133600d43ee82d905ae276c28e89a3000e26744bc8514806b192400089a1000e00d413580370b0100d632480350fd61d6455c81dc806f268c4ce832707c6266c4bc844b13ba0f0201ac001133626840b48007133a25e4225899300ae0f8c4d18327076e0afc075803d053a01a429f402792f236e40f840019342268c4c9899b000200d416b885f0fba00dc003899d064e1d6401380711066266c4bc862f097a0bfc1bd402790be00d43ac87dd004e20ca038c99304be07a430a87e900a221b2013c99300022684003899d0ba200d43ee885f0eb2268c4cd826305ae276c184825f006e25e403882e30512009c07d86c10e4600a406940719342268c003899d006e1cf442f89931336000401a87590fba01c41e5826305ae276c4ce832707a6187c3d589a880e32684003899d006a1f741e5885f13360c244d18007133a26841938413114e0d7411080b90f31009e39e8221048e04f4013836312ce1bba01ac00713362684000899d1346104c1938a1b0eb200d414385f11096055201ac99310be001c4ce899b1346104c4d083270002286c3ac8ab904c6077401a404594c6278429381ba806b089c108832e800300dc01a8d1f0a6a2cdc5318c09033600046cb8ccf1326074c6a38d0b000e361c4ce852108e62c8405989e114ae32ec2f285ed08a201143c885f310f62ef447c84c701e2169416f8cc30d962aac1928d130ec2349c302872b1b161c540c08db903ea075a022cccf0a422cdc531899303a602cc4f08a570a6a30240cd8cbb0bca17b42288d47000e361c4ce804512f230cc03881ea808b001c4ce873d10be259c3ee86ef0596333c2908b3714c6264c0e980b313c2295c29a8c09033632ec2f285ed08a2347c6a38d870b3615540d8887b0c0207ac42f87591076211c4208967097a347c39e86ef0c92351c4b98db903060c0c0bf850d1b621d8419286cb1a66209c02285a30e5e157c0c780c3022101c64be8554806b00d44bc8343177a00046cb8ccf166e298c4c981d31a8e001c4ce8d0b1b0e148455d85ed164236e422880b311f2278426380f114ae169416f80710f2217d443d8cbb19862aac6898909064a1d843028183053605fc28687151b161cac68f8d2680e3342c59b8a631326074c01a897915762c8405989e114ae2ef447c84c70b4a03c416f8ccf068614842f68451006e00046cb8d47000e361c4ce8cbb03d500d64d089a3000e267419380a51b7200dc01a80191336104c39e885f0eb201fc038839d0f22148422580011b2e2cdc6a38d0b1b0e347c65d853514c630240cd8ccf134630cc1f78bbd0bda11442f9887b0c02060c181817f0a1a36c43b083250d9615543ae8496819f1c344744071890e1ea44898a5b06a900d60528007133a268c4d0899b089614d459b8a631812066c0008d97006e264c0e98d470826342c6c38cbb006a0a1c3f78071000e26744d189a1064e1d6401b800110be266c209896f12e6033c1e5407195762c8405989e1092e046c18b81cf0aaa11440f54035800e268c4d0803710be26744cd844b1976148429a8b3714c630240cd86490002365c39e8ccf1326074c6a38d0b1b0e30cc1f78bbd1b7217b42288071000e268c4d0899d064e184c4d089a3000e26744cd844b03ce264c3f48bbd000e268c4d0899d1336112c29a8b3714c6342c108803502c60a242aa81d511d2125a0b1cd0b199e148429a8b3714c630240cd8007134200dc4ce8cbb18660fbc2f68451014a00046a38d871a3e06c443d83cb12e625bc6dc89a3064e1d643248d9710be1cf446a879f00161e943d386e90fa20ee430081d880e31fac0388b21016623e426384970e2e15546618aab1a26058a0f5c64910be1cf461987eb177a36e40b188f91a26131c29b40cf8c921cf446a81eb12ce1cf446a835d114e033c496855b0cf907ae005879e83bb17a4419416392ce347c10682cb09da1a64377864b0a6100d64c98051044e0294003899d1346268419387591336117401b89670c92000442f873d08261fbc06381dd0b861b0c298872f0016119c40281630c3e0bd417c84f9006a23520eec22712e625bc003899d0eb2192442f86d90ac20114298859f0796033e4b3873d11aa0d743cf85af11e21c82052c9a102d1024619281ea808b1ba4379885f0e7a119c41d81dd104e168a000c9931346001c4ce89a1064e266c06780010fba0b5c022861502e90116549897910be1472000c9a3019e10ac4c9899b04c62684003899d064e00dc209847b120a196c0f48001133a276c1da83a90089000650d87eb028e097c42f873d0eb22ae401381750fce02441088059047a00041e883630c66087c461857e8123051c12f83db133a1f140ba875b070a08441bf8279014a0a1c14a8090819f001c4ce885f134626844cd80cf0fba0b6416b89db0eb203e20fac97903e903760bf829a819f14d459b8a631812066c003899d081e333c4c981d31342351c4d18d0b1b0e033c3c88cbb0eb2148411289e1137e17942f684511b7203744bc807118662c844be8bbd0aaa23e42fa84c710f61c5c6618aab1a26242419281bd03060a6c0bf850d1b6206e46c5872b1a3e349a06ec99d02c9033e4d08007133a268c193899b082622b43898936808b0a1c1b28610806f264c4d18007133a2684193899b0826267c1ed80450b86) (q (ReplayFast.packedGroup 6 0x36a46d580cd1b3a0e6414640079a16266c3958a531a6634d43c8851b05f20ab439c40019266001c4ce80011342056c19387d28003001c4ce803d001e00d44d0816907960f8c155804d00fa26840008169007a0f8c4cd8007133a0f2c1558049025600d4431800f082620fc02282210bc501362ff89a2806b003c000899b000e267401e8993134205a41e583e300a60124155804d1326097c02b808b01d620644d1832f00690136026804f0a92268a026c03d000226840b48007133a04ac007808d13260f8c12f80571412050429e87cc806b104c4c9807f070e02bc3f485f1068a0a1c3e3400f800e267401e800f0c9200d443186f109ea1b844d081690092013400080350de200f427a852f134205a4007896707c605e40e08007133a012432480870292138c09583cb10c6266c02980df09aa1f3404d88231096268c0278784809b21a44794035800e267401e8035134205a41e583e30556152201ac03d000e26744d0816907960f8c155804900ba006400089931346001c4ce899b142204cc20985f1109600d40568857009901764d0803d000e267400089a30796264c029804f0f9a0a9c0b4812b06960f8c4cd841300ae003c4b382210c12061c4d487e9056603cc27c8178809f26744cd8413004201140c38344809b266c03f83cb02d2264c02b806305da0a1c02e82fb05e6281c0928983103a0c3413480ea809325e433740459336267414480f6807b00f402287590bfd01166858007133a266c0008759001e00f44d089a30092013453c8c3317521f0413f89e10e1a2ef4209885f107e24142df8b21061e2544293897d039e114421f85f10d3a1f5c6a381330bce05a40958db90e7a361c221884700d2001c4ce899b00021d644d085f1108e003c42f89c50886342c4d18a7918662ea43e0827f13c21c345de85bf16420c3c4a8852712fa073c228884b107e351c20985e71b721cf46c387a71976155402289a313361d6442f883f06c101166cb804f0f56351c4d18d0b13520fb405385f51a3e21ec022404f966a013c37686d50aca11d402183a5198625a468f84eb15561164118406986ce1e6c30f80590942245c23b88d30382183c2aa85a3009e095c6cb881d08f612fc3b882f3042e083c03f80aa809f0ee43e885f510f618040c1829b02fe14346d88761064a347c365404d800226844d180491336001c4ce816912f21d343604049801e00f42f38007133a1d644d083cb02d2217c30e86490de213d44b3872f0d1a012434e8ab30942063a024c96f12f223541b7403d8eb2217c01e89750fb220ca01ec0011326001c4ce899b0eb226840b489a3007a0cbc1318970807b01344d18d47001e00045d487c1166e09944f08a571812001c4ce81911326074c4d08169079636e439e885f199e1c34685896f12e625e426d8759077e16d430f8b21023e166c0788317039e0b7c5de84510ca6331466b81db1a2625e43248c091b0e002c3d386e918660ee402485f5121200f2026cd47001e259c324800117521f0459b826513c2295c4d08007133a264c0e98169025636e439e885f199e1c346858d87009a351c50880071b0e19244c98001134205a44ce812b001e259c1ed81011a162ea43e08b3704ca30cc53789e114ae25f40e784510e1a13244a8871705be17d443d806e809b365c0268a111a1600045d487c1166e09944f08a570322264c0e98b21023e169418b81cf08a203c416f8d471812003c38680071b0e26743d587a913522ef41ce8653198a2aac6898d1f0419013667283670c3e10d45de81011642050c08f80f10ca230cc16f895b0bea21ec03740459b721eac3d489a9073a0fb43658325037a060c14d817f0a1a36c40dc8d8b0e560214693403d8a5a21ec048400f800e26744cf800f06422682007c00f10c6267c003899d007a1f644d083db02d20f2c1e9403d9346003c4cf8001000e267401e89a102d20f2c32184db026900f600080071336267c4d183ab133a104c007886313420f6c0b483cb0266136c1ac807f077a05941e98765087e1f742f8884b05da0bcc10d812f1305003e4cf8007133a003c19089a0806b007c104400f801e267c4d087d910be0f6c0b48007133a0f2c1e9400f9326267c000899b000e26744d18413001e0fa44d08169079604cc0298035003226a402081c1030e0b341678197068a1f2c07e845d074a1fa4503843f007a0e04026837c806b266c4cf8007133a264c4d1800f13420f2c209835900fe05a426d83e9055628441d58133115a217c41987dd01fa00d44cf81690796136c1f482ab109617c201ac78505da14543f482fb05e610fc40e804e801f268c4cf8001134205a4003899d0796136c4cd83db10be333c1d58ba9166e09944c981d3081e36643868d0b1b0e14843ac8db9077a351c55d8b211866047c384804512fa17b42288035028e10ac00780a913ce03e403887f4806b1c5c04f82df1556344c52c4001800225d43ac82ba8003001c4ce80350002268437886490db215842e185c50a6200dc4d1832707c605a427283b7054e1ebc4cf89a309ca0c9c4cd817300f100d60008007133a266c4d1841313420c9c37d8759006a01a43ee8857006e182c4cf40699436181a01ac9a3133a266c20984e5006a1f7401b899f02c900de39e8688806b268c27286f102d219243ac8863133a0c9c3a280ef07ba) (ReplayFast.packedGroup 6 0x33c4f08191007a034c41c89991a8e03e44ce899f0932365c4c88d851b7225d442486db197603a408c81171156157c33481b3166e2ea4685870d023e050c2938651186617943de8d1f008602ea05ec0bd0eb2266406989a1067e265c4c8803d01f210d44ce86db02d220e4077884912e625bc4cf80f1095a25d4042822301e60aa41a280eb12d210b2075c99d065a267c39a899713420f8c442836908b60b0415189f9053a1fec12f8830817b125422f8765010a088c39388e5035e220c31080bd045e03ac4c940fd831e1d6442f873d129a068c0d085690ace21ac2d140ef933e259c4c88849133a25cc4b780f1132e10d40808991133a1b6c4d0899702d2267c268884901fa0cb43108759092a120407740fd933e259c4cb89a102d20f8c07f80fd132e26444ce899f09a2259c4d0884904461c9c07988850e6a1d942cf85b3090226ca080c18f0eb2217c39e894d03461a642b485670bbe168a077c1cd01dd03fe32481170d3213b44c9805706ad03f64c884d10c9221244ce897312de03c436d808502a612242c2860d0b3e15ec361866d09a503e64c88473007a26640698975107226744c884ad0832269a07bc1170ce503ce0b483e3062503c61a9899081df05dc0ac822281d70f8c0a740d395762642062cd1f0395030e4b38273024600ea042c085132102f637385311426234c23e4085890a056433289ea807b264401e88391575017602e8d8480e30dc43f2404f928206da026cd1f0361012610a8c088077267c473803a808b1aec0bb403d807a24cc4cd403d807a26644c88849008a106423989a6808b25d43ec82c2807b01244cc803d1866267c0228997009e1c344b384f510c6009437386f1132221245fa8b1f0a1610645de80cf17fa0a64187808d1752122c48686df14aa10bc05e81e1040a14e42cc82370c620132027c9331335013642c8692808b24cc4c889a1018a01244cb804f1b0a1c3401e8b1f0a162fd404d8cbb18660fbc6dc8999004a09f44cd8d0b0832347c0228bbd0186023429380850f7a11440264049809224cc4cd4049807a03146dc89a11332264420c80491b0a01c44998d0a80e330cc23880d31026347c59b8993163e142c5fa809b19760fbc012899f0932365c6a3827d1322265c5de870d04be033c5fe8a2d130a25f4187831d0f7a2ea4038845114aa072c10285550426015c27140d3808a264a024c5d11341011668f8b1f0a162fd404d8cbb18660fbc012899f0932365c6a3827d132e05a412f8bbd019e28b44be87bd07e611440d881cb10f634cc69a8791006a0a441928609035a107c022403d933e26444cc803d01a6106458f850b17ea026c65d8c3307de09f44cc89a11b72031401e8997177a033c516897d0f7a30245fe8c110e1a267c4c88849004a259c43184f50092342c2288d1f009e3614026829910260c3c0fc8ba90916243436f80bd03c1034e024899a809f1d643b1404d9976342c1f984f5133e259c0b486f10932365c6a381cb082234cc69a8791005a20a414883e30a5e18240da84730aa21cf446483fe8093212409c837313fe1234370403d9266266c4cc80c51866265c3868bbd1266342c6048bf5163e142c0678bfd182201344be89a1166e264c6dc80251322212468f847310ce2aec3ac844b12de23ac6c2803d009e1a1c409403d804a2644424875911d62c7c2858bf5013632ec1f787bd08a22cdc4c98c09133e12646cb8d4719860fcc52e803d039601246998d350abe2ea4413881f0242122c08e40a59322153c05240c59332264442489750765030e4c889930aae2cd458f8bfd0166265a05ec72703921dda01ec99f0932365c65d850f03b6099c0d881cb10f614cc01a8d0b007902ee1f981fe815718cc31b847e815305944d04025934200944ce8999132e264405489a3079605a426d8aba815326442208998814f1bc42a540a582ba0d3a023c1bf0492040a012c9a1132221243ac802507ce11244d18839133a105449287dd133e265c1938613120a0ffc32d81e7133205a40af8723014608441138ab2804b26443ac8a111322266443380a513461d644cf8997133a20e44b789a1064e05a439183cb11ba057c1df828b014602dc42283e1079605a409789a3064e264420a8993133611cc225845d06360314028802500520654023899110921d6437585010d4607dc2f085dd0b32029a023c193033209440f981a70c12207402380bd01760baa053c8f50b2102964c884411331013659b8993163e142c5fa827d132228b4557804d016607e449f409f9b321d82031c6590d8d01362858bf504fa28b4557804d016500165fa8b3704ca2ff46088993163e018c409858f000a0914083830a810b2fd44c2808480c709945fe8b1f13223044409858f03f2018a04dc27d0321024632d81e3010d023658f827b1321022e395826f128d01265fa8b1f061e25240248990806b267c6cb8034810b276414788ca8093270408a804880ff25e407f407d97ea228c3c789490d56140a03bc0770e5501e66c681c680e3041c1cf83ec80df06f430284991b3101a6388890d1751018e0d9830a80bb103c43c404f8532204c18e804d820e0912024cbf50a062ab418a4045805a1d4201ecd13064a349c0d640358ec2126401a400f9a3e366469381b7064a1d84302800f021500d630081fa801f36644cf8db11b66)))) (q (q (ReplayFast.packedGroup 6 0x45e3ee803681b72acc01b402f85d600bc03287b4813b14c455c803880132594004408f813a032406d89ac80db023c036820080030004002401b8046007c00d824f025205a41008a48822b2c8409b411192ea2662019c0331351042e1e5874a8213267420e81de820f15d409f40fd933a12d40b7400d882a003205bc8dd016e057a000c001133103de193829281371d8404d4069936a251403440cd933a361406680fc819f36144ce8ccf05be1b2c192870f128a349c39581d100de01ac07b80c4814f023406780a681ff2664000899680e301c44da863501a601a6034804f01fd022e3b0860500d603140bf808d014e36a46d580cd0e16138404541038f92164a052c7830b7226d204dc09b0e16029207cc09b014b029407c4101933e366420780fc81ff21ec19280fd8c021d84035808d01f305fc062c30314da0a6a061c0c50ec236a403780c281ef05fc04680a70932366438540e593720392018c99d079604bc018870481e7217c3ac88430f9220f2078c7dd0fa9001e2908d0b128e001a077c5211289017604680a700ba1c2a075c81306b60392074c7610119017602e8d8681cb260443f8aa70b1d02f6365804f0a6602f206ec76110261022069c6350a21033e2078d970e1503163b0860500d60a6c0bf808d014e36ac06682c90e15030e046809b01b902f66858944814b36b405240699a3e01a2031c99912ea018a05dc50b019e265a059c99714c61d72053cdb313e102966d98340813736c40c0408d9b6227c2042cd8b0b7501c66628a5c80d736e40c140698ac606c2026c451036101160268044801f003c4cf405580aa2662026c02d098d010e0168bbd063a131c4cb89850e1900f629880388077267c0ba8997053e0ce201cc85f0c6e20ca016c0b3132d003e4b3803a800b00f400281e31322266422089a2800b0014499899a800b26844cc8991000a002e4bc8aba800b026c03585211976001429a8b1f0a1630240cd8997177a033c4f087750bca00f404684970f7a333c46c89cd1332196c4c8800f0e7a00b401c8d97086a351c4998abb10ce1d6442f8db91a1625bc1b381ed0aaa1ea400580690dd21b0c1dc863d156218346c380c4807300b44cb8164805b003c4b3802d133a26640028991157602f4077402d811a265c4c88005133226740b489ef01aa0f6c198800f12ce026c239802d132e259c02189630832264c0e28071080d00b642480e50a46228405d400f933e003c0b28996801f02344cb806b133e264400289990db626740b489ef1b0a026c2908cbb0a6a2c7c2858c0903362ef406789e10eea179401e84970f7a333c46c89cd1b72351c4998867154221242688d0b0fae02142aa804d10f626744cc800504b236146cc806b007a264468f800f1a2600b4089863302ae0e6c01c878f0395026e4c88441133102364cc89a30882264201ac997177a00d203fc75901c901ae4d0899100d620e455d406b80fe01ac4ee803c80d7265c0468057000a05a41f1807f0b62267c189803d11b6266428a899d132221244b3821901fe01ac111875902b1023603f899702d214544ce85b1133e00141f18313007a26444cc8849132603dc0f1806a80ff26444d187d9133225d4526404590de1c3201ac70d11bd009e0d489a0804b2acc1a84005804e267c01e80250cb6266429581e319762c7c2858bf5013609f44cb8bbd019e28b42f285cf0f7a36e44d0899110921d641e2885f11d61cf403f81691a8e2aec499886712de342c22880051332264455d896f10ce26844cb8025004e267c01e865b0a56078c4b3816910be01fc39e875903ce21241f189dd0ea6236c053832d0966015c01d822701ca2ac4276859f06ae16ac35081f7034a1efa002c555009a00d43ac8027133e00f4012865b133214ac0f18967186630245fa8997163e142c5de80cf17fa044c0528004806b00b4689804f064a0cdc01a8d8502b60f2c1df88d50c3e23dc0fb85990b3e1acc55884ed0902011430d40279342265c1ed8db919762c7c2858bf5013609f45de80cf145a17945fe899113322124012803d0eb20f1442f89a300fe27d40f185cf0662302461987bd1822351c41d8abb12661f744cd8d0b080e114468f842708460f044ee8555036205a40b287f301aa36141e7851710f6204c0168d131a4e013c007832509320dc40de8183004e36c40dc8d8b000e1cac0468a9110e5029e4cf8967007a196c4c88993014e29ec08481ab04461e4c3db832d0ea5029648689910dbe122c01e865b0de2042405281ab0d6101de0fc8076807b26444cc803d078a268a034c49d132100160128991182200140348812807b034c41c8999007a25d44d089911266266c239844a8087192434b85990d6d00f6069899912ea2644424899d007a12b441c8043113210641ff40bd932e10d44cf86490c8e030c36189aa808700f44c8899d01a6268442480430b160cb4198899f11ce15ec44c841712d200ea035c9970c92259c4b1864703560714135841f1325010e4cc80d3107200f44c889751342010c0358473089501ae4c888490db6266c26e87c902a6111403540bb8dce264442486db09ae235c46985310996284a021c03d13322644424899d01a625cc4b780f9133e03c44cb843501fa00f44c8899d13321b6c06989a1132e05a441c80f901de267c42483e3017a2c7c2858997177a) (q (ReplayFast.packedGroup 6 0xa1c3e387590be100be07f899d016e00140a38083040601dc36f8005028e03fc4ce8415134203dc536875910be17c436285c70fae00bc3f489930df600ca05bc0b714da215a05bc0b7133a078c32d889901de036c4cf80a881df079416b896d000a264c3f4809a8153265c05440b7933a001407f870680ef267400280ff0e0e26744d0899700ee277448040a783ca0fec3d7834480ef14846678c3301fe057465d83ef0bda1d640ad8bbd132e078c604865b1a16361c5fa8d471a3e052c516897d0aaa036403b887b0842036c4c98007164221242458aa107d603bc6c38d470a4230cc07f815d07de17b406c887b03c630245fa814b0cf21d644cb865b133a26841938d0b099a15844b789730dd20ee43658325014e1cac69389450e1e204c60e87ad079204e40b480b70242292203bc99f1a3e26846c3899d1a8e036443d8101064a1b2c3c881210211001e002899303a62cdc07f8bf50cf232ec6678d0b1a8e23e407280eb009e349c3878325014e01dc00340db8df6036a0a5cbbd016602ec59b8b210df600d42e18ab0828f001412741439976034c5028d0a814b32ec3a789331a16029406c40f993320d442f7885301df1f5c3194085977a02cc5d4808481cb011438780ee810b265c5de870d01c901e603c899d1b0a1264037808501f104ee3f08a06827322343d2885d0c3d029e6c3899d03a204ec053806a825310643224125840227d4105405b83c6016a02fc3f300bd043e10f8859139103ee07d810f11f903f64cd80fd1341048600287131339044e0f187c9028a2a6c4cd403d933218fc2e185c50079040e6cb899f133a361424c8164817b1a0405e40d99a16347c02640c98eb20492032c0650b8101564c985f110c613d442580550a8a27a42a340c793a2003437b40b182461702056c99b13a20d1405682108137212c4248160811f30cc40940639a4e1cac04d40558da2146406540358de2278a000c03512d213d4031800113321bc44f18561091e1cdc49988591336089c09f89d0806b218c4cc86f10ac2195c32a89e3091e051c081899a8067216402a401b800a04cc000824f0106024c10880c91a1605a420c81550fde0c14019801b00660f1c0028155060a10643f781330126084406484b31a1605a4094803503de050c030813d011e0e8c1d3888f01620884282403582f6000409483c7000a020c5fa8ba90f8209f40c68419186632ec1f780fd0932307410281e302263024557897d0f7a32ec002808308321f1c29082110966351c074801d13521eac00281330eb212cc0b4873d10be17c430f8a6d14e604e416980c705aa1f94090814d0295006e100806102da00d40118239003500d60b4800502da000420c8083049e080406c889f18121f1c0998c33006a093c0b4843f074e2074447819d01621b8a01ac1391a3e026401a416d849e07044bf40e987e6361468f809910e21b2c43d8325019e06f429e872501d100ce0008005010610643e387ef02aa093c5fa8ba90f8209f40c68093096630cc65d83ef0a4208440648d851a1605a46a38033096e347c04c816d02e21d640f7813d14da17c20b8cc1d040a078c0898c09155e25f43de887110f6033c29e887c82db0c140998001049e020c0b48419109e260c10081c301b21d1c1ea843f077d03260b4800108320f2c097828709fa0014041824f0066272a049c00101260034002409380e6001203dc8ef120d01ce000841903ce055c03d82050192342c127813300e6127c0498c331a3e302439e80ad060a212c0b6801d013200d20b6c75910be04cc0b48609044204344d483c70f56023c30f8504806b00045fa8ba90f8209f40c68cbb07de267424c8d851a8e09fc516867912fa1ef4438887b0242365c30080d700d62c8404680350ec2163c204412187b60dc406ec42710e5035e3ac8cbb1a8e23ac035881501ba0232056c1e700e602b403d8419016a035a074cd9701d1047e08f812082cb1804074411f93261bc408f40e981d201aa062c1e5027900be01782e680d701ac062416384a6149406840bf817e26420b0c4a5132103f607e8004808b01144cb411189b605f2062c111018905765de8997000228620adcbbd132e00045fa82c6822304440bf40f7822203da04dc1110135033608880cc81f3044407c408b8222022a080c1110201033e08880ce80d304440344071822201c2035c11100d5030e08880c280c7018c4d14159822205c20abc1110749054e088860a829f04444d34147822211320a1c11103f905060888904827f0444333413d8222224a09cc1110c2d04d6088842c8257044416841278222101a092c2bb134503d608880f481ef03dc4d140098de60022091c093139d04864c986f1043e13bc136849b1235047e4c984e902c21a3205ac0b505d5044608887d910be1472018c99d082a0c9c093816d006100be049802e80630014127803081ff03fc002411d850a084208dc99303560f5a08cc7d7071504361278169097216da02dc019003e008402d402d93262cdc0e9802c816b02d40aa4011802224cc4cd401194da004400a810d134612cc00b86170cce12d432d89f702321d4c4cb411992d229b40088015021a268c259899907820f744b9896f10be1d644cb83db133e23dc39e85990f3e1e9c0fb836309da186c37483f9101104364ba8998817f0c1405f810d0195) (ReplayFast.packedGroup 6 0x266c0418419133200fc6c28997000e0bac3fb87ef060a17c4145875f010a011c4c985fb004a093403c408593420f1c07f824f1266266c0998083083200fc6c280070962136412181bd04020e3c03581310b060234044809e80f336640b24077934210fc1e380ff049e24cc4cd8083003610641028129024608fc110823b0e8e21d417540739266266c4d089dd05520e9c09f40639332268419880ff049e24cc4cd89d10106265c1f18169003610644598111148a277429e812305b21fdc2f84045829224cc4cd8419133226844b383710122055a014c01b048a00a4002824f0082266400d8245000a03ec499899b0106000c35581f9000e1c443ac80cb10961c7201dc7dd029d00e60f38933133613e427a8281132500a600289a1079a006c3d68997000e2434008402380f2366200dcc33003500764cc86f114da29f424688368037001400e80ff049e24cc4cd89d1010613d44cc86f10832268401f8997000e006c4cc89331336268409980ff13a2020c4318419132e0cc41ed8021016a008c2ac830500b229b453d814f0256196c551842301b9008e4cc89a1132e0f6c1988933133604cc0b48083083202d42ac830514da053c095865b1546108c213881d0369006e4cf89670dce045c05a87d50fb6044c087822709421bec53d8073023a006a010c7591266266c4cb87dd05b20b5c44c83450d8a05ac014809a803b001407f8bf502b62ef459b80b3145a25f427d89930046007404c800700420e5c499899b1a1600fc6c28d4703a600e4604803b008a333c0e789d10aaa036443d860100ee02bc04d8d1f19762ef459b80b301fe2fd433c815b145a25f40038021003a0e5c4998d0b007e36146a3806280ef32ec5de8b37016603fc5fa86791326074c499899b0106056c516897d000e008400e83970832342c01f8d851a8e0d1435f8d1f00c7035c3658b2100ee0c940728062808b264c011801d013200e401d8bbd166e02cc07f8bf5181219e44d081d31266266c041815b145a25f427d800700420e5c20c8d0b007e36146a3805313a20d1465d86bf0f7a347c438887b0c0201ac06b808d164201dc3b08045081100ee6cc8993010a00ec4d08052807724cc4cd80ff010610644d0899701461d6421089671266266c20c8999000e00cc486863109061e243bd877d06aa212c145803a814727441a2809300360a1409d408581fe2fd40ad8bbd166e02cc27d8a2d12fa073c01c8c090cf224cc011801d01321484685803f1b0a001c6a38d1f10e221ec65d80cf1026021407581f90d56243403f807680771f744dd82e4807324cc4cd89931332268401d8d971b32054c1b081750fba2a7c11a8421007100ee499899b1332268407f8d1f1326098c0f1847103a62fd40ad8bbd166e02cc516897d09f6008c00e8099000e00841cb84191a1600fc6c28d470146333c01d8cbb08421ef4438887b0c0201ac0468761064a1b2c1f98813010a010c0198b21044e11cc005813c814724cc07f8d1f17ea056c5de8b37016628b44be84fb0046007404c800700420e5c2908d0b007e36146a385ed10e221ec300806b011a1d8419286cb136a32ec46c40939266266c16c89a1132e024a050c0ff049e265c0f184770466182204bc0e101c626645de80bb01662c840558b3680f700cc4cf4061884200ca01fc061007e281407f899b082a01ec16b834512da0bbc002403f807e001203dca0513420f2c07f812f064e266c20a8997000a020c12784a9018e1fbc03d820080c303fc097841500c2212c04b85090142212403040a19322093c3e180ca812f025c030884b140a26841e5832713360a2448380b910921e644c8409793420f2c097899702d218240cf824f0009018650289a1079603fc097899702d20c9c4cd8415000a020c12782010952067c04b800501fe28144d0899702d2042c09783cb049e067c0e1899b0106105410080a113a20c9c3e180670486028c3ac8a0513361054003889900c20a2c26188108147264c4b0889914da0bac1df83e10e8d025e3048289120e23bc07680f105c901de2a6899080bb26840a2840506a1013600280ff049e2684089875910be20ca019c00708c2284a018c7b10c0a0174035402f90e2013404c83f30bfa204a016cccf1976148438780bc804f29b401340118c120432006c8db141e28ea003c0ff000e26744d0832702be00140068147006205bc051801101e603f2003c0071266266a003c933133226744d080050106105403b8a39016e00bc32d81e5000e29b418886c7132600cc06887590be1001e01781e50cb6267420a89a1016e01dc0028a390106036c4ce89a1064e02dc07f8415005e078c3a2865b00ee001404181470d76001c27a868d0482001c4ce89a1064e02dc20a802f03c61d140f2865b000a01dc36f8083028e025c2e3882d0f8e1afc016811a812f025c4d084b4812f25b404b899f0151036e18886c7132600cc06887590be103462e387c70d7e0a1c1a587e902c500b6143834b0fd20342003c0ff133a26841938c3300ee1b7c590850b17ea09f40c8800519760fbc017802d145a173c3de81e3181219e468f8d0b1b0e351c4cb8bbd026e163c1f980a510f6001c4ee83c2812f089c559845a8067265c4ce8327000a03fc0418147082a04b404a809704f201444b6402f933a10544d080b7000a020c07b8a6d005e))) (q (q (ReplayFast.packedGroup 6 0x1c4cc8003000211842108637001629b441f80ff17ea056c4cc800518662ef400084210006002c536803d164202ec27d8029102628b44ec81671266266c041800708c218dc42f8d1f0d8a02742f885c5109600240aa400b803a00a44cc80051866204c499899b0106004400380030002118421086370e7a217c68f8967083205740ad800b003a24cc4cd8345000a24cc4cd80ff13a1002e009800b002a079c131803902b2053c6048119100e20141968a4b043e18cc00789d904ea0f9418b816700120ba2005c0130052204c0008007093224cc4cd84191a16268401f8d8502ba056c4cb8d47096614fc0a08ccf181232ec3878a4b0a420fbc4ec85ed102e01a46cb800a80130a2c00440139266266c20c89a10026031200ec001000626641138060802326844cb8168801324cc4cd84191a16266401f8d85000e351c65d80a5121a1484318848310f60ddc1aa882d108e1e9c3c48787099a033c00486d70771000668f8d4700421e444998d0b197600a400289970002264c619881301fe2fd40ad8bbd166e02cc51689d907e61b2c192803f1b0a05741f787bd00be21ec11e8003000e24346cc899f019a00c4294872b019e349c02b8143002201fc2818c09022900060108791003232ec6cc8003005224cc6858999007e36140ae815b000e351c378886309ea347c00081e3143a30cc604896f12e6204c1f78a4b13b21ef401783f310f61b2c192876100de01ac046824d075a2a32000c003133e266401089a1132e0f6c19880051266266c20c805d12d210ac00e814f0fba0b6416b89db077e008c4cc8933133610644cf8003000a008400e814f0fba26841988863132e123441f86b90d7a0002011caa302361f940c2401d90c603fc499899b083229b443a801d01f20192010c933133626644d0899f0662000c20c80211326008c02e89690856009432a80271332000c4cf8021004624cc4cd899313420cc402e89690856009432b865510c613d437885430fba22744024027829e29b437d88f2804b264c4cc86f11266266c20c8a7d0076046a011c003133e00844c98d1f02ba32ec07f8bf502b62ef459a80b3145a179401489d90f7a266437888fd1b3200fc6c280071a8e2874619896f12e6204c1d6874f014a21ec300806b011a1d84192802d004d00864cf89a10dfa00144cb801b0006088401089a9000e24343ac87ab1515008600d8221004626844cb899f07b600140b4850501be0082011c15d197600144d0899718660fbc01480ff17ea056c5de8b21017628b44ec87bd133e006c110804b0022302429088131266266c04183db1b32342c01f8d851a8e04dc28181690266093c0208505017e09a412e84d900e100464d0899707b624cc4cd853b00210086499899b049e22d2008c175153d0036499899b068a01d2001c85f003624cc4cd8419133226844cb8007000a1d6400686090022000c4b386e70e7a002c0108005001a000c0058d97000e126449980ff02ba2fd40ad827f145a00a44ec831719761ef42908d0b134200fc6c28d47012630cc40983f30e9e0364034887b0e1e040c667832500a612cc011402193260bc408b84a110b200841ee83a30742187c47b81410f46167c08f402180b226644d0899702d2006c48780a1010d002e00d89970c1203fc127893313362744041875910be26644d0816908320cc41ed800b10be0082005c02500da0dc40228221024e264c536800b106a28c2012c999036a1f94015400382ba03fc5fa815b04fe28b401489d9062e32ec3de89331a16268401f8d851a8e267c1988c331026008c1f9832501b221ec4d08997133e0f6c6cc80050036003400883c701fe093c499899b13a2020c42f81691752106401f8d85000e351c3b08031019a01bc035808d1b5236ac1cb8095072a000c533872b00420d846048c33008e009459b8b350a0a09a412e80df0e8e041a012ccbb01fe24cc6858bbd000e26e403e80d31a3e349a011c0051332268400d8997001a0044499899b01fe27442908cbb00522fd40ad827f145a2764685881307e6013c4a280d30e1e140c66780730ea629b4005804d164230244ea400d81fe2fd40ad827f145a00a44ec8047007e36146a387911266342c65d815d01fe2fd40ad827f145a0c5c3de805f10f60fcc0118005133226844cb8c33001a00fc6c28d470f2224cc6858cbb02ba03fc5fa815b04fe28b418b87bd00be21ec1f9899b0832093c02d8c090032274429083311a3e1b2c067832500c6009403986350ea6140c00589d68047040c1928d1f0d95003601f8d851a8e1e444998d0b1976057407f8bf502b609fc51683170f7a017c43d874f07e6266c20c8005049e016c60481050032274429083cd1866008c59a800d00c6347c067400d800e14844d0899702d224cc685803f1b0a351c4cf8d970932024c034870f199e0f8c29e800c804703fc5fa89970e1a2ef45d489b91292001c4cc89a1079a14840028cbb02d224cc685803f1b0a351c28180d3009e0c9408180d50222018c0058ccf095e2c84296862705b6030c18f8022808f00a404740258f22007c4cb8999134205a4499899b01fe2744198807308d601dc1fb80a70cb610fc53683c7049e04cc04183e300361064685803f1b0a001c6a3807905e60bec0338d1f135a2074100808b008e06246cc899300aa1d7c01240799266) (ReplayFast.packedGroup 4 0x1844cf4009800203fc499899b083226845fa827f0cf230240f1815700920812003c933133610644cc822f03ce00cc0a7899e8007000407f8933133610644cc8bbd17ea094c36f8b21017619e460481e3040e04d2000c9990012264c0018001000e118400589990012264c43184f50de212842a1400b8a6200da004c00b1266266c07f800901020064003899900060004230801b08320014373800f0fb614c42448633044e00340018999000e000423080ff1266266c20c80810fb612243738633000a007c00c80111332268419e8017002a000c003800108c214c40ae8cbb18660fbc0148813121a1264499899b0832342c01f815b1a8e20b450d837718120a2c52589d90f7a14840744011942217c4429884b0b82147c033812503150036006896d14da17c442980b0801f057465d89991342001461983ef0052204c0038003000224340058933133600240408791047a217c68f89670832342c01f8d8502b6351c28e8a6d001e003419e8a1b1812292c4ec87bd07e621c4365887b064a040c04480110ebe18c4241883b06aa1d0c0a8876913ca088a008c99900060184000400f9332000c000822700c10036009800c8017217c00389990006000423080ff1266266c3ee82d7000a1b9c00584210001002e10f8489044e19d4056400990be)) (q (ReplayFast.packedGroup 3 0x11cc5904007981219e43ac80030fba2ef405d83af0165000e0028933133603fc041800117ea002400180e7000e24cc4cd80ff010610644d081e302ae085410240079812025c33c4003800a24cc4cd80ff0106000420c89a1177a2fd40018849164202ec33c8c0903c6055c02482048007000c53687590be1000e00080ff133226845de8bf50016001c499899b01fe00140418003000210644d08bbd132e2fd40e9800d13321bc4499899b0832003c4cc85c30a62116a007c0350ac2053c32b807a801b2cdc05980430cf22c8460481e304be04d410a822b027a26c402880af01821152005cb35016619e460481e301ea) (ReplayFast.packedGroup 1 0x4cc800300020322001c17d0003000407f8bf5000e000c002800101fe2fd400489991266266c00187dd06a2054c01b899e8013264c59b81d30086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000008040000400000000000000044010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000008040000400000000000000044010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000008040000400000000000000044010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 86, 90, 154, 174, 183, 205, 207, 215, 219, 234] 0x4000880a000008040000400000000000000044010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)

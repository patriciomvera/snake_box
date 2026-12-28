import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2984b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121892)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac678cb)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1742d84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x16626c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4e89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12781e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe9dcc252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b724c)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5b036)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee35c63897)) (.fork (leaf 0xd619c31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac5d8ab)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x120810)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6584f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc35867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xced96242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xca18c22825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba16c2a853)) (.fork (leaf 0x1422644b889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf7de825a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e234467851)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0xde1a433827) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12b8a6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xc21742d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10218428821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10a139) (leaf 0x2023f44087d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6b056)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12581a)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcad8e240)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19e27c4780f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcdd94242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0xea19431825) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe17c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdcdb224a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11d88a)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x14624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d8aa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2644a893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (leaf 0x1b62744d893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc658523e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742d855) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x1021842e851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c440871)) (.fork (leaf 0x1722844c889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xea1cc32855) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdfdb824c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12c828)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc9d8c240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122814)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0xea1b434865) (leaf 0x138840))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439855) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12689c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c2344668c9)) (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee19c31847) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf0dda256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe619431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe35bf37c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744680d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742d855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x16625449883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1181e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11a804)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c32863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21d432855) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf4de2258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1b432863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1a233c668cb)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcd593242)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xea19431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11d80a)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12d82a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c1b827)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de33c5788f)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd159b244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea5cd252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842f821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdf5b736c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6604c)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e234466851)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c23827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf25dd256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x101147) (leaf 0x120890)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1322240c809)) (.fork (leaf 0x19e2444788b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcf597242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac728e3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x129822)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x10115f) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a433849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4e01c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe619431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xff5f725e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x123816)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139842))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1d61b43584b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xc217c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdb5af24a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f4768dd)) (.fork (leaf 0x2022043c841) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219431845) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c678c7)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1025fd260)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x420740c815)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xce595242)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x13225c4a889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xd219c32829) (leaf 0x13c848))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbf57723a)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf75e725a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021c437869) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1bc34867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12b826)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc6d8623e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc21742d84d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1a228448889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd259d338)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021842c821) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102139) (leaf 0x2023e440879)) (.fork (leaf 0x1b22844c889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdfdb836e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd9dac248)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12c8a8)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe619c31823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xca58d240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1308b0)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3382f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xda1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe95cb252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x10c15f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdedb624c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5702e)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x1ba1742a84d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xce18c23827) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe61ac33863) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xffdf825e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66891)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625c49883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xed5d3254)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469853)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431845) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4418582ee811b023431e89d68147126c25180a3098a0bca18ec9cf027214540d34315863a0c5228cc9db0e5e145e4c989768a1f0a040ed82728a17073c13b41ab8356273a27dc74109b513d64e58089050202fa26dc81f10320bd226ac6971395134e2bc853e899f15ec4e844ad90fe12b2259c8b91162279a258c423081212be1d383a905dd0b16162885d095b220c17a44ab8d36272a18ac31505dd125e4e88579092b025411044938c7a18e44e580c3091f03b407782f2891728d439f4489933e264c2a34487907220f4178448593a208ac5118226807b18e401e84231395120604a89d088ff04ec04a857f04410b164eb8859058a217223ec39f07360bba238c9cb085a116603f80ba88af15e44e84455862e0f021d2c3a507460bba229c37106ee0bca228ce491cb10e1e1c38ca6889f0e1c652444d870e328a225c387194111261c38c9e864f0c9c5e04447864e2efa222c327177910ee1938bba88630c9c5dc434386862eca215c343176110561a18bae88230d0c5d6440186862eaa1a9c353172d0fee1a98b9487f30d4c5c943f386a62e421f6c353171d0fae0058b8686d70dac59a43e986d62cca1f3c36b16610f4e1b58b2e86ab0d5458a436386c62c121e3c36316050d961b28af6869f0d9457a432f95ce0cbc1a78ad887870cbc56a403d8c7a18e401e43c1883610221dac67513661daa01ec9cb007a02ea04dc09b05dd0eae07189cc870f326c0008c9c834f069c4e7438380fe01da1b6c905120e0bc21b3c9ad1265016e19b805b067d0d765868b0f011f18ec04789d686af19144ec435397160bec5c64343974e2ea409dc13b13a1057e5e1815f17890c9e5da82ff176d0c865bb8b75169628545a6400b9672002c1b4836b16e20c845928b35168a002c1b5835516e20c845b98b5916b62d2c5a68b4116660db4591432196c62d8458d8a131639002e1c1838706d62cdc1b48b2906ce2c641b18b0b06ba0c9c1a1835306ae0c840058e571caa2a6a005c00b15510c861908ab686af0d5c560435386a62b3a1a1c34315bd0c9e1938aee86bb0d7457e438796722d221c1c36b06d20d545ae8b5f16962d3459c8b45166a2c9c1b6cb15161a2834587432f865e2b0c17b8ac4865f0cbc563436b96560bf4596436986aa0d9c58b435586d20dac1aa834f065e2ba45758ae315ae2b645698ac703422b121b5c36515f10da61b18b0686cf0d9c1b2835d15f50d9e1b18b0886cb2bc40018af286c72bfc17c8b0086bb0c9c1aa8aec864f0d0c1938adc86870d4c1a18acc86a70d5c1a98abe86af0d5c1ae8e551ca62a621aec00b154d0d5e1908ab486ab0c9c1a78ada864f0d0c1938aca86870d4c1a18abc86a70d4c1aa8e531ca22a5a1aac00b15490d4e1908ab2869f0c9c1978ac8864f0d0c1938aba86870d0c1a78e511c9e2a521a7c00b15450d0e1908ab0865f0c9c55c832f068639347258a908687002c54f432f86422ab2193c327065e393c7268a92865f002c5504327955e0c864e38aaa8017270c54e40098012296c00543078012296400543058012295c0054303801229540054301801229340054007801228dc0054005800a27dc00342ff800a27d400342fd800a27cc0034003800a27c40034001800227bc00142fb800227b400142f9800227ac00142f7800227a400142f5939227144f142f3938e270c4f042f1938a27244ef42ef9386271c4ee42e39376002a16fc95f00150b364ae800a859323d400542c78f6a001a162c7b3000d0b0e3d8800685831ebc00342bf8f1e000a15ec78900150aee376800685731bac00342b78dd2001a15ac6e7000d0ace372800685631b5400142af8da6000a14dc6d100050a3e367800284cf195c00342638caa001a12fc64f000d0976326800684b7192c00342598c92001a12bc647000d0956310800284a7187c001424f8c32001a123c617000d08f630a8006845b183c00341f58c1a001a0f8c60b000d07ae2f08002834b176c00141a38bb2000a0d0c5d70005067600385d50009066e00385d30009066600385d10009061600385cf000905f600385cd000905ee00385cb000905e600185c9000105de00185c7000105d600185c50001058e00185c30001052600185c10001051e00185bf0001051600485bd0015050e00485bb0015050600485b9001504fe00485b7001504f62d98008826b16a400441158b0e0022089c585001104462c18008821f149c004410d860a0012070c30300090376180800481af0bf400240d585f60012068c2f70009033e17a8004819b0b2400040c9858e000205cc2c5000102d61618000815f0b0400040ab856e0022054c2b50011029e0a38004814b051400240a382860012050c1410009027e09f8004813b04f4002409b822a000204cc0ab000901d6054800480e7029c0024071814a0012037c0a3000901b6050800480d70274002406981360012033c0990009019603a800080c701c4000406180da001202fc06b00090176034800480b7019c002405980ca001202bc06300090156030800480a7017c002402780b60012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbfc0a547ff860614b20d4c1a9139d1b5e17d86d6844b08944e84227844e2742111c22313a108a611489d08ffb0c1c4de47ef90ee27623f1c97913b51f7e4be89da8fbb00244e047db92ea276a3ecc97f13b51abe4bd89da8d5b25dc4ed40df81be27322a0c54113b51aae35589cc8c470be431146a98d5e2732352c6a513991a9e35689cc8b6b1a9c4e644cd8d5227321fcc0090b690f9e26584cd13c90d961fc83e716fe2e045bb8b7506421f641f38b7f06422dd45bb8b810d762d8c5b38b5116720d923ecc9cb01ea2d845b38b5116720d921f3c3e70fb21f6c1f38b3906ca2d4c59d83d30dd20d741e3834f0e020f0c56889fd15a51f6e1f38b4d16a22ce41b247d996962d4459c83648fa7073c3e2c2a104f117766b085dd1ac51efe21488b7081511a623482ee81cb03944e645e385ee1ef42ff85e28f6b272c07980bc8f67225444d89e68f63017c17947af927629fc49947018e022b922acc5591c391eb62ac8e1a87cf0f9c5b6435d86ba2c42374c6e9163d1eae0de8727139d1e8e01b8061067113ae119823105e60b64275833e8f270c5c18d895712651b960ec86e48f23081c50e820a8f1f147428689e48f1b343c1bc8d108dcb0be41cf86e48f1735844428d628f130cdc06b83388ecf1c940e582f50ebf0014179475b99020a9463f474f98aa30c461c47499a1e20846884745867e27ec19d4605895e1522028c0510c0a27323a1c59d04f106be0d789ce8e8326344c389e68c5f18b4317862913ae272c20f80ba8e7b103452184068e2b255c30389328e1f0b742b4849a8e17220443e89e68e1320ec41f84d389a6276a383c2d9098a127a382c9cb018627ec05f47039076275a1f5c9d1045e08a2152c2a513a10f86142826e87130574137436987c222144eb43558dfa1bfc178435385ee178a1a1c6f90de20bc2193cd0f07123442005c7030e0a0c9c1a18363174a0d4c0058b3906aa2d041f5832116a9002e1f5832106d22d645b7800b17111c160af8bce8e072f445ef43fb82be2f321b1c3fb0e060f9c5b7836306d22d6a381cb8507ce2dac5b08b6317062ddc50b8b7487cf0d8c5ab8b3906cb0cbc59e4363865e0d545a1432f87ce1c0c382836306ca1c04197470586ba2c4a381c6e916411c0638089cd15c21814571470195c201445714007991a001c64746ed998e001466445b799aa0c6c66b44438b6e27346c884431b2516de6c885b71b2515ae6f685031bdd15662b58e190ab2385a2b5c56b13b50fa671c83071c750dae72080091c850da61aa8b4706d61ba41b48b2486ab0fa4376835d06a91bb63748b2286bb2c341ae89cb01162c3a375c9d919721ea465d422184422742374cb1b012e2c72373cb7516ee1b2436282f48dcb020403b46e385ea0bf417946df9192230c4f346d592762a0449a46cb88461b2a369c8450c56188a368c13b012e0882367c65b0cba0bc2366c7bb128e24e2365c7cd0fa61022127c9cf0e220acc12782f484cf275c3608a8710bd09764e6825d04ce1a9a361c69d0e861532360c85713ad0ace4e7860f05661c4234ec7450e92136a34dc399071e0bca34cc50700b51a5e4e5877905c614e2348c1cb030d1a164ed8975150e25f2115c22b13a119fe49a8a6f127915162a289da8cf7057427b818a8caf23f447f82f08cab273435482590ca71ad417a4651887e102a275c22f046208d4179838b09d62792327c1d103a60bba326c5a10815192e06882f28c931a644e54647941e0822322c2310242082a31fc48f05e600d406244eb89d60e3419f463d83a601da303c7cb0fa20bc2028c60700a2273a31dc4c5098e0bca318c82f106a0bd208ac005022a044c184462593ae217453c885e84b3273435482590d49188622983388c3f21644eb461d8442089c04e861984660bca30bc089017518564eb82f50c4e12b442f4613840a28241044611824614ba307c70f139d18362638123093d182e2638123094118260c68a27030d180e25f8a21097117be36586cd13cd178631586928bbf1984457456b9c2e38642b5899513ad1776448888d05e9176e2b483d0835b287c0d645d990ea27622ebcbfb182117566228237188d174e47388ae8ba3298435740e781ce27322e7c86113ad173623285288b97157c10445c9939e06c451081aa8b8f38041818e028b8b28cc13740e981d227322e1c2f50f3a2182071c9cd1422038a2e0c97914ea25fa1abc40b1492101a04bc09706ae27322dfcd331a8d16f66ce83011b3d16ee4ab893e8b73388c2dc45818b0238b22dcc5811c550f561ea89d68b6f23c44ec459588be16522d8c5b10d5516ce1388a2f04d916c652f86ac8b5f23cc30085608b5b196c31145a98f4a21e22d3c55b0a8916564ed85790a510f561ea8a3d07ad16464ab89368b1324e454789368b0f374c2648dd48ad7385c2b58e188b0b205453188128b07223c4f345819c4e0c1471445618ac227322a9c9cd0c02154a2bdc7e30fd6203a2bac7350e660bc22a7c84f0a9d15be4d589c08ac31a9453586a68aa727343c0865f0d4914e629c89ca8a9f213417841b18362273a2a6c81b103a279a29cc69314d61a4229bc9a11346279a298c7a7101514be24f8a3d094114a64ed81d50a5114ae4068a7d10150b1616289d68a53155c2a3452792ae1eec49b4523860a162204bc09713a1147e15382768623) (ReplayFast.packedGroup 6 0x1e844ce861e933f190c31149978df60f824cac27d052e09ca4c5c829104e279a4bfc94d128224f24bec4f700720cda4bdc2f112ce0d4a4bcc90506da0d541a942c98592279c166c2cd05be24da4bbc18b143606424bac5e906a5259e37986ef05e105660ac82ee92cb0a7c13c49639016203c160824e92c3118c23082ee921300b430b4479921211e44ed495f82360534417495d8dea256e4ab893292970ce451d833c8a87275c3d0888688d3023c4e541ad837200dc2a141ab939e06b40d5446788ce11a230bc9cb051a185a49cc1270a020b743878a4f0931249e1688834924b272c146807d1025248e018890a924304cc417491f88ee11d417749198a02049c0c38a250311245e0da81b905e5244604483d092170b742808336831b00dc0dc818c9203276c4c788fb0d5923363368622886710cc46689d6917b02244eb4899920222463d38794911b22f421789d6910f275c45b861e8187272c0618a0b1009112e6d68d89089521ee6b28d7690f334ec6ab48779a2a34aa43acce919fd1bae6748d048893112437548739896317a433cc4b18c910062008c3490c3307c61a4787983e30ea1d2c3a51821057e0af8bec8ecf2f545f6475b82be2f9a39ccbd517cd1bb62db88911acd16de2db888d1aa516de2db88871a7916de208887b1a5910461e3875b1a2d0f1e00386ed1a01001e2db83c70822001c65845b78b6e33aa1e3c6e3078e21e463b46e38b8e21dc63045c7886221d46264431880221cc61b44018802219c6104401874a218460943a5870610c45fe438382be10045f4431185f2004c1d2838282bf0fb40af8bd68053003c00682f700960c44014407785f201fc0f2807687330e64411882b071e1b8a2d6c71d03861d9a2b5c84f0c520be439886430b5911463c38738865f0cbc44c435d865e2d9c1ae85c716f90fb619783ed08a22da22acc56b0ab122562b588948e031c0444a48ff9ba2377a47ccdcf1bbd23de6e88ddc91eb373c6ee48f39b66370a478cdb31b8123b66c0844e91c735746b948d79abe35c246acd5d1ae1231e6998d489183342c69048b19a1a3482455cd0d1a4522a62228cf4870f31ac1c348a798da0e1a452cc4118ad227e6218c58913b3064615400b8016302244dc00b180d22665b383ec865f22641978b3e91332cec5a9436b9c620daa223ce2f06d510ae7188e3487f738bc71a436386c62fc21e1c36317dd002e1b1800b17e50d961e18bd886c722641fd844708560d941b18ba291330f0c5ee489787862f6a1b5ce3306d5160671285808ab338542ac48959c2615623d6ce110f59224e70787ac8ad737ac2b547019bd215aa374cde50e0116f66f186e8889f363c227444d9b1a1132221cd8b0b7a110c6cb45bd8b7a368a448cd4f111b34e4443cd2910f7344c3adccfd0ddb16dc6734445996e111221dccb50875105665984148dd732bc20845b7800e16dc3768cad0dd632f2376c6ed199516de2db8cd8870f31f41c343f398f60fca1e9cc7907a5112663a83c6800f21e4224800718e61d6c6414007800e324243ccc5d10ef312443acc3310e73074433cc0f10c32fe4218cbe50803057c5e943ed96f60d720afc5c702be10c42008b9d16f20fb20afc15f178d171e5b2845196762d3a1a7cad3069d0fa6568834e86d711441b583e91c7d0dae1b58e4688a311442e383e91c79171e1b58e448ad7171c6ff856b1be9171e2e38e088e031c046fe856b1be51c062e38e068dd31ba46fd856b1be11ba62e38e04889f113c2218d9a889f16f46d3444d889a110c6cc444d8b7a3692225c44b08863652225c5bd1b411116222844b0dd63312225c6ed19a511162db8ce0887710ec22286eb198511163768cd0887716dc66f4415882a10ec3758cc088771bb466744158b6e3372208c411082a1bac65f44158dda3332208c5b719b50e1e1c384110eb6322a208c00719310fce22783f30eb632221f9c007192d0f4e22683d30eb6321a1e9c00719290f1e22583c70eb632121e3c00719250f0e1e1844506ca2e8420a43c382be2f2a1aec35d087610441f98b9e86bb057c5e4434f87a61ba41ae83c7069e0f0c380464b9b0e10946c242cb91da276205ec001067e016c32582ca8177272c01c80bd01760cd4503869a8c3b18744e8463d85f2025431e485f84fe049c1044307860e26a44de411785f6118c08e811690bb0be404a80768da70be436946478462048432386448d2300dc3484611898e184242dc00105a6118416545e191c223b4207456f801215ba2d7c9cb0cc617822d5c5af139914b6140850a89971c740e18b7716ea1af435d8767020a272a181c50d0606132c1be852c8a8f09bc514827289e7108418384f30b1a16aa06bc0d7021a127a0a5c2ff098e04bc0da81230295150e0c58a190319039e4ed85471496150a071c0e301cd02b617e80ac8e231c444e747178e2e273a42cc54713b514fe29f89da8e271c4c4e743d187a2275a3cac0010f290c1618289a690af0c1c2d540bf817e272a349c69313951a5634a89ca8cb30bf432c485390be275a425c87913b1211e42d89d6906b0004165483390ba275a30dc0030c3520c618088f8905f0bec08b43cf879e275a1ecc3d913ad116e180845a87af0f5c4eb482d85f201da061c0c31395204e05d89ca900b02f44e540c18182272a401c2f700510c2600283089003))) (q (ReplayFast.packedGroup 6 0x6e40c9456f8f0a15ba30cc48f13dd15261188618897b0e742ad854881ab12d406a84bc9213272c20f8909139528e64a789550e1523464ed857903aa039a1d1c3a305a20c2c468402f805e0cda1f3c0f101e60f9c24745b18b6227323a3cc450e8e311a0e4c33b14720ce20e2c1c5039227923d1c7890f460bca584c8d31b792c1e09b8a168cf318d417a46778cf219dc1784b058112022c4434b038c561e6c1784b01808a038a234c7710c721a4a045c08b08d118861878620856b0ad43894a1193a208a4508822495ff0a341014afd806a0bca57dc2ab034d2be609184c709492bde1d5806901bd2bd667c8d191a361d24672887495e71bd44e748bd883e0e844e2443388660a0450480c5119622f2578c66f133d2bbe409806d100928be2d08a2e95db2fd45fb81c303960bca329c6b30ca52bae16e84ef066d2ba60c4809f03152b9e16b833e95cb18042664ae381e203cc4f24ae1854a0a843554adf898a2b7616c849895b7049c56cc03115af056c0c44ad586420fb407a8b6095a712bc568c55713f52b3e23e89d4959b167448049d3854a08a24a8c2ff05e923b64eb8993149920764a8881d1021192e4eb8a49108d0d960948be3139e2f440de836517d62ffa2dec64b11d9112e4e9864b08950fa61f485bc8887192c22148978252225a224c9c90891001e09489c9069e001c6824415939210522e3c129069e171c632443b939210ea454c9c911512b2e094836482bf0d3c094815e86c704a41b143c7825227241a783c6880304a41a78400886304a41a784308b6f0d3c4e481290b6d10461a7812913921044695475b869e04a43ad46e382520d3c37143a582520d3c1d2438382520d3c1c143ed82520d3c1f6432182520d3c190489d80162272380c3e90e0115661f48558912b0fa444a46e987d21ba2479c9d311e523c64e988f0889b192c226444f8c96360c2274ac993a636ba469c9d31b61198e331866705e1164e46987fc855b15f42888441055a164c1fc4ac78cc6199c1b64ac5826e20ba561c2a10a59137626e85030b112b063b889f8957f062402c818e957b13742818588957704e41144ab98cba1be41a94aad93ae0bc455687970c3d05ae32e86f912e905a60b4816b05dd2ade37d8714956b17546294ab3928225144f3474b939a06142fa86548e8f1d2c3a382f495630a140ae818893f31e0437a876a818303044fc80be955f211c53b8832955b210c42282f0955700e414689189553343c1cc8d10954f00bc4a54aa586260c641774aa38502151a550c15707c12a7e4d7895c953b275c20f83d495372ddc35d8b7488ab168422a4a99939e1e0438b4275853e09d254bc2a104e52a5647d89ad0fb12a4e1b9837513c92a4647088ae811f0b841e5808f0c3d2a1e044808b0c3d28264e5880514120302509ca1313b12a0e041823304152a064e7829f027206ba12fc56904bd07a639689d103d20a7c13b4a798b02224c2dc8a78946f1edc3de82f09137251c49e43c3859623841ab400b8252226c00581bd17c1002e1e1800a93a736a423c8daa82532e640948b9a87d337e44e98a36869f0fa401f834e94fb10bc4e54a799c6e0daa429c85313ad29d60ad8a5a94e30574537c51309d129b64e58285005a204a532c02d09e2298e093818894c3056c52c43b3877e0ecc4094041808200ac40140f596ee03d45ba4a5f8cde19cc1784a5b80962962176c83511a20bb44ab880a94b300b440141f583ea08f42da4a578d5607c43524a558d6e1ae44f346498c92272a526c9d705c218e430f4a4994ca173a522c2c70586211a2fbc9cd05ea17dc32a4a3f939e255c300834312c528f628a84e893fb251c4fe4a3792ae273a51ac2d511a105964ab8601101501364e7804d139e148409c8165034d1b6617883430dc21b62468c2eb106910be21788d113ad28ce01888029463152c2a44a2f850a0574138437f86fe0bca505c57313c927ee2bc854893bb025403b42638122277212dc25b04c616d22b1c9a313f50d762c38dd884bf0224505425784be095c2da432f8ac6215a190c32f06420d72514c319062627c2513cced1a05288605f8057102506f65fa81bd17ed1b661b686d8943f15fc2bc89e2942f12e451f84bc942b273c30089d911d6258c509c8830c821fba506c0830c7527f628189fc92db2fd43928bf692d325b44b489329417049c1014a078aae15224fbc90513ed28063f4861e93fb049c25049fb92a615ba4fbc7970f29149629289ce93eb0c9418f82ee93e7078c0f282ee85330a6413849f183ae076417749ef812602b2408c80f14f620424f6c5f7101d27ae5fa871d17ed272665482e11955130e26189c893d3123c40249e38d5e2a3c3f1410b8c022732046c08d0c72204a082cb7716ea041408582f293c31b5c17846d985e21b6436b49df9ab235b24eec079105908b60c2817b045a093a087c10f13c9205626d82f50f4a20524eac41f0811101e21f840686d30da417949d39bee14946fc49c9898227924e3c7a70f3223f43ca49c5881a291420449c3984630e24e0c9bf14f617e44ab8810937f17e44ab880e937b18dc43146298c52188a4ddc41f081926e61368a2704e5179e2f383528d6b1aa453484cc8b87275c16284ad0c6e170a324c5eb0d6a1922429c4ad05ea1e7442949b1939a1acc32086aa934f156c2a049a593ae) (q (ReplayFast.packedGroup 6 0x349a3a7cc3f0e9d2ff64b387810ed5297626a8a5d09552fee37d8155139d06962f481a503422d9c280833a924304744904bf993ae20dc45d883297e7302c0ee8c0c956b27446188c3d156929460a485ff17a914fe4ed8a510a7d28762518a1d093d2fc62a4879097df017417941c9806e0ddc0e44621806e18823e7c5a50b3a1f623e4cb091b9505863e487cf05e100be216802e82b305840ac4be78c8e2f9a5f6c873089100ae01581c897d300fc3494be78a920bcc043820a97cb0a844dc4bdf8aae0822541c12715052f762d08b7295070a345414bdb907627625ecc43f08152f5e21f840e97ab181c4084ad5967227345b08a9b070508ae2a4822a87db2ce41f68ad497a7309461c8b8e902f18044758816979f2d5c68346c193ae232c31c86c0979b1f043e382f09797049c52d4a5194a215125e4c7290e560bc2125c45304962a4a1f6c3ed06422a6c5b14bc7811602244234a57895a21944368a569607275c3258b030c492f162ce8b5e886f10dc20c840a97870b643838a1d09452d9620b8b6495af00b456b4bc185e60b6c0514bbf9a1e1a6c6884bbd87a6313c6314bbb9a1e23a46884bb9814a0bca285c27f0a152ea65d487da976f0a845dac1cf04ed2ece20d890a976309fc093885f157e063c03780a515bb18ec56e82f280e30f4403883d8826f275c31c8baa822f04dc08b43d391e60f4a224c8f308910fce47983f2914f23cc453438791e60e1a1e3c8f3078d10464798410975f15a40938bad8932293c24d49e993962ba44f44bab93ae264c30f4ba994e61f624c1c98314a92c5e3308b16974f198445f88ae8a5f0bbc08e89610c7614ba5d2c6f50f021c425d1c957068624fa456c8ad0811200e14f826c80930124401421991ce258a084c9570211085610c82150f21222613f88889743276c4c9883b0fc5145e4ed88410a2d2e7e093827f13e202041014b9d8cbe2e6e3b8876a973305e40ba89cf0c0225925cbc125098e12825cac56904052e4e4e786010f020aca5c8cd0f105634425c7c5d5189d0dfe2fc882b10190c9e6878d11064e0dfa429c1850336214a33cc67913ad089e04180c4813b27441508227013a08825c6c23104112e2e32186a48cf319e4162479f93ae21fc3cf4b8980e6089a590c09316412e1e11a822f13c92e1600b8011095d2e0e0498a0297032744118813114212dfe397873105e118c668786311a21270611689c096fb149426b893a96f7276c42887da91e731c41488c6e86c723cc1b18a2b17d50d8e1b18c0294572fd45fb8be314562f825bcc66712e92dce13f815d0fa52dc601f81a50676141c27b89348d7b1af435f82f48563080c055820484ab095415882f088e707442398ac494b702241468203145b28b41004459939611641774a4993062922338c16114b517362e689da8cdb19b433882f0964f06ec0db89e48c4718ac3114b2385e6152404380ad9646026459380ac96df16840b3827896db2f443b38bff180206f45f087388b8b0a14138c5c504e12dae419842496d310fc4fa835692cb273c1a1860e9113073c4b245839112160a3d4c7a913b12d9e1a9803e90a321444ec479f8f3e192a5b2c42113c92d7e140826e941f0824507820a87af275c1eb8a0f07b1227e44f8c3118792d7645b8841115d2d6e14088f183b609e2469c66d0ce20db202cc49f031e062402c863a889f113c4694415889e23c21e9c3d3082923ce1b18c0491a7234c479444591a636fa21dc43b1392111467b4b59887633ca5abc43b19e111366bf844c92b315fc4e8452592b21492578c179120a181c17087948c33008430c4ac18cbe2b02566c5a10502059c4b24abb906e18b45784a35863e0e6c51a491193ae15a4488456f92aa15ba557c5a515992a564e8857f1575292654a89da8e9705f43a549f78f8227da4e3c7c1138d265e37a8996948b197c3be86b709992266426889892a31cac31688cc89eb272c20f84f486230034188416b8f8e05aa1d1c475074523a6411869b105625422b1caaf13ad0b1e474856285870b0c4eb82c714922912068c0d1021a12da3b3c8970ecd2d564e6809301c92cd659a89d096a71f5c3ea82f096a3264c3574b4f8e5a1ab25a4c98f13b52d1e6be844c968b15fc3ec4b4393b6241c28c4b418c02183a282c50510ad2cfe47d898f0fb12cf641d89da8daf1b7436b416b8bf605aa55cc5fb15712cee549833e947f273c51f816493c7278c4ed4b37918a20c251fc7a7147d2cd6150848496670a944dc4b3183ce27ea597c46b08da0bba596c5e506a52cae21f84128b7b16f4478439799ca33b21c9c393072e2792594c383074a175c0de8be087cb0f944ec878b13ad280e4e680e5140603a2593c06700d6081a592c9cb01061c12564cd6908872b246bc8442813301c404c8206964701b403982069643008400c89d1054218721f2cd6107ca358a58fc021003e2ddc5ba810501f2272c54d89cc8ffb266c3fe43979a1e0e5c68848b991721c2a1c9cd111a1e0e4a523cd0f148e344243dc87b08952c764738b1b8c02203a58cc9cd11ce1a9258bc8e7162b22ec4574b138f76140c49e4191832227fc0c74b11898e04c450b4b0f82ae056c17740c18182272a084c3431265040e2618103021218ea586c0e105e501be101806f04112c2e61c8c4e841b15a4044820c95ab272c5a68ad493df) (ReplayFast.packedGroup 6 0x26923a8cbd1069d1bb647787dc8dc720dc4d846ab8f42187a354c79f0cf10ae638e872505e90ad615c82b484a72734129829b17311a4e3cd88988c4b15fc2bc87d88bef27343c085f68bdb29a435445e396a6175e47288ae8b6f17cc1aa8b2d05e1094e4e688eb139e18043528253047b181c2db41f183e208f438845bf93b60e744d340678b7e019a2e3c131100116fe0e789d08b73049c1d044e5935a13863e68b1680cf019c27284e104fe09ba2dbc9cf0c0223ac12c8a3e8b03297461a84d48a9b1ddc4f3451b8e5e1cc455644eb8ae228c226fc5fd12e90a6641182f484f709ec14c44d78bfe2d9a267c893032912a64ed854b0ae22162225c54b0aa22792033c06709c2197c4e68b7313a10e862b6898f0935019e03387710a9a1cb462a40678a9a019c41d89d8869f2fcc59c8b2882530e8459c8bf311e6112c4e4834f02521bb46bb44a7874221da003cbf3167223cc003447396722fcc2e344318742231a210c3a10b7d057e59c815e88032ce45f98400882f2ce45f9843088230e845f98b3911e616da1f5cb390eb50e9659c8bf30dc50e0e59c8bf307490c8659c838285632ce419041f397e6175a0d2cbf31139002e5f9800b183230b20cbc83f0b01065641f85b882230e84697410f97e6305a086cbf3182902a61d08d3080cf14240878067021a153409384d709ca0a440c485ed0ede1dd427184e10e6a1d440548c2b06da178c4e740a98a9a049c26f84d70e6a1ccc5e682b1093615942b6849f18660774272818f135e149449f87d9128627644e8857f0a6e0c0428884a9098602a41f5410d8822153409384d709ca0a440c485ed157e26bc26f84e309c2065c61588fb1256273c619849b175e15b435785e306da1b4c315856310da2762033c10f052204442a6812709ae13940878291031200fc0c789af09c613840ee87330e6a1d444e8810d0ada15942ab855f032a273c033892906da25e42ff406793b215344e88127135e0a440ee87330e6a1d4408685570ada1f642bf84e109ca138c26b818f0aca157c0ca856909be14944d185130a2207cc3038791127e019c3b78775034a250448787b30c95019e24f80590952019a088c4110a9a049c26b84e5157e26bc26f84e3032e23ec24f849b022214442538059095215944e881f300ce1e42208c1cf13a1065e14584a500de18ea033c067044906564e88c2b0a36065c0ca87d903e615fc114410d89be135c2718525093612941048203021a022c1e4842f0c0e3102087c10f13b10ac64d784df09ae138c27284e10a4a23ec4a3893f0dea28f44e7428b8ada155c356410d867e016c086854883e708bc5b2805b09d5044e14581b7031d043e2a6812709be135c27184e50a4a31540ee89d1021e022c31a8113189625cc28a81a509360ac40f9823300b1044e08786350116153462a89d103ba049c26f84d709c6149420881130a2a069424f8111056208cc1178416856309fc10541a5939e1bd439987350c0e26bc47d898f0fb224fc4d189a1128a243c44c8575034a29442ff882313161dec127411383ba155c35582050562044c11984178a2218ec5b2805a8823137c26b84e309ca1384537410f8a9a315408788cb0a9a049c26f84d70e661cd428a89cf0dea271c5d7849b0ada3134556410f8a9a26bc09384df09ae138c27284e10a4a10445f4810f09c6135c208854d024e137c27284e118661aac20b842f066e00c44e881d508e62b4a20bc98f11f626bc26b84e30a4a1a4c01f83370836108420b861f0c4a1e6c4878c3f1302133c432886d0a2a144426184a913a2273c11781d51422154a087c5130a2a14444e786f51886077439987350c0e2744087842f119e016c19b803f0956274c4e886f5135e23ec4c7893f0fb225044d189a114aa2f724e9c60d01ae127c1798549094e12a417e8a1113a631244e6410f8d2600fc19b841b0842105c4d7852503ba1ccc39a86071882127c08784a709520a2c1f580a9032531564d784df09ae138c27284e1188628f44e74c4d8bd2178a4e3c6f5128e26bc47d87bb0b7525ce6198973128e271c61f4c4b89be135c27184e509c229ba624c8eb147d2f765ee89cc988727e44e68b7313a1310647d898f127e243c30f4c3f935e1ccc39a860706aa24fa61bcc3f186e0cfa61fc8cb0bda1a4a4d2c8cb13492fa619f842f08222fa419d49b18f9a26c2355c1270aae12922e8c5d10d5530ee26d88108d8723ac2fe880a8a9b276c26f84d7024e155c25289db09be138425381db10b113ee36184fb0a9930de2178be88c4721b43114b3b96ca2cea014c031005130d62178336823b0474417404980620122619c1270aae126a07bc29d01ee2d5253cc8eb02c904ae095882e936322ec4db866b152125f64db866b0ed517de4e6865f11d626c42fb41a585e2198c2ff81a512f5043e24f810f0223126c088849e8823108c4be43c797e60e8459c83c710ee300c2084895907e225453c4c2b88f228f2610c5d5185d307e4e785f50e4a2e9260ec60104b2258a609c9cf0c02255c388486790ce0f4a607c039181d24d628189349823290419a4c0f823a3036280818896f7251c47d8934951b1abc5468b7a981701d402f8b0c9813114c4a54c07814a082a602c50106692e560938b94980733e4523483f9c3e256471043a19a4a0e8469289d9107e349a1d0c9d70742)))) (q (q (ReplayFast.packedGroup 6 0x18ac30f45e983e20bd22dfc7190e36279a234c9cb119617a42344207840e20b22d3c5bf14a6169a47eca530a811ece47e87b2938327044e74c6985621ce260ccd1d06c530061ce8bd3883610225e2c2a50ac12e961d383a90ebd2e8625784d2973f025441645a7873a169a0cacdbb1b8e376c374855907f606542234275829e09d25c8c0390846204a42ccbed0dd51d1e58b8111172221d43a38bec87d3053c42c4195832a0fa42c38dd691a3306c61187871831212e3d38842892f356c6b641c797ea071c5fb439188be155c46841fb93a215e40ea88d103f628420f6c9d100920bbc0f6849681ef03dc261424b9106212a0f0cb8707220782124c24b04922a4a30ec021012618723cdc6fd0f360d5224bc9d10556125a5beca11044a025c2a94b73833205ec33c4b2d965a2fd208dc15702352dc61d1847105dd23fe5fa82b917ed22562228dcb0b0e376447f88948b6f199c0a385b68aff0a6c15786d10afe1f6a454c015001a2e7a26fc7bd0cba137a453c1db178910ee453843a870f0e1c21d4431914e22a2215c3871151065e0cb842a87f7065c1fd40a9815210c2539c0a91a890d8e0548d42821f0d8c08743f398d20fca086cc010219068e0d18b7090732e844ed451b94e6146a36ccb7f0db1046e0e8811a8d571aac4eb44e5908213923d9c8390f652a3654689da94a3051c5284853833a214a578cba5139d22b62d288ac959b16845b94a4582ee2bc230cc01f0c3128f622e815309e228f239bc1cf1599162e0ee87368aa3162c2a8475b8eb6275a51ac50316f927de2308a349087210c4fb4873948a273212acbd313a107ae0f582548053056c014444990e61122644c44310f235a25c7c1e718bd2c0645b8a9081cb273457180e490bb27340778b008be30a1462f45e78be2179a1d5c07d10b904165bb8b75171e041207dc39d083e2712022c04501f60eaa643cd6d1a963562172c2e51069012618c80488c7b020431e4b3791b62cda63ecc7d08851ff646787fc990b053c444415182a20534177404982a2012261bcc371395320e1bc833c990326dc3e6893280d708840358228986f30dc19d4c7f989e219a07bc0f713992f4e6188bd283c307842a44c7d9ad231ee6a58d5498f3273c4e68781047931de17f84ac88e70e741e043d388e60f4a3a1c1e705421d0a234c46913952cbe2ab8b2f0a812ed613f8bb498eb199433482f098e7107c23e89c498e323944b947e78ff61f9c2c44c6f8c821962494c1cf17c917b64e686530bda19523c2c92910a51bb63c286ec98db07cc3c34c6b861a1942633c2a103ce26e2439c4010baa21ca5d0cb7f1741177e4d687c311ca177a500c59d1401178e45d86610bc528060f38be48fd71fac500436586ca04325b6cb6d0219044668d811098cb272c01c82851009318e4ed836d188d318623c845f188d317e58787c4981f0a140ab8c0e98bb1dfc1594c5988460d023bcc41b081d164e4d489490ef2164a62bc501084600e4186860d18ab114c1a04c4d954a28ca2d5c0970b55312e31d84a2989318341794a1b96ee03ec5ba489b91f6226a1c5cb7716ea0e2c08244a38946286c24e455189fe1544213829510ad24860a6892081ff00e42808423154a0d0207ecb7501fa03fa623c9db135e2272622c5a50b3a1ab44c989da864f0bfc1934c35986a11225c7c0050d791d7e587826e848b2e3c4e84241988a311c3a3824504821d7a621c9b718831f343044c3f888a372a413cd0f104e34421c7c823071e112417e8c358f5a21ca14ccd0f1a222e4414c4af5850a3032523c111148e2bd2619cd03162d30b6150850a9857140c2c44c1993a217546274c17935e149447d889b0f751c7638e8976981b00e46064c15838a061a083c10702052ffe1928a7497e7140c50e497986da0d0c3d743e79396131c1f3897897d3140456c4bdd939600e42118bdd17152f7e63383f297bb24945524b99824e2f7a5c5c039118d2c360308b0c95172ffc0864609926e2a2c49941c38386182232bc657068624ea5a7c157022d2cee1b88ae6958b0a8413b411b82362b1259cc50117612cb62d68bf6965306fc5494b179a32044250cc9db13261cc4356438b85fe1af20f0c38b170d077e0ef81e105dd081e108820a840b081450c820695b7046c0c84ad383e63092537c781168129ae0e7885e8f5b07cc43041958f5a0652534cd19022234fa355c98f0d55064613f814f03210bf65fa8bf715da0bf415c4a6784fe2b6a52ecd55159128364c7898093ff318c1e949d385e6114c18449c983e6309461c49bf9696272c4e68b611536100244ac6e9112903fe07f89e49363073c2af823510bd269e1868b3a867b0cfc4ff833c934b155c0938501165e126a1d2c3a50891216613f81db10b125e650489cb00662834060469d8cda0bc42fe835289f71a7427d497585021f4a4b9c8b70f8622ba4a8c2f11257190c4a8423d939a273c11e860111d62e2a494ca670b85243e2138856894f21d425348f39106158a463c423066d145e4d68516913b276c4c98b4e90f7273c4e6860114d623ac43d865b147d21ee32085b4825304a42088d4d0f1621ea417c09305e5047e08f882e9127343c4c58d109123273c11689be90ef10bc45d84088f37181c3cd4859854e1d0a41fc5ff06a51f7614b82788f371e6c47e88908f671e6c448475b8c72) (q (ReplayFast.packedGroup 6 0x59e18b8166897b11bc25e481f903e27b24aec9b712b931c6423864b0116204a112c097044923f62bc845f162116ee3e685ba87c32c3c1f045f38be60d4a411ccc11551200e40189d08a77077429d4747962e1d1c4118d0e86bf0d841af80de8a7714ec3ed47b38f961eca2a2c9db11fa1512506c83b11f628325d2c2f30c763312478c27f11e12e46482836d0bfa051a5b9c4f10c21090e4e5848f04860bca575c31715d512ae255803e89a308d4268852284bf0a3412f4b2f96d60b8419b4b1980622ba2568c55703b6217a4bdc9cd0cc223942d8491b85e217ec4bd41c9997a072236bc10f17a22b2a264c4c91235032639486d6816b032405a420783ca081a544c9d711962c620fdc1fb13b5178e41b85e28b0316044e5469d83aa2b421f2c46f07c90e0e1aa869c84ab0e0c12a4a4b965e276a4c6ca4b174925c641b8c708b6f058c2db46e18e5a1b820a3c147192106ae0d589ce89db20dc27648f392e2272a379c6f311e5216e5c889ca8b4f169c4ed47df862e3232356cc8b13ad18de31b89d6826f04dc4eb467183362dca2e0c9db0fbe2a2435643ab8b82276a185c30b10b5074e0e983aa86530ca43384593931a164a1c8c39113b524ae41e892a86d30da46b04ccb8836248a664c01d00322bb2660c023003e2bb20cfc13b033e1c4a4facce50fe1266e4e7814f15012626152822090ab2154314431f8076204a066c31f064a27cc18f89f5161e045a04dc8fb186d00960668025013513ce09384f28e1f00dc4c444f38a021c3a141c28309e526261bb894a930726244c149999332266c4f34caf8a4a24ea5dcccaf13b520ae0d78cc117711b864d78ac08db71b8436d882a849f27342b08641049d331e25f8a23097527862d089e0858f1e0c1634cc585b6128a0a5c2310295323e0938569145a2e52252c45d05e618ec16d84a487cb16642bc8c8e86d3358c1f283688a571e94295880d10460cfa661c9cd0ca60bd432086a6839309fc0e48b2295cf16844ea4a9d93ae0b5c57380e107ad13d6042863b1439041e4f987c48207040c08381010c7501d64e589d7083e13d414080890ad2288454e8b9700ea2f0257bc9cd087e013c57b4cb388ba16841918cb29877255c61d43d193ae107c03f83d099231f1c1aa8b78817b20dc64840b585aa02d405e4cc1835e014c0d34a25891e08fc57141a9944a06a265fc41f17ad2c360388b0d07b108ae11589d087a7382c1e9485b85d6216a102c9af13f1021e0438204997b073c13f8646986f251c33f4b078af22c1a2c6c58d05e5028e17982d9014518864e5803501de2012221c8e10a610e566b58442862b27441558a9480570c5401582ee871b1d1461b41e1846208cc0f0838d072a0bca30cc4f70032006c31043db86f62e1a121c085018108ee30c823b0486279204cc08701320f6a1c0c9cf029e0e0265dc31b0f860d5a65cc6391196218a206c2cb11ca10322e3c63b05e615242e3469d8c0e1a72036cb9100da25c212ac3ed112e2fac54582548a83276c2ab845f0a8132de03e8afe8883110421c8b2694fb27345b180f507d51ffe1c287fe885310a453e4aeb88362baa5f7c97715d22fba65ac1dd0e5a0f822efc8bf1092177a532c28d14c906ae0dc8047035530864f98802865f13fc19749518b1e165c4f248d1854227cc4dc47418e82254244ac83b13b1105e14081cf152d0f4e6e2889483e70fb444b8beb15161ce40f988d11836105c1e98c2110cd29c627b8a70996713c45384b0182d225d22c6c63b05d212fa24ec125098e1272276c7b916010dae30980ac852713b42c6829306d52bfe0938afe8baf20dc2eb45678d5a1f640ee8a9489e7159c2794cb189020882657c5750d5932b64e5828d172132ae21088d484930dc41bb824899530ba425b4381964e06ba126c54907022e1a124c24d0491329e4c985c2815b152405682f282cf059c2d084e8819f0374067449585561252067c0cf096d2d464ed872d16a12cfe59f89da841701f4105423984722a4a4a8c30513cd121e24884be84a3121c4a8424d84a209341794ca581e6116a097c12f0365101e191840696a726dc5a988ae815b020c0564ca393a215e409c82209617308c58589fe970727340768b82994304bc2638a168c2708c409286128dbb20ec4ec459f8b3e26bc4ed46d7933a1b7436b86390ee204ec2458228989f27340768b54950b313c1f9476588f224ca074c05101d1199e3b28769126511a64e5866708d125c601c8423100925be4b8896f12651b0654286c0993f3474054489b8f76226a64ec74919c9326e20c84c2956313c40938ab099331ce415883ed192f2d8c0b58b4c992b1e9c53c4b19963219e25e9c47d17a5324e25687230e152c663ce864a927b24f42c486f906d9298e1468a62921f09fc4f8826e8217042c58c44a589e2049c2b484a4826f232c09b436b8aca243a0cbc19706d529ee3e189b7126d1fbe3f78a7b0bb125f63b8897c992326dc33a8c70991f075425e40fd81fa2dda646c4f718b300e462c48f38bfe2de231bc63711e5322e44186270ac5174e33a85d2889b35a42264a53853e2ed24f0c15d0b8918c65ac8d06864f0c9c31849bd910626f226dc4db102a17e4408482b92ce27822f7cb770bde2dd238dc5f910562042223cae905e50fee1fd8446871f339458b81111a1e34441c788748e33) (ReplayFast.packedGroup 6 0xa142808b6d19b228bc21d8bdf18b61cb456088f310b62bbc0458c5705c20b7416c82d313ae2fbc4c9826b161e1b740318887138928be5b082b1112e043c5b68a4a919b105c4e8451f97be0e1a28bc517070d10ae4e882a1156210ac5e88acb050a00e41b28ce5084628bc0e7851f04ee2a5c5f086fb119a16945f58a8b17ea05b40768aed198a1ebc4ab46cd92ae1b32662c47911f61c1a558c42b18b62f44565810f19b20e1c5ef8a4b98522ad237bc2d918b110ae2158039156110ae1b28ce50f7626bc37a8957085600e42118285011a1eec4d786f512ae24dc3fb87f30dee20ec4ec46f7998a2eaa215ccc513ad0df618b864c86cb2f44565810f13a2336c21584310dee2ad462d8bd11596043c614836516da0ac41f68b6316c22d343c086e114962b042cf837c8def306c613891486fb25d437b815b02ae2e744d789b706fa276a66fc9d11862175445243a5874a273a66ec2b1112d0df625884af06f924564e88c310baa24523a2c2d90e89336e61889d100161754452497b812e1aec4bd4cd9801630a444f4cd788ba22c2092c12505e50eae2b685570755335641d89d8948f03440678334829b0c645234133829a04cc0d84b2b850a216a523c41f062600e422c44e38a4a138c2c445a98b52276231ec39f0c7920b60ea861280f701ec048839f03ca20b21fcc57d07f120d601080190502152404181cf0f21111e4e682a1170506a64e7852102723354155804f0351083616b84f7088d049609285490419121e24388348577276c1b682ba90eb291c58b4505839e274202ac05500be038a1e0c013001a11f41e04111962e04446018874886b108c5954295886a0a54282449b85a6126a66ac9cf009e148457d4cd393ae20ec47649a5802a0b4c4d24a4b851a276c0ee87430b3a056c0ab84af03a6292a500cb7f1792276c50089d08bb7275c04085da964f0f7c1ee8b268be70c5c2cc84e88bcb17942f94645851a191208bc9f3022e0bba668c5250a2a1822667c9f3173d33364ed883b16a133163048cc51265069e0d481a686fb074c552424986fa0f6a105c2490415331623c84f2992b181c64a4cb181de00cc06248d1865a2342358c6010d61328e170861e993725646584bd988460c345ec426793ae099c41982e10b71147e0a7851e94df23ec36a48cd829e05c45f08bf518e1089e39a88cc81db03b4113471382ba09c228bcab517bd04b64e7814f02590aee28b89da856f0aec15b871291bf1ae446f86a68ebf09fc3af475194de273a288c42913891426284851113c9028609080a1041114ce00c802116450efe3a88860877b11e44ac85330755080e1df83bd040522c617484c5198d22ae45588b11806341a572cae513991ce61f687388d6323ac35845319256181c2984afb939e04e457d4245848a27fa58ac837162931c65f58a8a97b72f6c31246db829205d40bc87330db52a362e7842518e114d64ac88510a6a2a3225ec8050f1212f2648c45f1661323656689d0852f0a5c15189e498a7109c64d4c41839e0a04139429d853a039261ec80515de2fba298c8eb0a62094261bcbc30a9130ce4eb88370b9d2b9e4ab8c40922b30f46294913922624544f349898f8630da3beccf90e9230ca27acbf517ee1c8439389e6874b255c57341f3983617541d241b597c6273c5e881f28367133435380971311063e3b6877c825b04b40da84f4808f011c0dc81b2814b01442b040a1814202940c74c8b93a204e4651822112b21f6a433c13900a2219c18e86088c33191c27b861916760bca590cb2113a131be4d789da96f726bc5bd4ba19742276a4afc13312bd24d623c84d912692c36011801f0242245c0c849ef8c6a27ba070c1b9032102664eb841b07ae0cf407089d701322c34179869900aa1b5437a85c8835b140c0d64c0d979a026a4aec7cd12b9219e02885250e1a069a200c4010baa219a35ac6b513992e3616b833c86570cac4ed41f3837a07ca5b9c127157d2d060928b8c9633049c6064987930e26844f14ae79682273a49dc50309de24ea51bc6ff09bd267e427899e940b241c1b6854f133d1a562b5836c87c710b401c890a879f275c2ae83e3079d160619f842f0d2912ae25585808d2b0cec01f87450d29019e277806709d10b9616782e493df1acc4418c6e917b00dc4f7477d8efa0ed2095cb4304a1046608c812a8bd32e4c2f4410b939a1e0433a810a90af0bc451b86f28fdf0964266824705e91d1e6818b170e8e34420c5c03116321e8c0c547b1939a19d447382588e072734300825c8cf3066c0bd81990ada155c2b486790e06276a297c83b117a275a27ac9cf035e28140d8406980d201cc11144bd95de1ec44a542898512215a196c15b0b890cae47d8c8c83df1fbc4ec411d83de0472121c9d1048619d456689cc84873334278845d198a272c14284bd13b6276464887630ed2322c66284bd13b60cac47d839b073e272c20f8c9116e6090c25e88d313b5090e4e6852f048613d2195ccc513960a142d084bd13b60574573832b065a27cc3e288d31399322e2e0856d1322322c042885a999b33144e582850112323a662c65f159a273225ec59b13a2079c2bc84bc876327cc2f8424385b60ec4121452f939629b406080ed0a5d324664889cb0066107c30b4c9193a2197c56689cc991b26442e04c8b8c222e924f6c36d13b5))) (q (q (ReplayFast.packedGroup 6 0x16420efc313118d005600a81de99c7010c2e44ce199f218c45bd48c78072140416988c6802f167400b4cdb86361eec1f140bb8fda02ea082cc390db604145694cd999de340c43a4cd7999e008c1c5418f8e5a063a011c02300422efa14cc17b02fa0a62667c19b033a0a6265ac01900362efa5bdcc19193a296a537c9db0e5a2dea520c9af14dd04166608104907b00e421682dd07c6290460245f38a2a11bc2f9462d8c5a20f42b145f382a617ca386c0510a4a1c340d34c29895e17a200bc45f002d2fae4c9883b10c52f4e04980ea8223044469f48d997d623625bdc9af06552cc62ae849895e730c461489d0949b0c341bb80348d832b4c48d466b93ae232c17086c1149915563dd8b7a802f0e742aa8b30802b005c00a8aa517a510ae335842a9367275c41d8af2885726cc2154ca7873e045a650cca10b1931561898926985f18c46174a5b99da1e62258ca5b096130a65698c2892672b4c63647b78dd604423ccc86706c518764e885491529139e4e880190c3913663db879888572124215405788f22fec273893280a711e426c85030da9009e0138053030e1402029c05300ba038a013c02700ae038a532c2ef02b22992411c6f317da33942538823078d244629285131221314628184f10cfd30de3c08ae494e7240c53944cb9206132a4c0ccd51301132e5f089cf16c2272c5a58a9b07d6132a61ac9d11862175461a4c2f98321e32585c5d5161530a661c88378baa2ef22e1c8370b851c164e689d101261c12613c7a90b092f0616e8340972f144c66b4b89972e2f0224ac49513a12bce65389d692231484579893283bf276c0ef85a68e0b2e24501468d81161a3438248bf9222275a215c8bf08552cae214841b0c3d226659589ca905f1bcc3d68b1f16591e663cc889884572744417822a84b32734300825915c919564e6865f0ca9309646586aa89972b4c5fb8bf5139a2d842658a728be713dc2f940a9993e2d640544ba985e6114c01a4b73898e2dca5cecbd1021900d6211803496e704c425b402f85ba0c6401740878466021a5b6c7f30fee2a1a481cbe112050d8e60c836316b3300c6814b57939a10fc42e4ab184fe2dca3a2c3710e891c664eb88450e312a461b882d9067509b6152878104d929ce5e886da945714944ab89cf055604e402181a68c170db454f43ed9396107c30b41ff846618ec61b410d87da2a2c0868a2b0e7107f60fe81ff1025028e30580a2834f069c4e74a5b8b3a0c6425785e88aef2aac4e745718ae215dc5494035806a252a529c03506d5292e6368bbd0f7a28be2ea895e9223107c48849ff939a2d8454d83ea91b306f454548b391b222cc45749f5829e294a2dfc56914b50f6e2898cc684972764320824a870b22042df8c92849b09341c28548849b0f6c126488f8f0e2ad2445c305111e222c17a49a58e721eb24afcc2f0f59172e4f28b870b95148e11f85229237274461885d518722a12158c2b1151604345158c68920733745f5810d17a231a23d0c9d70f422674360875a8a2f069428b451f8ece1e1c44f8ab50a3d057e66e815e86c7347c1b148df9a3e29ca054cd1f015122ae68e8a72912f2d64455486796b23422430cb5711550fce62883f28f7b31444ff46d78dae309a3dcc6d71851002e36b800a821f043c6134787821e30a23b3c10f00150d3e1a787868de70d3c43046db869e30921f6c3ed0ecd1a861f6889685630ac43b3440190ce273a12ac25508011a7e34f89cf0c021a844b140b5817202d208bcb0f022d1a760068cce8cf719b448d453391be273221ac30d0869134600f853288db157c268411d88da0472297c8490a5d17a622f869c8b6f05242db44e38636138a2e8c5d11399177e5d489da802300444d2453b92061b6a0e8c1d112bd058e23c853a828f058c0a345bb8f7a1bca12cc2590bd1141e35d80c488571ee4548438785c2019a1b2c4890b8508361068aab139d08364e8842b139a0d945178387135a16ec1c3836519ca28bc4fa850708560a1401c89f5085a177c1c389ad139a057427b867b15d21c4c65a87810dea0832283c9ad13120b743e1867f0a0e2eba2ddc5bb0dea2ac24fac38706ca33945178423135a275c45b87c3108200e41428a4b0fe632cc33f45df870e0d9467287c3135a28bc21589cd0b4219fc4fa87f300720a145b68b9d135a1f0c33f8507080a27dc2168c0f050a00e416e8c5906e227642ef8c3d02b611625cec9d71326210444383f501192db64ab8b1c9497275c3efc08d175516ee67287c30b761804473895713ea203a28bc89f0a2d083618784f7173a3194577805d041a31521c3c7df145e10ac5b082b1112e043c5b68cd9070e27341868423181e292c135815b138a11f42588ce094971404142803912ee2ba466d438798b60e1c5258bde99c3214462389d699b71cb401c830d084626bc56088f315de017422982f305b231623efc42b139a0d94672860115621cb44ec87bb12ae1bd44d78ac10fbe204262bc7bb153d2ac62158b610562225c0878b6d19b2316c1c38a4b17bd1c4e1428712945f2ac44ab836519ca1eec21589cd0c022a3c5b082b1112e043c5b68a2f19b210ec5ef8c5b0e5a1bd456087df102227623efc4230a020a1401c8ce513ea208449b815d0fbe0b6461e4ab191f62a3c23c842b16c20ac444b810f139a0d9467284230072) (ReplayFast.packedGroup 6 0x16844e881cf071102862568a88805700544e789cb0056028406d89d9135a1f3447087b315ce33f41a141eb931e343c68888271552224c414853712260ad4440830481b707ac01580a1139e255c06d85a5113609fc20d85970b1e169447d850513a218f45db86fb161e1e4c28082d1067e0cdc0f08173141d07ae4ec802b0142273c4ab837d0b4a226c47d80150b3a274420d85970b1e263c3d985c10a8a07ac60e45458f2615121e3cce519f22f841e389ce8a8b15a416e8a6b03c20cf21bec9cf139609fc4e881cf04e210244dc815b02ae0a9423e8aa50e7a16ac37240fd98b6306c52589d1069e2fd45fb89b1039a03f21aecdb513b2352c3c588d513be35542de8b4715920d72050c569127100ae4e881cf0141005668589cf0a8a255c1be86f51886275c01589db0b3a276c00a8c008a8b275c01589db0b36076c2ad839d0a8900ae68589cf00560df44eb89af19ae1f2c3e8857506361bd45208957188623ec4ec85a7121a17022bfc65f0f0215fa2d3c59d180113c65a589cb09e21eb2015c37d0056273c2d389cd021618043c087b113b2190c47389cf0f021f3451f45a7959a2742015c5a1005515fe32086b30d61154e4e885d51862306c5a589cb186a2fb4278c9eb0de620bc0cd86e6894b2f4437944559b76328c0ca4283959230fc2c38c4c8057275c0158d0c8143057413f856909e20284252402b86fa276468589d7139e272c4ab86f5135e271c22a8317050621441cf839b078627440e7802b159a2742015c9cd0aa6180432f878117261d4432a8c7904a604ec00282fb0afe14d45be8549054613dc0f0802a86fb0df44eb89db03b616742d343c7878e27ac411438f99f2340c3be838e894b057413f8127156201bc252437d86fa342c4e789cb13b2274448789d10b6626d432b490f921e26d44e68661139e30742d08ae6921f273433089cf13a226b460e8ae702ba28ca32bc5a1121d16ce0e78be486fb342c4e789cb04fe0df468a85a511f616cc18d8a290f261bec3788277054a33a44ec45b393b234542d08d0b0b4a273c4ab889b13960df44e889d7039e23ec2ce827f0836195c1528bb502b6055c280847d153a0b742d94657939a23ac4e789570c0215843208643147e1f443e586070cae259414d890d0b8133a643d823c888b11146744d1593b2273c4e58d0b06fa27344ab860111d627440e78d17063629e458d87a51a2a1bec599824e9a2f27444eb81cf081134564e8827f04e130764e786fb0de22ed4152823c8b670cdc02d85b28813106c1e0840907361d7a1a7cd1317a20d3a519c27f04e227421bec9d706fa036c2d289d1121f255c44d88fb04fe275c20d81cf0c7a2edc37d815b02ae2c3c36a87930a0211f41688a9d066e1a642d9c17317cd036e06d8a29062626e43af86e5073e036439e40db8836102c1e0840907361d7c4f88b0f03ae30dc06d85b286fb106c18b85a102ba0df422a85b30736036c519890e8c9b273c60e89cc832b37140ca4439887219321c4c27f0711344e41b89d09a1b0c5c2394d0b93ae15a449c45db93ae0e7c2ed4bc18ad2073c454875e962735d46754abf824e1ebc5898bfb175e2afc5e045418b3a15023dcc7b915692bde4e682a715ed338e0dc82a719c528f62d08a3c9a13303c5524d078abe2542682c56b02d60db240ac8eb10290fe621e859707f10e5e31883969a03378462648f791ae2c5c2de88f51a7e1c0424b88f699eb33d44ed4cff80f60bca515c701183228aa67ec665162933ee3348b148adf268c2b74cf5935a21242ef44bb85d612ea592ca5f12e12bf604b81ee9457277c47bc197168e23da4f2c4cf032d065647c81948b5328245928afc847f37843744239847e08e2243c2eb090d0e2e5e1838a87bf276443f85a8872f327c0548749072d0f761ee83df13c90f3e4eb82dd085a0f3a48bc9db13423332051c501014506c615581b9008628ac02b81b0825f245c09782f299e7235c24b841519e933a63808cf299cf06f4638415f837a057a626c8f919d10d766dc8445189a0d743808ce691ef1f2447b4cf79a7e227a64eccf911823274430489f914a35542de889f19eb23d45a387010f9233ce0cb88f79bb223da678c8d513be33ae2de8b4711ea1f24674c7011bb2339e1fd88f78dd2133a222c44511ed328e2228dcc96132c2447b4c4d96123732471cd5b1add22966ac88e2913f35646b741a5834a22923b3c767113d002e005889e8e03382c38044cf9c16133a12cc259139d30de0068c4c870b21f41c2401380262b3a0a6c14d1395019603289d0826704cc4e7462d8c5a275a612cc37139921563328854849b30944eb42498492093262ac39b18a9132e26589cc869f1b6c1a7411d82ae04722dbc7d10b6d30be6178ce08db7043436d49dd824e053c57a4515873e2772111ca1f0445059e22e851502cd205e4ab8816802b0c6400a4ca18a4232822a0c1db0a812a2e0468ca282bf057c5454bc185b6152240fc5011781029604b80a4902b207c40a4065812a019424243cf88a62a4c04283ce9243010c0d8446383c6118c4904cdf88c225844f98c9a8ef30c343bc4b8d88362e32277c4f90ffd059e277816696b3002c66f4a7d8ee6279a46fcb4d14f90c760288601063908e611c8452915722ac5ac88de8d932ddc3648b7499af1bd44ab8608918f335c22445918dea)) (q (ReplayFast.packedGroup 6 0xe444e84185950a28bc1f9417d96422efa06dc78b15920f4a015ccd91a7d00564e5802b01b606140be89cf03d6272c01580db0b6e06544828575158e00541b686d3012e23ec23c89d10006073c59a82330a9218ec2808bc283d717dc4ec4195939600ac06d85b7002a06540f585750f6627620f5c0db030a05f401589cf1396091c00a8195131e00ac4d78981139e036c4e589d10bf205f437a895703e2273c015819513a2272c06d877b0f0600544c789af13021bd44ec89a1159a29044a0894515661c2c46286c703d507c60f8822d0e221c8c38f8acd148227644a282c719262cdc29b42478bee27620f5c82511b620c20cac9cb0056036c4e7818502fa0cdc4e5802b01b616dc4e785f9135e1bd44ab801513b220ec0ca87350e6615d4094860717aa1e9c4e0871b048e29143c9893b0e9a1d5c2c0419583d6273c00a802b13b2272c4e88de118ae1b8c14d8194866f17dc4ec41eb959a274206dc02b139e255c4e580db139a197c3c081eb04a627620f5c9cf03d623ec4e58015005626bc37a898f13a2036c4e68957172618043c0865f13f226043ba8337148225044ec89cd0f02197c30082c70d6a268452a4337931e26bc47d89cb139a197c4ec883b0b8217b41f2879e83d7272c06d89cd0056273c4ab87810cbe07ac12989d883d727344e789570c022bc432f89af13f20a4428081eb120e31e44ec41eb824e27440f5856d0aae17044ec41eb839e01bc5a0869115b9036e4e8802b135e273c37a89cb002a036c47d81eb0e6a1ccc566871483d7273c4d786f511f61e4c4c789d112ae260415089d910761ecc37185c1155e169c56688f10c12056c0ab87d1095e21dc354853b0e2a198c3118b0281b7036c6f081eb1b8a272c01584790b0e36d45a586a11836043c5ce8ab50ece308c48d843b193a30c461c89d10baa26bc00a81cf05422f44093850109e6331469a89d908421e2c3718d751a9623542de88f5066e31fc67089df168e1f246ec86e90ab2065c14d84ce83d7036c6f08b4b0d42306c0878b9d156a1d9c611891b087632744e8802b135e273c00a8cf912ba2a7c62b8d750f961f446728575179e0a6c0f5433797c22d2c39c8c31139e1bd44ab8c1b09e21eb45b18cc919821d4409d822a8537004408d41eb93a2073c2c38db50d0a25645908b81177e327c4ec8d4b0f1620ec46a828b1b8a16f449c88f51a6a28aa08dc45f0b3a09fc08d8c29001a2e3a0cac0150056306c5a58b9d18461a840878ab5123633e46728bcf1aea1d9c21d8c9d135e1a144ac85871b6a27440e78b2113b22e045df878b1076327c1458dc5127234d460c88d70b7a23d43808197099e1ba46ec87c9168e352c4ef41298e661cd4425885681b72b344e8402b939e272c4e8829b0b4a24a401586fb125a1bc45da82a519d22762015c02b1a6a273c60d8be11696272c0f586c913a20a6c19b85a5002a24a45b083eb18b617546188b9d184630e45de896d186a33bc1c78d3f05321a840878ab517be33844d68d7501b623ec6f08517193a108467c86cd19ca129c43c88e3168e2f44208812913b20e546dd878b1946235c227819483d7273c4e589d10536169449481eb0df624b43788bb5054a33a44ec41eb805634d44e78c1b17c22d2c4e589d105360cdc2d280151252273454d8b6107d6316c2ea8c31173a308c61c8bbd094a2fb4677838f1a7e1804350810f156a2f7c67081cf135a35d44d489ab01b623ec4ab8de1131e145c64e842119f21b346728bd1078e21e44718b4713b21e2c41d879f11d6235c564844f0a8a0bfc4f582b30efe07ac09484548a8b273417a8641166615821aec62b133d0cde14d85a302ba274413f82708537005406d898f0056273c4e589d1066e255c47d835d054a0a844e6860113b220ec3cf87b311d61584321834312ca093c38a880d053621c4506435d8056273c06d833712ae2f444e88c31113637845da86fb02b6055c5738d7513b234d45a586a11836043c5ce8ab518b62f7c2ea8c2318722ef467089cf17c21ce46728ced071e34fc00a878b092e145c64e842111ae2d1c227835d0b3a31f41e9435d96961a8460d810f173a2ad462d8bdf0baa308c61c8bbd19c2273c5f0873919ca33b41c78d3f002a1e2c24b8517193a108446b8b47089e272c4948c29139a2d841e98a9b078e322219bc9d1039e16841c440db81b60d742d28587005634d45a586a11836043c5ce8ab518b62f7c6118c31187227442ea8bbd19c200544e5833709ca16746ba8de11b6a145c64e842113b21e2c46b85bd1b8a23d43808197099e1ba46ec87c9168e352c4ef433786ba0cdc2ce8d7516c6036c2d289cf1bc22d2c3508c1b021e2e7462d8517156a2f7c64e802b1a6a10846118be113a230c42ea8c39177a33845e88dc50e72154c677838f1a7e161c6da8d4b113d0cde4e5801506ba036c2d28337139d0df64e785a5066f27343e6895713a230b437d836713b2238467e833686bb316c60d8b4b1396151454d835d13a20d3c4948b6086bb00ac69a80db06fa15142ad8de116c22f445f08b4b13962a6c1f586a11836043c55a8c5b17be33842c3812704fe35d428b8c9d0842005467c89cf13a2154c66c850115b234fc1ae85ab88be046c614455b925227422a2c9cd125227421bec015139613944e6892913a10cde67d836c860b2b644f88bb081b7) (ReplayFast.packedGroup 6 0x6c601389cd03a2049c28081ed08f20e5422f845d149e11844eb89af0092258417c89d1055604e4327809513b2121464d883b0d0a0eac39984990c0e0b6454f81b10a9107b601389cd02971404093870704fe053c45e89d10042052c17941d1804e27d44e8412988fa106c2094037804e272c01b8129024e14040e888cb03da28dc4ec883b109615d413f839503fe0c5c51e41ff87d624643f98333175a15b41458719172107b601389f513a107461ca89d6828f275c16e83bc8253009c4d789f513a100de4ec802707e6115424d89cd094a1eec02489cb1076212c01b847908c2258417c89d106aa04e4155864f012a1d94645870d028d00de01389cd094a00dc5a586a11836043c4e58027139a0fcc22a849b094a24541b189d102720aac1ca81d117a20434611891b087607b46a5814b1862049c2808707085635d469a85871b8a37840de8b631b6a0774094822b17c606a450d81f304aa33e464e8ce119b2108467b403793a2052c1558139024e1404383883b04fe246401b833305e607fc2dc8093044507b64e88139002207b2252c39513ad126e0138317147911564d783f3804e27d44e843eb935e28dc32f884b06ba15d436a8b910c5628121f2c59d19090f760dc8920879311f43bc43c78a82276a1bec5a5135a2c4a0a3c1470ae90d7632f86ff06aa15d41ae420398362c5c43a802315da30d20c2cc1b18da061207ec43f0ef1009e10180270b3a276a013c9d9004e0e5469a8ce516961a8460d8363021e2e7455a84311846272c10180fd139e169448d8861084230c461c89d10baa2f845e8873913ae13946ba85a11bc216742c38db50f1637146a588d50b7a23d43808197099e1ba46ec87c9168e277c52d8d1318fe316c0ca87ad0afe33240108b2c86bf2cac38741c99676073c0e440fd93b2272c07e835f004e0e544eb86e31aea1e2c69a82030b3e161c6f08b6319ca2d2c3508c1b06c6043c5ce8ab50862308c6da859d1b8a2744618891b0baa30e41f2886118fe108452d88d70b7a23d43808197099e1ba46ec87c9168e352c4ef40fd8b0e0d7c6f08b63139a0054013878d19ca2d2c3508c1b06c6043c5ce8ab50862308c1018be1139e36d44e58c5b0b4a2f7c43085970b1e16746e28bd1072a31a44eb8d3501fa1e2c2108ced14b6154c1be86eb1aea23da1b1c10f0ecd0d7e2d08202844f0e14388408f86ee0d8a013c9d91396005410183c7004e0d7c4e889cf0b4a163c2cb808f13ae232c13f816b1076180447589570f76212c2b789790cb618ac32182270c920f2437d8057157a1624133894912861c2c62e84ac87932edc5e28bb4845f12dc52784b4811f09fc09381cf0ad227dc04788a909a2283c0668117045e09240208be70c760ba416d8499061213e41ee435f8b3a276a047c56913ee023a013c203004e16744ed408f91522c3a013c02713b1017602e8186804f0f1c10185a504fe049c4e68015139e272c21f89d1039e0a844ab8027011e049c2b48647141e13441f98abe811f275c465883b07d611e4010863b0a02128450e856d05c2023c38c8bf106da22c416782f707920d7a1f5c95718ae0fac3d744118df61bd461643f388f22e921f5c6fb17690f2604a811686070c0c2e343c78b42080a1dec41b0bb501161de804505e50ef64e680f916a9080e1018cb300290b0e3d282c3102d0cde41d89d88407274410182478b2a276a116c45f03b6155c093827f048d080e5a58c1b186227442ea8b9d184630e419b8c7f032a073c00a83eb078e276441d8c1b16962e746118c31187227442ea833718fe080c4e881cf1862005460d8be1139e2d2c4e58bd107921ce43d6822d199225b44f58b6316c200840508b2d0ada27bc11b885e840727644e88c1b16962e746118c311872175419b8bbd18b631fc00a830d107627440e78c3118362f844e78b4b17a2049c13f85010e72080c3d6822d17ea33244b689eb16c212b432887d3085205bc5488aed17e201bc590808b0ada0ef413343eb93ae15a445489f703e106565a5819513950f965f089cf16962f4439c822c878f272c45d8c1b16962e746118c31187227442ea833713b231fc6188c1b17c2273c5a589cb17a2049c28087390f5a08b46648cc116c200841798b2d0c760b6433c849886c700dc40f4337878e0d8c19b89cb09ca274449489cc878f275c1ca436386c6276419b89cb0dc50d8e4eb83948043274415081cf003e00845908a2304550cde5f08b4b17a21ce460d8b9d18461a840878ab512361d9c21d889713a227646f08015139e0f1c62d892916c2154c6778867066e0f946ba8d4b0f1623542c3827f024e27446da839517d234d42d5836313be371467543e593ae27dc5e043d384fe073c4c685e8879309fc0e78202878f306c5a58b9d18461a840878ab512361d9c21d889713a227644e78d4b04fe161c4d786f51aea049c6f08db513960e542808be913ae34d42d5878b1076108446a8dc519d6277c52d8ce51196255c163884b0f7616ec3f3876512f216242d7862b128625243b7870b04cd080e0938c8f04060f244e243bf969627fc4e541d983b227c44b0849a872b15a449c438f8dea250c4a78a7a866f327c3c6429b839e07c2123c06f014508ce0b5884305e108b65e884f083e309fc62f417d970205f20f5c023199e0bf20cac9cd16c22a6c1df4015802a))))) (q (q (q (ReplayFast.packedGroup 6 0x2744055811508f2011c1d58b9d17c21ee45ef86a10a3e2d8c01f81a912ae276c4828cb31bc230c441d8b430b0e36d44e5878b1b8a0db41a18607126e01a46ba80fd1a6a126c6a58ce510c2108446a85bd11ea1c040cb84cf0dd237643e48b4713be023c52d4093917623843e68c75115d023e5e8873903620642034c8e119f5011e16d89d913a200fc0d4895713b604544828479087e02ac6598de1061a140441d8b430b0e36d44c989cb0f16316c6e28b4b0d4215ac2f184a50d9e0db41a186071aea03f467284d717a234d4548810d111e147c5ef88610842011c5f087391a9623542de88f50e02065c26786e91bb21f245a389df14b6023c579404793a20a8409c8521029e013c023812f00d2024c50f80eb03ba01cc59a411593b6276416d803f13a220ec50c81a919662d0c2088714807f316c5a586a105b627644e589cd15362d845ce851f111e2f7c4ed8115007e3414672886110762d0c48286cf0ad60d0c1b685e31aea02ac6598de1061a1e342808c3113a2161c6da89930f16181c26b8bd115220e4c6768867193e04b44fa89d0825b2f845d989cb153627646e28b4b1a6a0c143758449011f0b0c17e403f822a0b6c4ec89cb139a276c41d8b430ad6178c659850113a2264c2ef85c10c4a0d944d189a103ba2d3c04789cb0ad60c344c9863910761c5430383430cfe1e9c40b8a4506f20b7c268833b085e2dac01f887d0a721a5c2a6411593a227d44e740ab93b2276c16d883b13a22d0c48088fb167e1cc409689db13b20b6c41d899311f624043988b4301560454646860713b623ec21c411593b2276c16d883b1326240447d80ab167e26844d1873103ba2d0c08a412d8c0e04b4646843913ea273a096c7310f660bc430389a1134623ec4e589cd0d9e17f409689cd11d620ec4c989d111f618940ee89cb053e04e40a784b503d208844bf8291012e1a9c29986b714aa2acc3fe412d939e08f45d18a790efe2acc4388532811f106c186808f05ba332c19e847d081e0d241a28b7281b731ec06d4115939a23ec4e588eb0f66181c21c8ba30d9e16840ae8941128a29541368ae481570c344ed89d10c4a07744e7829f027214840a7856707f204b4035899b03d220ac0558453037606040bf80cf05d204545b2834088731a4c08440698272013c650806917a509ee28082dd0836168418b82ad08720574101827b098613a4251855d0a1103f64fb8029194e03f2047c50108360c344fb8b3b011e33fc25bc923022d0b6e16d839513ad0b6e16d89d10542136425b89d70a1627d45fd815b02ae273c00a843f07922b9a26cc9db13b212dc19589d10e5e1cc447d82db09b2104438a44d993a227d44e744b7991a0b6e4eb82db13a227d400a8501028e299c19742db93ae12dc16d839489a3255c49e81090f4e21343ca8a79102e1fcc26842db93b627344e589d90ad6106c47d832b0e5e181c16d89d9065607741c442db85b604243d3884d148a29e440b84d1861a320a25bc9d113ea273a25ac14f0b42200a252c16b12f1126e4e587f3026d0d3e4228a18844f316c11381eb9a061d1c58b81eb137d0c3e1878a70848330c461c89d115e62ef41a78cc912da0902234c1cf07110d3e60d89cb139a2a6c5b08b4b069d0e5e67c839687d7273c5f18468863b161c1f5419b8f76164c0ae89cd11d628f418e89cf12ae2074407819b0ade136c40c84fb0ca618cc32086590b6a1dfc2c14499939e27d44e844839aea2d1a190c8fb064111a60de89a48857276c215445593b610aa222c9db0e5a26bc4e589d7132618e42348ccd107617042b1836d158e21b4314441d8b0e0faa1f9c0230c390fae5a3844f187e31342d28444871316841c443bd9832296c0118ccf05fa2bca1d5c9cd054214840a7804f15ee04e44588047025d0e4e6188b4b16c21b6c0c8437b85422ed431e8b0e86cb05ac4ed856b0c72232c4c9883b0b82177c28c8b7f04661e5c4348bea83ff27344e5816b13b615ac4eb86391196264c41d851b0b822ab442987e30ac626ac0bc886510da1b644d9865303fe17d413685b48667177419942db93b626442e0872f181901364e7829f025a04e44fb804d1502045c0dd807b05e618ec17482db164e0c2425b837b14150cce5a3844f05050cbe4fb8116864326b44c4422d91f613641164305983223da143ca5b19e1089e4fa8be083ff053c4e78bfb1396164c4eb81ff0c72232c2f585f50ac614e44dc8777054a28e4113422d86861b32111c9d708be15e4384836484071074143832e833715ac3dd816b14f21e9c36c417b82f6066c2a241ff93ae232c4d941d1829e338a0d8cb4b173a272c5398ad316ee2dd458f86c51659064661c824482bf31ec471414b9a962292089c9cb139a2a6c5b08b4b1846057c26540a18142275a013c027006e276c0088501024e155c13f814f060903864a68a54806f272c01381b103a2161c54d803719ca36d45a586a118360d8c08781671bc213946ba81ff135e27646a5878b17a2049c2808395029e043407081911a6a044c6118ab5045a14140dd8431167237142af856513a230c448d85d5190a30e4430859708420e4c46a85bd11ea1c040cb84cf0dd237643e48b4713be306452d8bcf18fe33e437989a716c2120c0a541ed93a217546188c1b064207b20ffc02713ea27420f6c6f310b2080a0e8c39513ad) (q (ReplayFast.packedGroup 6 0x1c01f85a50042005413f89d1039e09d2010c9d7072a272c4e6800713ae276424c89d1007e276c2b5806b13ae0b745a586a116c2272c4e68a9b173a1e1c5e886db0e9e1d9c62d8bdf0876001c64e8d370842276424c839319c2052c61889d10c02255c01f89db135a35d420d856b11d633e42d28dc5029e059c2318de1045a008467280eb067a0f046a58ced08fa30844b082270002249c1768d3f0f521f440af8d5506fe1b64199406b806208b401bc9d701d60b74280841b028e15a408b896115f20e6c62a8071016900c616e8501139627444e6860112ae26b420d88eb0b4a24c4497831708ba29e458d83c10a561ea41278c55054a066c25b402186260c646104007807e27442d2892913b200843c589d1039e00fc4ed8007135a35d45478587006e36d42d28c5b1b8a2d2c35089cb16c22e74447851f17be2f441ca838913ea132c56a8d351bc2273c12081ff1a96225c6728421050d008601f89db135a27442d2800f13ad006600c8020800f00fc2d2800712522742003c08113b201ac3c58c5b16961a844e589cd173a223c5ef851f000e196c01f89db135a35d45478c3113a216946e280931a6a00c44ec89db00d620ec4e5898f01261e7c69a80810f16316c5a586a1139a2a6c5ce888f17be00fc4d689d10f4227d46728bd117c20e4c6768a5b007e32cc6f08c5b16961a845b089cb139a2a6c5ce851f111e2f7c430842111ae35d461889d10b4a27646e281cf1a96277c5a3844f0506355469f87b7089223ac30080a88063306c0e785d504fe0e24089819504de378461c87bd17da2fec44b803119de108446b8d4b13be2d1c22782831aaa34fc3db808e815327ac0bd88fe8127001c01f89db135a0c344e885a508360f04456839b161e09fc138408f845a3392040c9d113ea273a035c03f13b626b44eb830d000e106c456839b0b4a0f044e88b0f04fe09c2003c03f0b4a001c49489d08063296c3668ce4800f01ac4ed8031131e276441d878b18b62d2c3508b611396273454d8b9d111e2f7c28f803f135a35d461889d10f1a16946e28bd115aa1b6c12088971966003c6f08d350f3e108400389d90f16316c5a586a116c2272c4e68a9b173a223c5ef851f0db62b54120889713b600fc2d289d1001e34d421087a119ca296c46b8ced1076263c3cf8c3111d6180404089f513a102065f08081011d001e60d85530baa27d46778be10f32352c46b89df168e113c1418d551a7e1edc58b8ce5000e232c33888fe811f276401f85a5196637843c58d751b8a125c5a3844f0506352c6aa40819a7e1edc224896d13d6330a035c9d113ea273a018c03f13b626b44e885a513ae003e18683c108360cbc007815b006230dc1ab834b103d01a6564831c807f00fc034801513ea2742034c2db13b600fc013898f13b220ec47d850513a218940348b810542139c2298acd03522f444fa841100d6316c5a586a11836043c16d802713b2276c41d891517be0d8c21d8c31021a308c61c8be10e72344c44b8d350842272c4c7879f1bc22cfc4d089a311f6255c57386cd0daa18246728941128a20244038ced14b617bc04081ed0f6e2d8c60d8c5b186a092c47f40818f16235c6ba8d351a7e125c5a3844f01b501ae6168157005210fc186841b06f60f241688321067901a601f82db004e27644ed883b13a2272c4e6850513ea273c1c48de100d200fc13f89d10a0a14045ca89f714ce020408b40699a6a01a467284e118b600fc4e885d51862306c5a58b9d184630e45de819517da33bc350810f122a2f7c3cc89d905b61e2c3db8d3f092e219c1b1843b112e02a446b8dc51aea10745648d4b1aa901a64ed809b0f7501265978846807f03f44ec89db05b620ec4e5803f00d601244828b431a6a02ac034808f191a378467280931aea33e42c38db50f16316c6e28b4b0d422f44086888f0a3e2f7c64e8bcf084204545f08739077a235c2de88f50e02065c26786e91bb21f245a38d4b13bd04564fa89d081fb02ac1ca40eb8632332a047c06b12ae272c4ec82db13b620ec5a18049120a024c4e8806901561eec04789cb119611e42d0831702ba019c13d8cd2811f0e54208849b126d01ae4e889f5139d012603482db13b227444ed883b168602ac4c985df0b82286431281dd191a01242088714809327441508501139e074409c8049092a01ac66f81170c760b4c301860d05ce0bca034c03f19f202ac28082db13b230c44e889db10762d0c2c38db50f16316c6e28b4b0d42272c4e68a9b0ad6178c4758b9d0c0e35d4447851f17be327403489570c0205945ea87a90f4a1e9c367834305e220fc26b84df0bca0bdc5e88ce519860e4c5e78ced03320e5c11388ab011e11e407589931076272c2d0831702ba2bac03382e119a6192c341886b0d4d03ae6f08cf31a7e34d420d82dd18aa0cd408b807b11d1023e4ed8993139618e44ec883b0bbe1c543c988690b42057422e8aeb070e211a034c9d113ea273a023c73110aa21b45fc403f93b60454482847905b627644e8803f035200a40558cb31bc230c441d8b430b0e36d44e5878b18b637145a586a1008e2d8c1d58be1173a1ee428f8bdf00d20be41978d4b1a6a024c6ba808f0352255c41d87bb0936104449b408f99ca218421088d50b7a23d43808197099e1ba46ec87c9168e277c0478a5a80d3316c5a582db13b2) (ReplayFast.packedGroup 6 0x11601b80070062009c4ec89db13ae20ec4e789d1139604e44c788fb12022cfc31289a3134200fe399873503ba23ec4e6865f131e1ecc475804d0c0e0e0c2ba81a110e606cc35c86810d062acc18380e1127d00de0228007007e00dc37a89db0062009c47d879313b21b3466b8a410f961f4428085750b8215b44c789d10c7a106c013827f197a073c0e480150272053c64281ad0b1e165c5918069171a14d40f08a10808b272c4ec80070062009c01f8037139a1e0432f86f513b623ec66b82c71482180447587cb0fa2250426685751306170201bc031004e00fc02289db000e273c02d82a70aaa29044e880810a0623ec20d89d9029e00645868c8505e6163c2cb82d7006e20ec4c789010f66159c3b187350e6615d40f08607066a10045b340818c7a273c20d8043037206b40998151154a0b4434c406988362c3413f81cf190a2c8c2c7859705ae2a741eb8aa5164e2b6a02dcb4b0d4200c460d810f139e2f8c6738ab51846009c003803f17a21ce40de818506c610ec02d8c9d18da01144ec8dc513a230c42ea83eb18fe0e5c04080450062009c4ed8007007e273c0aa89d913a204e41558069139610ac37189d10556055447d8019161a09fc0e78c8505e615a4202840305ae026413b40819aea273c0aa86fd0dfe274409c82ab00d2276c2a78cf911f6378420d8019161a073c3b08c8506d22efc1158c8b0fb624042c78597062a34dc11a81e119c2021c69f8b171a0633b46728c17035e2bec1c08b270882031c22d406987ba273a02dc04503522742022c0311836273c5a586a117c6339c611810f156a00fc6f08363004e001c4ec8dc513b6272c4e68b61077e2a6c0228cf917a206d40de8185087632741cb863113a230c409c81f319de336404080690aaa016c14f89ce80b7023c4ed8a41128a25044e688eb11f6212464087cd0ba6254c38688b510e6016a047cd7519ca22ac4e88b0d039e0da404789d113b620ec01b408f810e34fc6a08d37094e0fcc59f40878296057c20e8ac91a963552034c007007e1bf44ec89db0dfe153c4e78031004e055404089cb13a22734475865f11f6106c14f81cf0eba1d840348c8519161f6c2b489010376163c2cb80970c3a2a542e882d7164e2e1c0f086bb07b20fdc22d40818062009c4ed8007139e02044e781b91396273401889d911d6001c4ed802711f6055437e86ff0a9e01a2040ca41029e06b2034c9d1139e0a7c0e7875d0ec217240528c8a809b1ecc1ae4045939e14840a789d1053e266c64281ab07f206dc2c7804c807f00c401f80450029016e4f38537149101164e881530b42222201fc007007e00c44e883170836009c4ed827f039e15a40438619138d00fe0b389ce806327640038031007e01144ed85a513ae33344ac883b113a245c2228b4304d2099402d89cb0ee21b8423c89d113ae264c31c883b16221c14229830d13962b1c2808127071a3314170835f05e5016e4ab89cb0ee21cb456386f50ed61dec37089cd08f225644e889d7132618e441d8501169e049c0408cc505f218a4552809710da21bc438809d04ce192c5b588c5119e0b8402d8536808f21944348584808b27640038a6f072900fe4e7850113b600c42d2800713b2011401f8394808b275c41d8ccd024e311c66289d1053e053c0c682690c3900fe0038a6f13b100c601889cb000e1dc44ed872d13b229bc4d7803f0dc21bd403489d7088a20ec31c89931686333448b8c61188e274450f89a3158e0a843b5877b008e14040938cc5011e0a844e58c6b087e2c44217804509a9023e4ab80810c52025c436887110de099c3258b6b118a233c17089e70c1a016c18d8317059a161202dc33f00b612ac41482f3101a03e4074408192ae268c4eb883b13960db430385ff09ae294403582670092233c18b82c880d72194434880a808f275c4c98639107622ec5fc804710ca2d4a034c9d9000e29bc1ca4067930e276a01fc9cf190a2742018c9cb000e27344ed86e113a232144e74021918a14da003c007007e169449489d0800f001c01f85a50042005413f85050a8d00864ec80210f16316c5a586a116c2272c4e68a9b173a1e1c5e886db0e9e2f7c0038767087632744ed803f07260e5c0338d3519c2235c0188de10b0e371403489db007e16944e589d9000e273401089d10f16316c5a586a116c22a6c5ce878717a21b6c3a78bdf0ece10ec64e806b07260e5c0338d3519c2235c0188de1186226b46ba8cf91b8a1e846728ced044e34fc24b8b47089e0a0c6a58d5480d336d41be8d4b13bd019e1ca89d9000e27344ed803f0b4a008403585011396106c16e808f00ce2f840188de118b62d2c3508b6115362e743c38bd10db61d3c5ef8cf9072618c43b3843b193a0e5c4ab8c3113a215ac4d68d75135626a43c58dc50f6608b41a18ce519da02040f58d411a9622ac24b8d5511aa01a2047c9570c0223ac3d2852b06360592033c9f513a100c600389cd13b600fc2d289d9004220ec03589570c02264c4e58639151e26ac4d488eb126224bc18b815d02ce117453c880f0062019c3d287a7049e0b84335877f1656192c4408869131620e44a5865d09ad02065e88cf913b6073c5f089cd0c0223ac4e58a9b16c2316c5a580a90892129c6878d110532209c414824f0a8a1dfc15b82b500e31c2c29b874080d727444fa89ce8043))) (q (ReplayFast.packedGroup 6 0x252c2808a4d0c7612f41a28349198e2dcc23c8bda819f20f400840bb80220c3401c842313b60a144ee89cf01761bd44d78781139a111c53a843510a2023c0ef89d7020e22745a8815d08f2256408840bb854a0cb44dc81df13e500464e880bb025e0e9c1d48b0f073a275c4ec89dd139e046c37a8957050a079c5c7812d04f2273418d87bb08461f343e587d1054a18043a888eb179214c409d803905f6115c157828f011a12c400880cf0fa21f2c5e487bb139a0c6c49784f715822bbc0c540cf819e1da43aa86a509160892067c6f50daa2b0428180ce825f02ec2f489d0825b273c37a895703ce1d0c13c89cd054a18043a888eb14f224ac51f864d04ae1e9c12d87630ea619b42bc828f00221cfa08dc11b13a104a629e898c823702ec0f3832d154204a405d81e715420cb425786cb13ba273c63389cd0102265c389895712de25a408d4129895e15e429f411b939e273430089d911d6258c320825d03dd04664ee89cf0dea27343c08132817727440e789d90175034e3dd89cf12ae0acc61d40cb935e1cb45638b9a817727744e7899712ae276c4e882850196273454b89af0a021f140ab815d0072034c01c842302ba276c4ee89cf058e26bc4e882a112ae0a1417c8515012a275c4c9883b011a245c6668c6312b2326c52887d10bfe11fc04e819f00d6183c15e8a8d10660b2417088cf0175034e2f88aa503be0b4c3dd8c5718b2015c2c8890710421fcc3fb8a510c16153c3178bab0786309c62a40cb93ba273c4cb89570c020204307813b13a2276c1428423023226bc3708c6502661f1415080cb01a6055c0ad822112b233344eb814d025104664ee89cf0c02265c4e889db12ae1c4c1968be502321eec40887f10b1104664ee828513b6273c4cb89570c02020415981190a0200e42118c1311d604b455089cf12ae18044cb8081056623ac1f1811b029a336c0bd8218825b275c4c9883b011a278c0968037151a0c6c1708811066a04bc1cc413391d6276c4ee89cf12ae04cc4ed89af0e5a264c41d85c11686234c11e413393ae336c326824311a6199a097c123038504b6256886d03e9046e4e7808111d618044ab847d159e1b2c0a6817b12c5046647589cf0c02255c397873104a6181c5ea887b14f2258c47982c104b6095c32087030d7a196201ec83b13261f9c3fc87f5007a28e4431411596222dcc23c8cae8227079c11140e78af2117c07384a9061a108c5498aa717422c1c260848d0922269a080c8e502010446588830d149a03245d4852518561d12087c27d0fb9041655d82ba8203198458a40fd9b8a36d42c387c91a01012626785870091031e0638511136503e65b089cd1862274453488c7022102166558a5b0b7a277c04240eb8c4207f40514085968e00566e28587002900fe0458689007d007e01c842d014e207c00f8085079e040406240a785ba207c2298123032606fc0538b31152503a619882d913d103861d189cd00720a14216815702b62c3c5b8807f062225ec06240db86361d1206ac5030e89033e577818a818f031c4eb40c996221632054c245015227ac4e440c7916e170a05ac96d0f0a23fa055c34b061102a65b082b1020a2732052c46702b2046204cc9590bbd002e36b800a812724cc41b895f0f79023e16e85011822242a029c9df00a5021e11c822880a716f45a3801480570d3c4ed40158f922c2400a402799f200aa00ac04300922792008c45f0911001e01380070b36274400885790b99004600380270b3211bc2f980151396009c00385f3139e274400889cd0dc211a200ac30f0029009e4ec89d10722272c0038011139a274402980270dc216741e94081854a1e044dc40698de232541a1405b88860422013c0070b3a274412380070b3a00444e680530042009c47d89d1000e272c02d87810cbe1bd44d787930c0223ac4ab895d184a290423988730d72250464289d71332096466a879e80b7274400381d50aae32441d48b850ebd014e003859d13a232144e740138a3a0a8c1fc400d801a004a026c90319ba2362024cdd9047d0116677886680873784380403f863e272a01bc563009100c62c782028053078c5a7402191de15ba00bcbdf0a2e3272008c00713a2005c003859d13a2001c00881e717c900464ec800707d2274400381e7000e274401080110235008601b89d700521ecc00a899d139e1bd44e58771000e27442bc803f006220ec4d78a4111f6283466b894512820a843e880c905e2198c314876b10da1dec0108b02806300a400a8031000e2744021847505420a6c04a83a90d3a07e424240438062001c4e884d307520e9c0f8403f806e00a400a89d70f66273c4ab800713a215e439687290e56280430382f70bfe335c3ac8965027628440fd8477123e12bc0fc8b9e806f2b344e840318b3a001a014c031000e274401481e7169e30a2018c59d000f276c00389af0086276c0188027006e275c4c789d9000e20ec4e889cb0f3e01144808b3f134626844c7883b11f6189437a89cd0bee255c01f8139172501164ed89d9006e275c41d8031004e240400389d111f61cd439986f5159a1c52021c0070062009c4ec89db006e275c41d89d1008a273c1558139131e272c47d8901167e1ecc31281dd0e6a1ccc1aa85750cc6181c66881a700a2010c5bc8b6706a6187406780d501a2014c0d18a43148d) (q (ReplayFast.packedGroup 6 0x440068285025227744e781e718ce0cb43898273132a2734151800f13ae264c03b80c7000600c402089c480ef27744e78011001a003c4eb8993050a079c13982a3132a14bc094842300720c34046855103be29344a5850115260f841b88571171600dc2a584eb04c60bcc442847b0a45018e17f800d050a04a400889dd139e079c633832d0e26003c1398995139a0a8c03b806313ba273c00681e7132e264c0088285135a22dc0188971006619cc33786d906da117c0bc88430f5e2ab43d48525011a314c663406380c6271203bc1df007a098c1f04063883215440208c9118a6152c225878f038a13ba020c4190aa2079c2bc845f18a628c43c780c9097e098c17581168063079c4cb852f135a23944b986730cde0db42bc8c9108be1ebc29280c904c603342438116801f03ec142827118ce079c070400d801e0bfc4ed801113b214bc00689d1088e00f402080c10022003c17f89d9006229bc00689d1088e00f45ab89cd020e2f62020c011001e0bfc00689d1088e00f44e6843f197601da01ec42300720c34604403193a2003420b89cc801b276c00889d90a5e27744e7828513a200c437a872d135e0034659804100ee275c623892b16862414469867b17fa1db43b9803c8083004418680ca8063276c4ec89d1002214bc1428271065a055c01880410f8631cc060404180620c6c4ec8011084600e4047840b12960d32018c42313ba273c4ed800f13b2004429789d1006201040538099050a09c417f89c500c5029e4eb81370ad605ac3cb86d880c7055c142803910b62bbc0318453161e02bc07f409993ae276c4d680a716862c92020c9d913ba273c00789db13a200c44eb8993065a004429782ff050a108c01c830d011a252c2298aef0ad6010420582cb03be14044f98b8b006e09cc17088ed0d0e1a3c33e8ab915c21b641b6886b0f2901064d68100806301dc067400f801e276c00889d90a5e00c400689cd0f760c6c0088285107a108c01c850117b2275c5c588a113262a2a018c03113a227644ed80110a5e003c05d87c30b8a0cb40ab8c73018100c646689cc801b29bc4ed80110a5e26bc4ee89cf0dea0c6c37089d101961f043e3810514fe1f0c0088013005232cc18d8285083e275465d800d07362b3c0188b0f005a010452c8a6d01862bbc1ad834b076e0eb41dd81030612128c179847901320452082c12b13ad032e4ed89dd139e1b843c0828503be04bc21180390a0223cc42d8aef0f12018c5878bee81831f844eb8285084600e43f287de81772744211800f063600444ec8039011e102c1658bd9138a276c297828513ba273c2e2832d02ae31cc4eb8993011a077c2808b0f13e62e2c01b8063010204b2047c9db0fae1f545bf808f020a275a007c00f13a102e648289d7132627744e7892b017219ec25689b30076158c214808c8173241437a88d30bce0942053c9d7116e276c4c98843120a1e5c67a8869186501de4ed8011050a27744e7841f014e00c405d89db0022276429789dd139e26b465989f700ee1cb41c78067017227345ff8515076102ee4e2839b073e2c3c13886f5135e004c01480cd022e2da4205802d14b227341ad834b0dc229b440283b7075a0eec0818309094624d461e40b98e5a1bd44d680210f02063c33a83b5116629f203bc9f7005232cc009803113b2107c14285c5065a234437d8b0f08fa27cc4e6807b00ee01fc139840d174e087c10880c114420874409810302e605bc50b88010eca0bcc2928ca8814f00444ec8a6f01961714196815718e5003e4ec89db0176003c4eb899300220c3436e8285084600e4046856313ba273c2568003014e276c00789d71326004436e8285084600e4046856313ba273c53786ab128e150c3ad87130b8a23243f687f917b223cc37d89cd0d7e16242fa861b0e3e28e2053c10717b2102c4e680a7135e22745a8878111a6295a053c9d713ba276c4c980110dba0a142118039011a158c25689cf139a17d41658003110a029c2e2832d01720a9462040b9817227344ed89d71326158c465816b0ac2146c43689e28173140442d8aef00c618ec587896105a602e430689d2820f140414284230072003c4eb808d13b6264c008830d0dba27744e789ad110e2d0c17087f30f2e32cc62c867f164a0dc423c84471891029e14284230072275c04689db1326004436e8435138a27344ec89ad110e25c45a1879714bd003e008830d0072108c14289d9020e0e6c1cf8b0f04e229bc01885010026003c053845515dd041e4ed801113b214bc186803908460a1421a89c5082627344d682cb087a2e9c5778471019600c428089f7161e029a065c9db13ba273c5378713064102ee4e880390846276c008828513ba273c05d81070dea26bc0978851011e275c44e8b5108f2032c4ac830f15de0442083c0bb00220c3401c842313b60a144ee89cf0b8a0cb40ab810710a211f44ec89d71326023408d8bd908160b2c0ef8501161e2e2c01b8063025904be4ed872d13ba273c37a8011061a00e42118285138a104c4ec897d0a5e2bbc047894b149a18ec4eb834506923184663412d85c212b444c861f0cfa1d2a08dc5c502ae0cb4083847d13b2046c0ef88d08237276c4d689d7050a2734080885b03be018c08b410780220c3401c842313b60a1421a89c5082627344ec89ad019e275c4c9810115de) (ReplayFast.packedGroup 6 0x275c4ee89cf000616942ce85a10022276401189f70b2e163c16e830d050a140400f815702b62c3c23e856907a1008e4ed809b06561f1c3e08b7e8033000c2ce89db003216844ee89cf002216944ab87bb13b221344278979127a29443f84019800616942ce801913b6264c4e889dd139e00444ab87bb13b2212c01186f906862dfc50c86af005e27744e789d10062107c00880030b3a276c2d089dd139e11e42d2895711360a142cb858f1a0a011c01c403188222732017c62d00d6180420889cc8047004400c80030b3a276c4ec85a5132627742d089cf050a00c44ee80030b3a276c2d089cf002200644ec87bb12ae162401189cd0b4a226c2808765005e00cc020402f80222774001859d13b616844e789d900321eec4ab858900462734280802f14c500c6018808b0c72216a023c813100a0f341e58103094500c63dd89db12ae16242b187eb14a201b402386ae805f00444ee89cf000616942d0859d13b6274428a89571136140458782d5175d008e4a4894313261eec4e789570c020084475881109f615ec40d87e9137a205406982b70efe01c200cc01913ba273c4e8802f13ba273c01189d713a200a4016847d13b201a417c82ef05aa22fa017c4111399008e4ee89cf13a2008c4ee89cf13b2275c001859d13b601a42b583ec804710444e6401993ba273c00185a50b4216744ed801113a2275c4ab889b0f761d94280802913b20064019802d08fa008c4ed89570f5e226c28087bb0eca341403a40238082273200cc011000616744ed85a113ba273c2d28957113627444eb89d90f5e140400c89cd0a2a008c16a8bae80472c3c5314019800616744ed89dd139e00444eb8d0507d90046001859d13b600c4008883b13b100464e88011000600644e6844717fe077c4f9802e8033004401889d9050a108c01c808d107a000c2ce89db061a14045c582e11756252c1b98375132600dc4e885970b1e27744e78885003201fc17c81e506da17ec0178aef00f20244343867d018a08ec35a8073054a121200cc285084600e4046883d000616744ed830d0a022e2c1708bab132600dc4a589d10b2e163c2d289dd139e31143e78bdb03ba2194436801900462bbc343867d0b6100be01c8423061a252c28089d1050a165c2c7803d0046048c2b98b29030d008e4e8845302622ba41308086803300e4211830d12960dd4280874503be27441428bff0542045c2408485013a289401e8079018900464e889dd139e0a14211803100720234001859d13b6264c1068ce50b4216944ec883b00a2000c2ce89db0062276441d89d10b4a27744e7801100d20be403f8a18802327744e780030b4a16744ec89db006220ec4e889570022316c134826502321d446668c4708fe01fa008c9dd139e000c2d2859d0b4227640088db513b60084300803110762d0c5e889d112ae0a142118039011a264c1068ce5005e27444ee89cf000616942ce85a113b2004401481df1b6a23ac4ed80210c0200c441d8b430f16352c5e88acb12ae00e4106842319ca2f84398806d17aa181c38a82f70d860b344b582ef0f4a284c50a88ff0efe31c43dc8bdf10c2006416e807b11d2301200ccd351956008c00c869f0d4635d42eb88b903dd00be2e080670d5e11e402a80290a02077c01c842305ba00bc66d847d0c2230144f982ef1022098c34d405580aa0a8403f82f903ca11fc5ea8607074a1624035877f10660b8c16440559a6a276c4e789d9004220ec3c58d4b19f22f845b0890318d21ee45ef8861179e32ac1de802313be2fd45fb89eb12da10543d58721058a0054259848280a327345b182a100a2240c3dc850100ee015469a8d750032316c1358127031101fe28081df00720a1421180030b3a276c6848117161e1e2417b86951879008e67c8acb18e21ee45ef8bcf13b21e2c6a589db16c231a457983bd144e277c20a8015168e11346ba8d5509ca2d3407c401993b6276441d878b1a9636d44e88cf917be21845e78cab0b7a00545a389df1832008c65a8019039e15245dd817d166a220c4ac8afc80ef077c017806280ab255c01c842307fa10143e68c4f07c60ce43c4803700aa1c6c63b82f280db1cbc398836d0e2900c64ec8031139a275c14289dd000616742d085a5139e01441ca40638a2a045a028c9db14de23ec19581dd0e5e1cc44e88ab7158901062b48019171100c64ec89d7107a275c01c82850846000c2d0859d0b4a27744e7895700220f8c28082dd180a336c1ff8d0905f201fc03483d5018a1d943088c0a8023276c47d832b0e5e1cc40348714801f275c25682f50ac60014247868c801b140c56b400393a20a140068041074e0ea458781e704f20a8c5c789cd021e0e744eb89d9001e27744e780030dea00442bc8031017a154422f80cd022e10dc0168a590986014450b813b0c1e2a642928cc706b61efc031871d0225018e4e7872512ed00c6142800d00820e9c1d48b0f03ce09e41518b8f139a043c001801113ba273c2a888fd01ce1b84018404193a217a4006403180da00f2007c9dd139e003400880030f02274415281e70aa227345ff82850e86055c257843f16ae111c47e85790026117c2c682f309d614340728095171e03341724003801a076c001800d050a26341e3400393b2000c007806313a1003e4ec800d002227744e789d7001e2742001c9d113b2)))) (q (q (ReplayFast.packedGroup 6 0x12b4001827f14ee01ec037805d1196109413f8005010601cc05f400580de01744648bf717ea06f44e787270e42007c4ed88c30a6e20ec035807f037a273c4b68aed000a014c02c80dd17ee2fd42d6806f00ba23243938721003e276c4618537084a015441d89eb095a01dc001827f038e073448289070042276c53b883b000609fc01f847911961094093856d130a128436f89d1030613fc00487b5170d00fe2828563151a2f1c346816f15fe03cc68380708043273401086df130a222c2b186af0d5a132401f8bcd123a19ec228858a80b301bc02e88c917ee2fd40de89cf0e4e1c8400f89db118614dc53b88cb084a20ec4b689eb095a01dc0358cc900b2020c5e381f7130a1b7c4aa86ed139a01e43d78479189501664ed883b024e000c13f80bf102601cc0c1816f00b215b41d0816315fd01663ec847900b101fe3ec89850dbe255437687af00f2273203dc07b178e15b453589d0804b00e458c802500f601fc03980c480ff14046608bf515da1e8c16c831b180a035c02bc95700ad00962808039024e33045fa808300fa2bb43d182d9004a035c602407b8a0a1e4203cc41113a101be02a801f13b6017441d81bd139e25b44f584ad00ee049c035806f1066173c170807b0f3a1e5c17a82fd0c4e0d0c03c806b037a273c3d7895680f7007c4ed805d107601bc2828003037a273c13f896d13d612b402a883301161e442e782e100721404607842317ba031431a8073165901e62628479093e140c293406f8ada01dc093800304fe2fa428081d915be01bc57640558006015412f40778a02007c03589d1037a273c4ed8957113600e403b8423063601540018cc117ea2a0c3d1407780d606f44e7827f12ae182437d8b1880eb1d944fe407192ea2742035c15d04fe2c6202ec9d7000e0224001827f191e274202ac1cf13a1012642489da808f0a042838812803f001c00181db0aae32dc02389cd0b3a01c44e78055132e0e9409d811d003e2c3c0ad846b0c0a15e44e8401f80ba001c00181db0b3a01c44e78997008e273402a8c1312ae2764475855700921eec1408b9900d62d6c00f89d1105a02b4109800504b2199c23c88d30a5101c61f289d080db273c4ab89cd11d621ec326406b80d6001c1d3859d03b60ea41f0406b800e000c0ed859d0a1e117c5038ad104262742034c003196e2c3a033c039124a2c3a031c9cf12ae193202ec00700ce0e9c1d48169114e011c4e6846500c6273c300805d03b6255c37a860f0276047c532406788ca155c0ed859d13f62742031c0070e6e274202ec00703b60a0402389cd0b3a0a9402a8b6f139d015615287810a1d014e11b89d0808f011c0034051884e0a22023c04713a101260018281181e2c6465b815b03be0bba023c0470b3a17a2023c3a707522c3c2ce897513a10036140800c802f2ad400b4043813e301a020c003000d00ee1408b0f1631003e61f88f9008601240074031935e2402016c28d00660174504402b883e02fa011cb6d1959007e01981cb12ed00666178c03183100466558052801f0fec2d281968007006400880030b3a276c2d085a513ba273c4ec801f132620ec4e8800f088e00ac011866b026e0a1401c830d0a021fcc62c852708a61bec574402393b2000c2ce801f13ba2f840078b6300322744223801113b620ec4c9802b0c6e273c5968bd1050a273407a8b5718622d3412a80230892316c135872d18c2287c064850106b20d4401c80e918b1008e0158d351a96276400f878b000616744ee8be1001e2d8c48187b916b200644e884470022276c41d89930c6e273c5968bd118d21b0421d8897195627345ff8285064e16942d080231b6a011460c89df082a00545a38d750f86100c1fa80390616255c0468117110e0be43f9893c8057003c00c89d1139a27dc018400f93b2000c2ce801f13b620ec4c980110b4a27745f089cf050a01045a6802d173a18dc0158c5b008e00ec5e8873915e633044f5896d001e02d201dc02b18b6011c4ee89cf000616942ce801113b2007c0208b4d173a30c45f08bd10e7202a2015c0030b3a276c4ee89cf0b4a168400889d9003e0104016883b0056241423c89930c6e0a144e88b4300321bd4135826904ca1cb44958ccd0f0209443368a1f179a19ec2fd8bfd162202e401d876d0ee606741598977147214944a782b90ac622c429b87170926237436886a4808f27744e780030b4a16742d0801113b2352c00f89db00822d340168b9d107602646ba802b08f21ee44c986371a6a1a84142878b004636d400c85970b1e147c5ef8897195616f400a8b4713be2dec2118039061a14044798bd1008a2bbc046803702062cb443f804701d62d82023c501186227445f0838b089100ae4ed883b168600ac5e680508083276c41d8b43132615ac0b58d0504660bc42ef82bf10d232e2016c9d90006167400f89dd0b4a00444e785a10046163c2cb841f050a00b423c8047007100b64ec80030b3a007c4ee8019139e16942d080110046276c41d8b430b2e163c0158bcd18a200b44ec80030b3a276c00f883b0b4a177c0088c4513b620ec5a18993116e2c94421879710d21cec431402d8082107c1428325005a056c5308a6d008e0ecc61e83cb078a293c20782e9015501464258108808300644fb841f13a200a41428459007100c65ff8062805f234c502401f8032) (q (ReplayFast.packedGroup 6 0x1c09b813d00a2108c451813313ae023c3e680530ada01d400382810036007401a805f00e501d603d800713a204dc09e80db0f9a18ec03a895680f7001c4e88003039e0a0417082d9150e2fc2029c9d1000e000c0e782810c26014c03d89d1000e000c0e78613050228ec16c8a53097901ee03a895680e3274400380db0502010c0938501007201ea037c56d05c20b3c5828bf080c7001c4e8813313ae023c3e688af117600dc050888d00c60a94296800703be019a031c00713a200dc09b87cd0266275c050813d011e22bc45d888d0502018c09e800713a20c3452680db026e1f3431d813b0e8a035429280ea80c7018c56186211556001c4e880db0c76000c0e78281139e01c44ab84791122026c03a8bc305c20bcc1b58bf105fe15b45e384ad13b1018e00387cd1556001c14089cf00de018a09ec007050201bc2bb413b93a2001c18680db00862ea209bc037000e27844e8413393a2001c14080030112073c5ca412f824e048207ec56d01b900566da80fd0b4a0052090c00700060a040ef84230072014418682ef0416252a056c2a90b2e26e2021c0070006048414081df181e2fa401c850105de27c40c3807d008500ee003803b05a602b2096c04b12c10146003856509fa0142095c17902ee026438a40ab829205d405540e9800e0a0407440f58e7203d2094cbe1150a270c0028c7117a22b2a091c0070b422c0200fc51308ba007c09884c7097502962b9846c808315941444037806e010200fc0070c9e191403e80a505dd004600f8010813b007c04e40ad803e02b205ac01f0169047e00f8c6e8043007c0104087803e021a04cc01f0131030600f80c0814f007c0534009803e0022036c01f00d9003e00f800e8063007c0184085803e0212017c01f005d005600f801481fb007c07e40cb803e032a063c01f018d031600f80c48187007c06140bf803e02fa05ec01f017902ee00f80ba823b007c5dc40b9803e02e2055c01f015502a600f80a88143007c050409f803e027a04dc01f0135046e00f89008233007c4f64091803e024208ac01f1679023e00f808e811b007c0464113803e2d22041c01f010501fe03f89d68223306c4e88c310baa03d2087c8df1395043642e8548820f041c4ec41018dea0402085caab000d010600f804112ba03fc4e7401181ee27646a5878b0021042600380db13a1041e3c58c86820b049c1468a2d15fd040e1588c970219040607f89ce80ff34d403f40ff800e2aaa07dc6f50a4d03e64e88c31161503d64e180f4808302640438677008103de00389d70006097c0e789d080b71f344ab89d90c02016a07acc7f000a1eb206ac0d5126d03ae49a82e9198d01d649b86090eca2fca024c075126d01064ec80410f9a26dc003828111c20124457888d0dc613b40ef8b19007203ac587404193ae001c2b4804117962742075c07d102503a60ae8b1880d7050409f806a80ef144c03b407380e6272a073c003040d033e067800680cf019c4e5402d805a272a015c02b139503862bc8bdb13b503762bc8b4480a3163c02840db800620d206cc0031361035e0018c1b0dad034e003850101fe00e430680ed08a5033e02c8cc6815b140405640038006001a066c003000d00c601889da805f00bc4ed40cb8642276a063c33713b5031612689da81871c644ed40c198ae276a05fc4e313b502f613389da817708144ed40b9912a276a05ac89b13b502b62dc89da815725e44ed40a986ce276a053c9c713b502865ae89da813f234c4ed409d953e276a04dc4dd13b5026648289da81231cd44ed408f9082276a046c8fb13b5021e48389da81071ccc4ed407f94d201e2011c7bb12ae272c21186f50f5e149c3b28aab0a061fec3f987f7051a00e42798127030e275c00f89db120e24144ec883b004627644eb89570dea2e4c60f867b11d6190c1ef8614804727340768621004615b4051407980f2276203dc7a3030d01e66a5878b14b901de0038525122228d43d780da80e7108c2d4407192b601be00386fb1631016600188350c75014e26281030b5100de01b800713c2274201bccb300a6273402c80370c86276201bc037139e014c4e687810cea01bc038806f00a6273401b89cf0c021e0415986ef12ce058422189d880e31f344e6860111ce2c7440582c10fdd01be01b89cf12ad01b6093828d19621524004406b828a050c14e405d81ee18ea02cc053006e273c085405583ba2e02029cacd13a100fe09385be806f274439b8006804b2f8464c89ce800b276400380050b4a007c4ed89af004a075c5504025800a007c4ed89af000e108c14085a5006e00940e789d0804b0014012801f13b626bc0038423050216945af8aa304e6273c15289970072102430b815b06362a94186847d0dca01b406c89ba806f00dc18d8a29154a0c345518273139e0a944cb8039124a01b449489d0806f275c01f8025003e276c41d8005135e26ac4d4800708460a0400185a517ee2fd42058505154609cc4e7813d12da27ac3908385007205b40b8803717ee2fd40e685a50ada261414a820909ea0c045c389d0806f2a3401b82e101162e2c0508898807f001c1408b18804b00144d6801f13b500864d689da800b001c00289d880131e44100856d03ba1aba002c1bd139e01dc093800304fe01bc212802500de007c4ed805d107606f44e7896d13d6) (ReplayFast.packedGroup 6 0x275c4ec878b1a9634d40e780d7000a316c5e889f513c2273c5f08957002e2ad46558bdf185e041c5a3844f002a003c089808d00f2009c00c85a5016a03846728c35144e31a403f817d16c10066003800b13a22f840028c5b082e2d846348c34802717544e8400b8006306a004ccf900030c3400089d1000e03fc06c81cf196600244e780190102265c21b801d002600044e880071966002c00c80ff139e27640048423007223ac012840b02b6007c00389d10a02118417582d318b20ddc1a480ce803f045c033807d0cbe011c61240139372265414b8013039a304a00ec007084e13fc0204013800e274400980db01b2073c0018127051a1e3c2e584c309f21ffc18140198b1e008400c8c5b04d6009200cc0ff00322744003858f0006004c06d81cf051a007c00e86450492140421186f70c7d00662d28cb30006306c5f086d716c2013455a8bdf0a2e006c69a80050b0e37144e78957016a2f446da8c690126225c00c8c3500890096003812715e900864e88007002600a406d80d9039e049c01e8121084608c4263813110022ca4553401f93a2001c014801317fe007c21f8127051a276403e89610042274400380ef006610cc045858f0006006c06c80f7022a14040c380bd00be01840e28885016e3292010c00713a200a45ff82ef05d62584009801f196603fc4e784110b4a0a3406785250f5e023401083ef015e034a010c001000e27440148bff05de0bac4b080cf0a1a036c06c812717ae0b9420c82f30b8e06fc4a8400993a2001c14689cd16ae0024561843f082e056c13081570b4a163c06c8013003e008403e896105de0bac067850d15c6038c1b04021800e27445ab8059002603640e7800302b6273421f801d17e20ba401089d101fe273c28688b10f76015a010c0e5042a085c04a89610971002e07b89d1023e276408a802b0016023408d809101061e6c38a81a8801703fc003800b061a108c038401f93a2073c097400b800e007c4ec802b0006306c5f0800b139e009401a809f017600fc01b843b18622f4400d802d1a6a00840b5868b005d00864e885d513b22d3407a8020807f1b5c48a403793a2175460d8c31025100d64e780c0804b007c01589cf004a0302016cacb000a31c2012c9d113b2000c60d86d7122a30c4048800b139e175408c816b17a2006c01281031a6a04444e18a8508760082015cacd13a1007e004845d000e00044e880090646273421f8b57055a0a4c5cb810d003e1684004401f886e101c02e83db05d60a8403281228013001c4e8810916ae03dc00f863b139a040408f8009050200b469a89f70ad2022401580f101e600d45c48503006e0c6c19280bf01d6193c0924037800e00044e88b571712273421f8cbf06ae0ebc1dc8135093a0bcc45880a50f1d00d64e88d350012273431e890912c100b601680ff17c100b64e889d900122d345ce8b6319ba1e1c0018c1b156a00142ea810901ee007c3b3810f12662a1421d8111004300346a580f70f1636d408f8897010a3394011810b139d00660068019002100264e889cd0542002200fc9d1139a031c089811f02360234070809101060154186800713a22d5c17982e9139a10fc00f808d023e1bd438a401f939e013c290813901a20dba00ec00713a20a040e787908013001c4e889cd003e03dc08f80c703521bd40018021005a001c4e8802113b203dc4e680c70352000c37a811f051a2e0c21f8b57012a00242b6828b01c2015417982e900ee08bc064812d003900264e88007139a025406381a90006006c37a8b570c76047c093843f020a022c05880e30096258401a84ff146a002201ac4a1022600c406280e100aa00f2016ca0301620414145809101061c52010c9d1000e2e0c5ab8479011a028c4e8800708f203dc4ec89cd018e000c5c1811f087e15942af8021001214742868ae301c60d82004c9d1000e025c5ab863b139a031c093828d087e032466388b112b215f410b821b0f520bcc2e380090bb207040df80b1016e22142e580e3068e3292010c00713a227345c1843f16ae01ac50180b3016203cc3c780c911622564036401f819a274400389cd06522e0c5ab89d1172e007c179401d800e274407180df0162085200dc007007e2742006cd750003008400389d1000200dc0e78281001a09cc1fa8403080a17844ec400d93a2000415089cd11ca2762000c001001a001c211808d027a01c45558793139d00364e88037026e032c4fa89ce8003274401b800113ea273a000c9d1000e018c01b81cf050200042028a97132e2734337867302321e4a000c00713a204dc031803701b604cc4eb808f0f9a000c0e7828100020fc42018a97132e2d7c62089cd0546198433786730036046433f80a918a2016c093832d0a4a00b4028846112c201a403e856d0f222fc406e820f00a5000600389d1026e018c01b87cd039e0a0400e803512ae049c00089d1000e00dc00187cd026e049c06c813313ae023c0e7828108f2021c04c8a5f139a105c56181d3082202b41fa858f01362c3c02f83e7143a01bc02440018cfe02a400686f10df6104413b89cd14be000408b807d01cd017e0038281005a00cc20c84271829014e174822e80a3274431d80c901fa27f201ac00713a204dc09989d7011e1f3401b8ba70cca19a44e6811915861bec0548956803b001c21180708037))) (q (q (ReplayFast.packedGroup 3 0x3600589d9002a000c0028001022a273c4e6878100621ecc4ab80830cda094a005c9d10e6e001a004c00302260052001c003000a005400d811f01d203fc4e781010256255c0048ce50f7603ec05580230eca1fcc3fb885701860be401d40098016002407f8c310dae24540068013001604a2006c00d13a2001c06d874900862efa006c587179e000c00680090016004c0028c31034a03a436b89150862230400d8d351832047c6e28db500210056001801b13ad003e08f80058016003c62d80f9002a2f840028c7117a22b2a00ac9f513a1003e4e88003000e003c0448281191d003e003800113a2002c004800d1b8a) (ReplayFast.packedGroup 2 0x273c007801f13b2006c0098011004a13dc18b8339002e000c00e895700120154010869b00022942001c015000a00c4001402581da001a011c005014e000a004c9d1002a0024070402180120474002401f8172005200ec003002a1eca00dc039000d006608a8014802f02340014013851a001a008c423000d)) (q (ReplayFast.packedGroup 1 0x1f44005801913b100060018001025500160008017000a0272003caab000d002e00b80030041002637a80048007047c00240018016273c011800d0016) (ReplayFast.packedGroup 0 0xe273c00280090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000080000040100000000000000000a0084020000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000080000040100000000000000000a0084020000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000080000040100000000000000000a0084020000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 77, 86, 91, 101, 103, 172, 182, 207, 230, 235] 0x840000080000040100000000000000000a0084020000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

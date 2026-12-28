import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742d84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3346584d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x640a813024043084)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c638a7)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219431825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc8589310)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1ba1742d81d) (leaf 0x123896))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ea1d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb4561234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3746684d)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e879) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f636c5d89b)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x121812)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2344580d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc357f23c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1171a1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba56d236)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da394668c5)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xca58d240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63d479873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x79072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xce595242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf21d439855) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xe61ac32863) (leaf 0x12689c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2844e88d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x11e88c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646b899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x120890)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3184b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10e18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb5563234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2022043c861) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2dc578a7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x19222424809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346588d)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c4578ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1111e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xcd593242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0xba16c2681d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb355f2bc)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc3d802fe)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10f1cb)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xcb58f240)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235462895)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1a432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10e195) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc758730c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc21742d81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619c32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1942682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e80c)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b23544a855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xea19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c428831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xc21742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc2a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde1b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb4d62234)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c871) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6704e)) (.fork (leaf 0x1662ac51883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c718c7)) (.fork (leaf 0x16228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1181d1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x121892)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x103145) (leaf 0x720dc1a833)) (.fork (leaf 0x15e29c4782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4c821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x10d1cb)) (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbbd702de)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcad8e240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6d66234)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61cc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec578ab)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842c851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3946686d)) (.fork (leaf 0x110197) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3446684d)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc2d7e23c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b63346588b)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x87)) (.fork (leaf 0x1101a1) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a472865)) (.fork (leaf 0x11518d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb5d64234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220438861) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de39c578a7)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346584d)) (.fork (leaf 0x1021842e859) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x118629450))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5588f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcdd94242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d81d) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c6985b)) (.fork (leaf 0xea1cc32835) (leaf 0x106605262))) (.fork (.fork (leaf 0x109145) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11a804)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da3746688d)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1181cb)) (.fork (leaf 0xbe16c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xcbd9031e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb7d68236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219431845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc7d8830e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10218428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x134838))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ed)) (.fork (leaf 0x1422644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x122814)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c4557443391b610ca21dc93f12722b1221cc3b3076a09ea21bc3f3115a10ce46f82a88863196c554442d867209ea215c6cf130e1ada214c71b16ae1c52212c44508b62adc52a83fa8823049c094829887f71fe44ea89a487ef21dc43d828087eb112c4c18ab687e72ad4454820f11590ea61d683a904f50fbe554841b00ee03b21efc3b1075e09ea1e6c87512610f1e1c1838905310f1679e8f4c86130c246d243c38612368a1e0c3091b410efe1848d9e85c30b8465d43bd85c232e21ddc2e1196d0e9e1708cb4874b0b8465942e585ca32b21cfc2e519550e6e1728ca887330b94653439785ca3292174c2e919210e561748c8e87270ba4646439185d2322a1c7c2e919110e360058c8086f30c346144375861a309a1b8c30d18490db61868c2286830bac6034305860a2fda195c30517e90c1e1838be8861f0c1c5f342e797b20c3c1738bca86530c3c5e3432795461642192caa30b1d0c0e1818801156d0c8e19984a8864318c454287ba863f135c3648718863b1a343478ac486371fdc4ea8822811b023413d43199b7220346dd43099b3200046cd42fd80ee01ba178cbff180202162ec808515690ba664282c9190d0b9665086d519450b8e65e8cbf033b067455642e1995e0b4c658413b98e231bc6218af7188903f662c80fc8017002c6358c5905be002c185830d18d604ec60c8c291876002c18682eb18d604ec6368c5118a6310c6228c37184e0c6460b42df985a2bd4617413b98b2303c5758c1080170c6c09d830d18560c2c60e8309181a0c145fe82e305c20b9417482f105be002c7a58f491719002e0058b9a85bf0b7c5d442f185e22eca174c2e917810b961728bd085c30b845f042e385fa2fba09dc30d06160bac1828307187e31046178c291832306c6088c0917ee2fa418e82e705c62f245e58bc5177204ec5db431d97b22f54332431b861a0c2c1758c5518ae310c6228313187630a460d8319980e2ffc5728c00862731146218c2d15e230ba187c30f176a0acc5db430f85c62ee2186cc1f059e3082185c2eb0612302a175c30b061a0bac17382e317b62f745ea8bc917962f145dc8137176d0c361838bea86170c145fc430986120c1c17e8bec86130c145fd430797c6000c5f2430597e20ae45f942fd85c20bac5ef42e185ca0b845e742e585d20b945df42e985e20ba45d842f185e20bf47a48f4717150bf60058b9885e30b7c5d342eb85c20b9c5e642e185ca0b845de42e585d20b945d742e985d20bac7a38f4517110bae0058b9685d30b7c5d242e785c20b8c5dd42e185ca0b845d642e585ca0b9c7a28f43170d0b9e0058b9485cb0b7c5d142e385c22eac17182e51e823cfc5c142e580162e42171c2df173d0b8617082e31e863d045c242e380162e4a170cba105bf2a945ce400b95422e3a004c009166e002a16ec009166a002a16cc0091666002a16bc0091662002a16ac0091652002a003c0091632002a002c00515aa001a169c00515a6001a167c00515a2001a001c005159e001a000c001159a000a164c0011596000a15cc0011592000a159c001158e000a154caa715462b0214ccaa515422afa140caa3154e2af213dcaa1154a2aea13ac00b153e0022135c00b153a002212bc00b15360022129c00b15320022126c00b152e0022125c00b152a0022124ca910015091e546800a848b2a2c005424394ee002a11fca0d001508f6504800a846f25c4005422d9042001a10ec81f000d085e40d8006841f20640034205902a001a0fcc813000d07be408800683db203c00341eb8fca000a0efc7e30005075e3f0800283a71f7c00541d18fba002a0e7c6e9000d0736373800683771b9400341b98dc6001a0d4c6df000d069636e800683471b6c00341a18db2001a0c6c6d7000d062e35a800283131abc00141878d56000a0c2c60f000d060e30680068303182c003417f8c12001a0bec607000d05ee302800682f3180c00341778c02001a0b9c5ff000d05c62de800282db16cc00341578b5e001a0a8c5ab000d053e2d48006829b1604001414b8afa000a0a4c57b0005051e2bb8002827715cc00141378ae2000a09ac0070ade0012099c0070ada0012098c0070ad60012092c0070ad20012091c0070ace0012090c0070aca001208fc0030ac6000208ec0030ac2000208dc0030abe000208cc0030aba000208ac0030ab60002086c0030ab20002085c54d001103ee2a5800881f3152400440e78a820022070c53f0011037e26d800881bb10f400440db8872002206ac3270009033e192800481930c8c00240bd86420012052c31b0009028e175800081430b9c000409f85c2000204ec2d50011026e1698008813306240024097830e001204ac1830009024e0c08004811b0544000406d829e0002035c14d000101a60a5800080cf0294002406581460012031c0a10009018604f800480bf0274002405d8136001202dc09700090166049800480af01b4000405580d60002029c069000101360338000808f018c000404580be001201fc05d000900ae02c80048053015c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x260048a928d6328a455c46af93422ada34eca33157113ee5178ab8872728ac55c437189f62ae2183c2b90b8502c61c980b118f231ec6388c6f02760c1c0588c7918de31c43424307955204bc62c8c5f18920c1c16fcc2d0c6a30ba058c69d06e2316416f837118b21abc34e80b1060e312c618836d0c7a0bc4195830f0cba0ca45e18adb17891abe1b88c590d3a2aa46228c4901620c1a16fcc4318920b7c18340b1985a02c461746ad83e21aae15f82928adb39442b68e52837f06fc55646a986860d2413d46a7818a030413d46a595521efc2eb845a8d4724ac5b7893089b3136455b46a1889209ea32ec65d17ad0dc61b88c628a2b1454788469f8a2a3c3a34ec37118c90bc61788c028c7b18f46094045807601141b14699844e2bf411546979c1a0e2c70746939a7e1e046a0468f9ca22384729468d928e15c449688270501075e49681d70b5102f61b080bd06c51a2639481e70552001414c46879afe0b0c6be466b9a9a353c69f8d411a662c5469546678ed62aba332caa901da2bb407544d789ae2aca32fc36915b20d9231dc0c70525165655b82ff0a4611ba2c1c8dd11b22b1229ec19b05360a3a1f2caaf0be2121a1c6c4d5032612aa1beca870b290b0e1618aaf0fa90dd61508288868317c433743138a7a2ae2186c6d30e210c2e0cd8288809f013c55942eb81fa15f2174caad01fa0aac0df42e587ca238455a42e186fa2aca0b4c2b30b0503f60b48aac81a3220c43f82808017199433382e105ca0c1464f82e906ea0d0400582eb06160c346408c6f190630b418980fd185e30b46388c6f17fe3004068863b155103f66038c1b01fa30bc6388c110cbd03f66148c17184e30f462880fd18cd0d061a08c37071a04ec6264375871a04ec1ba8c5118d2002c641466785c63322332cccd19b50e561718cc6860b0e54332837118d20c141ba8c528ccb31fc1b88c6318b231f46388af918dd0dc61828c4f189a0c4c183c2e718650c16173834118710b9e1b886650cce0c14183865d05cd199e1788c048ccb18f460a465d97aa16845e9465b9b16001c6c646599b8e00146e446579baa0d2c6eb451f9d02259473f44c7955a3b842638ee28a2b147c78685151e15147e55b851f1e1a1444785451f8a3e2ae2328cf2d05ba3cba1bccf3500123cda1bac341187a0de431e830b18310d061ba865105e20d02328c63d182d0bc65ff82f11552020c600424f849e2aba325caaf0da61f243b9463d981e17cc608461598de31c434e8697055118463fc88b08c1f1b542f98769049d183630986150501182e55a85a516ea22ba304cab7134e2dac4d445a5914e2ad20d0c71103421c520b7caaf02de16920dec1e70379181e55c8a2916ea28c2191c4cf0645144628886058a2a2ada27ec4fd1571180e31886018f9a19ba2ffcaad033612fc0e0418d831a06a43894515948a145455c45fd95722adc4c08a2d031226922fdc67302e617e633f82a88bef07cc0fa827a8beb29044bb8a328bc312bc25d8ac28bbb12fc0cb84a08bb7196455445d995ce08a22e0c25b02c208aa2dfc411053200e407b451b8a36097c11345bd956e12dc223846e8b7702cc05b827a8b6f116422b827a8b6b12c425e8ac28b67219443782a88b632ad43fd893d110229042d4434b86962aca2d7cab5115a2dac45741738ce605cc33745ad878e0d8a2d5c28905262c5c3dd45a991522ad22d3c9a3156d169612d82548b47097414c4597810203b22c9c6990d362b122c8c9d713a627444ea82a90d261a54562458f9d8a2764763458d956a0aa42e48433115d16064998b51126915fe3918ac48afb089457082288af7129c59284a087eb0fd425045798b9a194a24ec899093915de3a0873f0aeb2094140457393c627745624571912e2094496456f8c3e2264496451f9e163c3428f8a49156915b647788e9055115ae29183d0805f00bc556456999ea342a2b3cd3f04c235022b2c8d5168a233a2b1c44d099e127a2b0c8b11569157e502855c895b111425644d1889a134424f455d893e2cac251431f89aa0c7a2adcef505ae3bda2accb110511155e40589c28aab3b1476389e713d20aa22a9c2a90fea22c22a8c96308e1153e5168b65146515367158e3c8a973a2c16a8e8c8a833c5c2a04549964e13fa2a2c775155d150e22284fa86f72acc26a837a85b30b64790454185b23c7a29fc9d313a22b1226fc7d10f9a1f6426f8aae8a7b140458784f88a7314e433a453b85162c341434539967619da29bc6130b8514d62228ab68a671cd435b452d8a2613f2276ca6b09d914963128a851261147e78585251e1914664758ac485b33c6c16c8f1c8a0b1b4c4e144f78dfa1bec27144f18e961d2414044ed8da61daa271c66f169219c2270c7470e8a0a0226fc20d050d13760ff828889b7060c15444ad957207dc25644d98ff629044d14437886e2ad2256c50f09fd1296557874314c61daa24ec89705010dfe1bf8ab2892b1d0c55c448f85b2150a246caa9128e1894329448b866a0cbc13d442d867e10b2244c8cb03f22342243caaf14ca1daa242ca471455120e14e81ff051911e6367871088ef202c465447191a62db44684469948e292c1e84467957228c45bd8a2c88c32aa4040829d01e1117e4c28987050111765308ab888b7195c5544455889a14c427c443f92b62584562443d8a6a) (ReplayFast.packedGroup 6 0xc1a411c59d0e2a05b43394821834e135424f4605955e1b4c2f88a6b0ccd149e2938604903f2ad42ea87e48ba32aa433e85d108b51f8e55b87db0fc502d605a80b904f50c0618183011569207625f803d06c1206e140880f02d1206626b84a2902f112c4024143828a050c561451194822ae428881f709f9205610382030699204e2f2867d0cf520462c38168901f1bbc3768280900b1bc42504803832e09ea400c2bd05251ffe55480b503b51ff61b18b1d06cd1fae55a85cf14aa1f923f4c177030219d23f3cab714aa1fec37b47e5956a1fec3ca47e3956e1b0c36287f70d7a0aa23f0c97912f60a023efc7f10df51f7614e80bb03e20a4a3edc9d513ae0aa23ecc5df0b8502160428aa88d43111c350459795520aac2cb47d780b60a623eac2f305d91f4e55c8513040e13f23e3cab50a2601e41e841db95520aac03a80ec83b307640ed82988f830bfc26183608f53213442885a68f432ab4155815b037d0fd64bb83f5096a2ada210c629060d0d3e210895315690d361a6834f04f51e7e4bf898105011e5e4a1841d156907ae4a1893d12822aa425f803d06c5077e0ef81eb13851e5655a893d0b511e461398220864712d422183228f1f38cc72347899c66390a3c3ce111c491e166f48dfc873337a4701432b86560e623c1cd451ab11a266a28d5e8cb7346469746599a3234d21d2c3a51a15195e6688ce685c70b8c670465199a2338231ec5990cb6356a2ccc55b0cb2351a2adc5330cae34c2299c5330ca2346a299c3a50c7a34321d2c397074a33da1cbc2e3072e338a17ec2b900260f7c17e42e3871e0b8c669402d801e0034159804b091600b228ac72103c61a22263c6ed12f60b2436786bb0a6510d63ed8598873f2a243ca4091886a0242173c2e7073d0c3e1738c5f061e156c63b438f85ce0e3c2638c6087870f0c28a454b8a9614523c0cec11da51dfe7618ed08ef33b0476847759d423aca3b9cea11d611dc673783be8edf393c730476d9c9a39823b5ce4f1cbd1da67268e5e8ec338ac71f475b9c1238723acce0b1c3d1d5e18c8df48613359418447559ace0c223a9cd3d1aa11d4669d8d508e5f34f46a9469f9a263492005c00b1a050ef60058d00873f317c1c742e7873e0b9c61a439f9862312a1bccf2306f10e567918f28816302c46754329816233a2005c0b1001633b2182c32919a902c634f8395077a0e7c058830519391a7e1948cd88d0f0ca466b43799e4e0de216ccf1905b1145678385148cbb3c0c34f43c39dbe0f0a2a5cedd07850f0676c83c0877f39f41df43bb9cf60eea28fce790a96147c742454b8a963a4218ccdb506310e9e6d983a6873736c41cd43999b5a0e62184cd7906110e466ba839086db35cc1b6432b9ade0caa32dcd430cb334b432bcd170ca3342431eccf3074b337c1cbc2e3199d0e3e63a830e85c7156c17183a5072e325c639838e85c70b8c660455b98ba131e6188c4685e32f1417843c597860bc21bcc3c506f21944799437986f23cea1e2c3c5098e194479844c786f23ce21e1c3c31de6131c77443c38ab63bf21e0c3c11de2131c77343c18ab63bea1dfc3bf0a3e3a221dfc54b1d290eee1dd851f1d0d0eee2a58e9286330eec1df83191b890efe32c8dd28777195c6f043a7874e0eec18c8dc2877719646e843a78cae377a1cdc39b074e0c646e043a78cb2373a1cdc6571bb90e661cc839b063236fa1cdc6591b990e6632b8dda86130c241cc86871b110e6632d8d9687230f0c1c886871b0d0e4632d8d9486db0f041b686871b090db632d8d9286570efc19586871b050cae32d8d9086530ca41dd80b119360e6a194c2e319890c3e18783a707320e4464c430f85c6330a178c36d0c7a0bc4195830f06521972225c44b12fa2ada38bceeb09ae3bb2386ce751ce61c34739841d1ce91c364a18ab48b73000c394831d0b3a16e22bfc8dd11b215fc219408d894612a40d6808c8e170a6c0b382288b93066c1ba45c3857217242e1406f857201d40374709857202a4045806e8bb3096c0b085d90b8117d60638209057e06ac14941bd955a00ec0de45938bea2ae22c8c9d113a6164c2c842d585aa23cc4ba4579955218742bc4537857214da32ac33315650b3616182cc8637001418d442b859210aa22ac455157110c65548655167e10c22a3c92d169e24d216ec289160a0a320e1c40b05ba12ec2a341c1955a070457d81c2814f0b3c05344ff89fe2ae227cc4f9157114062808ab88e0f1dcc55747058ede2aba380c771155d1bfe3b68aae87a30f4455a46fb80021fa216bc2d714211bde4d28ab68deb001441146eb85ba151a078c0f11551194e3298aa88dd3195455446e7915e2ad2372c8ab1569023e2f98aa5011d0bb600082ec8dc722b455a46e185aa25d2237c46f156d054e1648152879f0f3c55a43d387a62ad21eac3d515690f661ec8ab488830b5422043d787ae2ad236fc2d30dd51b7615c806e81d703ac55440f581ea2aa2076c0ed155103be0778aa881e703cc55446db856600b2196c005065911b62368ab688e711cc55b447588ea2ada272c2d709c9071e0e38aac8db3070455646d783862ab20e2c1c515591ade16486b684a3094455742db800e0b6a12ac255155d1b464d38ab68d8b26a455b46c393562ada360c2dd151d0e061c08ab28d7f0ddc55946b5945a2ae2359ca311571))) (q (ReplayFast.packedGroup 6 0x187c2e5873111f129ce0ca819904f529c6111805f0451297e5578d290d2629766998d4894af16ec5544a53955231140974a4f926a2d2c49548ff948e23fa525c8ff1569022620880888b47096c2d14a49955200f415580ea809f013c3e68712948b2abc48681a309b513b62768aae890f2abc2f78747090d28fe444888d050123e644685ef060d0cbe1d782f3065e23e251dc1ad001a0cfc0198892947318c4517466b9a9e19ac6948d3292a724f444089530ae20a02519c28f15de0a1a518c7db139528be44589630d4528b60f8851a8b2729842c9494b9102252a515c2f306d5224e13d85bb0db50b9e1738893055128a655682a10db1288e1b28b1b06c5286e25a85ac942f02a4055827a9427105c5614045817a011414c4a118f2e24c2507c9a91d592836556819713c5282e2b8892d104e13c2504c0810b61281e17c829881cb03a4072822293ff2c6c1ea49fd8ba60aa24fdc6390c6e0a023cac08101061e524faca6514690f6655a83d915c60f4a4f9c7cb0ccd27c6028837a93df27345ab89c6810b1efc2eb86528107020c04249e3955a12fc4f149ed8e72291c51a49eb8e86298c51a49e3807a06fa2d6c3330b59035606480d50cbd278640586fa93bf290c51a49dd82b6276e15582229383106c40e47df904a1f7a4dfc039083626ba4dec03906c526ee41286fa93730b0c38349b792ee298451a462b8c5620c24daca630d6126ce076805d01dd079e05d88ee83c733bc67881e303ce0a622fcc67d0bf111a6521846905fe2ada4d7c2ff096a0d824abc1bf01261b6204ac223012a089a096c2f906d104ae095812d1585150e55c850d0a85253e5568167127f00d40cc81be91fb2ae449f845911fa16da49fcab90a2613fc280820307bd23f61ef87d2825f04ec1c7812f18b1216628983d08ee31e7c3ef4717929e255c562470d956a23f437246878e2e21622ccc70d0ee1147e386851e878b0f14343432b90ca0caa1cdc86507350bc61e282f10b32357a1d3c865074d1d5e4328756860b0f1418240b1878a02c22adc3c505e2156a171c2f1078a0b8a31ec3c505e218f21d2c3c505e20e921cbc3c505e20e5a1c7c3c505e20e3a09dc3c505e204ea299c3c505e214cc69a469f80161a7a2a5c7170a950f0e38b83c287831c5c1e04775927e1dd23b9c93f0ee50eee38683ba877f1c3473883be935724fc74e49a9927e3a7a4d3c61d0c420a020bac17502a526963158899125500ae0df802b0389268e25a833b0512128406580cd0d4126860d581ad04f5267e2b38d4c933704942ce85fa93331cfc3a087c90da6077c140880f02960c324c9caad0542066c0df49918dca2d9c371498d94c6234e52088d29317032414c4989806603b247fc94111fd260e69f82731a8125f619b833d04f525d655c874314ca1ac24b9caaf14c61b4c383497198e21a14637496f834e0af4147496d857e02b41464965897e066c4afc4a1165a128a4aec2ab01d925661c283871585255604080830b51254e413894b927a24b2079caa901de2b84079494980f60974115494582ce25122cbcaa9007a106c2cb430f8a460c3a4a2c03d0986072249dcab31c321a5a1dece150d2d0ca637f8b5d0ccd0b7605d829d05b9002e1e283bd065233744a2893b00150ca6194800a928b0774665493f9d2e112c74c43c5992603f464a42f1955a0f1402082f092770c1405847f58fea2ad2441c0ad058a220a49cc0ad0332244a492c19b0957133c2554923955a00c425b892182ce06fa021c199122100be021802f0db5247e31585eb0cf12476317859f02d104be638812f18dd081610289ca923310241fe49178c5618bc14049138096244601886da921b19d40a7866e92172cf437449078d021a0c562484b90962aa2181cab5060623fe2eb85a891fb2cfc2b048fb8cfa179433a45378bd614da25cc9fb09722ada47cc31505d9107620e8955156923d601a86da840b08144e148ef8542066c14548eb833623a625b84a091c7026414c48d392ee1ad2467c5f10eed2326293806f00ea08c41134861857a2182187c08111350b9e69f878b1a8104ee173813b061d231e70a88c59bda3802078cec513e23b1a014c0f1005203b20eeccef03ba33c22bfc57f0dc22b12460c6c91396073438c48bf9d523ae23c6c78d055122c640482a890fb0c34369887c915f33bc3948cf0915b34cc455cd151a3922a655786c70e3206ec2a248a7955e1b1c38381bb0e31228e0bb82a89137059c11148939a7e1e346a0420b82ce11d20d1c7010346199a0bfc56102fe16a2104c209041609ea15bc2b7051522160fd81fd04f5022604480a691070a840c7828a90ff33bc3908cf090fb054438c41d183a20914562487398e231bc438c13d02820a62437c6b7050121b67248e5a80e301c436e48699cb639aa410c345104121966d383011b51218e1628861834e0a1a42fc4cf09510c5e18b82ec90bb3af4766485b85ca0a6242cc54b07820b6432e83950a820de23bec77d0551215e68e8d3289b717c4468848909b619d242ac5d5116506e62d381b90d8521461438b01051916162c28168909f073c0d28706909b19e45a286728aa72ad421b84330baa154a425c58b0cfe176a3fac43305521fd43734845833620fe25b857a907719f42f3867490732ae40ff88358a260dc2419cab50ff629542d448318bda) (q (ReplayFast.packedGroup 6 0x2b7a10bc1ed042e27ba5d8ca051c0926ee44489ba975f20244f78133024a1f6c55b89e70a1e1114556820b956e12dc1054bad8f6635525d5c5bb0b9109a61e3826912b10e3e1c78970975311144224ba7956a24f42b04ba583362e8e25f84a2974304ac0a186729003069c40048b7886622dc45e890c973f0b0c3d2853a973b0abc3cd89a8973727245b689ca973303f40b385a682fb05f42d74b97833e065c21c4605955e1f443024b95853607fc18548ff86020bfc47f4b018bb6116c02082af037d10062008b0097270db46a48d5c972303f40df48ff91fe2ad2432c7210e250db6432836c86572194195439190ca0e423aac8650ea90c264328308971f28dc4834b8d8a4e1a724fac0bb1551012606280490db5142628486ea8aef209c2bb4053911627d2026c04d00a6093a5c5cab9148e21e435a455d89aa15725c4ce071275121655c888109092e1e0b3829b110a01e41114b8595722a1444586b097072ab401e899296fb185c3df87ba915735343358693115526e6145855913712de6291822296eb149c52182228c43167c3104b73898212d43044aef897e066c250486192de2bbc43046af8d5e2df45b948a9955e22a45a388a695bf159c6a4489f95be201244ec50b0dd51abe44f889d0d5d2dce44f889d0b4d2dc64e18b7d13892d9e4b18b6696df1f44369877696d729044db485f90be2c0c2b14a0b94161d244fd4b67922e0a04413893296cb049409987f496c71e5c49e881c960b028c5598b49155927f64fe8ab488e310cc58285e908e12d861148225055e020c3294b5d833a15ea5aaca8509e226da5a7c2af05860a3a4fec9fd086d022603d80889697167c57e4b07956a236c58348b1916227325a4c4bf033615ea56fc4bf155927ae54289ea94732a1451c480784be0964561473d802e004430c880685c32acc1c08adf05c11cee39d873d050116ce70685b31c1d2d0e1e382e09613108c509489584ba01ec54b46959572225435842d58d2a0b52432cd6b055e35a2058c8650162204467240b1816233f2408ccef19e22c2466e46218c42204259fc6af16fa169a59ec9d7156a1f6c2e9843696770a6c063819b0d592ce60b682a8966f149c52083d48d171a2c34882a8966b135c24f4b3381020aac1118b0b96160882598c4d7099e272a207c5f112190f5e1fe840f08062b0a032c07d01d601941eb4b2b904e1612594cab907be20d242fc44d10bd2c9e0cf85888ccb2aa420d803d0cc91b1655b86f716d21b12256c4ad157118a6314862d05012c8e5598051085e1afa466c5cd060d232e4658b7111992c7e14c85a300fe2c7602e806100b2029a58dce391d9a392475e8e5b1562283a58ccccd0cae2ab467c8cfb03ba33743284b1781760a842acc559051529a65348008962b0a6c4428288900307c44004b118f96185c33a4891912211da472c29d0b760a2228cc8e50a312c3e1148a71012e0f1a586c08104452c1e3fc870c960b10cc154880911a92c062058ac295ff0a7405d828895f32be45544afd8fa20c3257cc5d30cfa176a3a9c8810ea52bde445896312552bd669f826f1a812bc629086ea93530a24579828e8ea729044d4472f8ea61cbc69f8d411a6e34ac58a8d2895db2adc52185a695d724f4440893695d31ba40bd865295cf0a74551c1ff052526a655c839316c61a723baca8505111dce62c82df027516662cc8774877f0efc3ba439b877e1dca1b6c36d073521960588cfe8eeb26a43ba43a793523aba18cc3a710ca0c646fb4a9d874e37ca502c3a71be10eee73683ba938f032c55142af855e2ab21bbcab31396271c502880d06ed29e60918a9c900f10e453c4705900e1c12505cb6514151dc608e87708c570a7405d81a71001173e43a85cf0c5527b644089ec95972544565499b897e2ab24a2c1231335244e15589448b1302ac48945878b0e2aa42c4895d1559234e4698ab8931b263455c4a898e6e173c21043fb87f62ada230caa90812118217ec00d05f9114e0248a88865f114c1974991911a18aa2efc9911569010e05b80428b8f1cdc2ef85c70841195e1e286569527250430c89308e631cc4549432986522aba572c2bf155d2b8e530869c95c3291c27d4adb94ca13ea56cc0df15852b56227845104f52b4e39c839295a31f24567c80f0f752b3655c85b706e127b654289ec9597175c3fd8a5511652b260b38aac958f2ae443c8a6111a52b065308466957f10b455ec4b509412aee1598280956339ac1dd4a9d953a2ada555c87b0bda11c2553c4c50dd52a9614f829515852a8e066827a954321e455c4a9f817603da54ec7db0d7a1bda54dc9d51012271a54cc20505511c6e0b6814f0e352a5e0ff8a95853a089a549c5cf11f12a4621783fc951f0a6c11343cd92820f32546c0bf018609ea545c5990ee52a26055819112212a1e1cb83a50ad2077466e43eb87d61a3c55a4a7d92c624c253cc88f07be2ad44b189411261016602c805b044d26ae72b851f9356399c28f406180c2019c113405d80ba018c1134a778f961eea53ac7410e7e0a02044c021003e00642d1808887d739441f58e5290d3008400f8873155225c23f6c86907751c163f087ed0df515d641385748e03250449b41c7955a071c56e81c48c4f1c045aa8704825f04bc3138c2f027631644b880ad18860e3a097caa9188a18d4617812e8c3f) (ReplayFast.packedGroup 6 0x3142042c0851551325628683df0a0123ee2f88a6b11f619d448687db1736273436588090bf1324e2ec8513163d0dfe55983c705320c441bf4c91853607fc1474c8f8b3e138233cc5f90cf217ea44dc50f113532363b48e491516396c645cab110bb3ad455b8ea30b1e2172644cbf108662b2a643c8df0dcd32162b486589907250c20d85ae984704c46114c8192c6154429c88db0bf131fe2cf87108e771cec5c545738d0217e434186c90ae62e6a63ec3c706cd31ee2f685388deb20243fc86f495af2abc53585f10fa20ca636983288daf071456b86d696332c645fb4bfb9c2e2fea0aecaad054206540ae47838f06352263cc40d06d531261e3836a92fb25f447a48c7918e31225f6c0c317d923364668280829f05b40a787128f071a4c695432b8f060caa63bca73051131d66218aa9199a2ab462c897105bd2b7e4a282a884cb2b7c55742639a7e35041328263078d31ce1d38ebc8f07314c3c147879bca2acc6fc86970f0d307660e865298db16ec1ba4c6b81760dd2634ce0118b50516638814518dd318e52f85671a912de6556803d16f11dce3b9838f0b12310a1a3c34712711ffe554803d081a1ffc6314c679ac20e423ffc7ff12f9102e2058c3498cb1fe44594c63807a3082630ccf917ed317e1c1812c82eb056c0ba4c5d8a2a33c262dce1517f528a601e8a28863b0c743ed439d873a201a62bc203040e09ea57dc93d0a8d284e4ac8a1315b91b7e20b8adc865b0e0c19646bd8d96275c35e877b0dbd08961128afb044d31562b48d1e8e1707c43854c538ad2196a628c1670a1e11b2627cdef1c01313628f8ded1cae38047228c4b9c2a31265fd8e34877b0ef45fd4c0f9482303a623c00109c131062ce8712987f21f454c4c05980a0b9e00282e6987b05841e34be399de33c40f182cf1811297e68f8a5e929f2ab414d894e927f24fc5564a5f9a52297c6998be2987739144d54c399aba0db2039c0730db930de01d838906c930d6156889c87e30cc43b2803507e20d82619c8c717f52b761b48add06cd18f631e832a9533230454c485d8ef2283c42e8686982b0a6c0ff8c1498631fec520817e80673b144ec8ec6805b00cc0164c2f80661b6a616c2b108462272615c0ad053a1ab2595c59b165530a62838226951317b45444be997d22ada613c52b184b141c27f47878f0a1e1a3f7c7ef13c107b60fc81ed0ac1308e09084330bce1542610c40d06c122c63ed88b093cf300455b409b850e026c14447cf9012279a004c7cf00112b96100873315ca0a1a4f3c9e7138915964048564982f1d0460b49e98d9227a45cd4c1f93ce1bd22c8c5910d8530760ab845a983708043a1829b0511231e6fc8ab31bca1a5c4634c199282194a60bc5ef11993056162863a86b30d640e04c138866174c2d74beb8bae2faa608c0cd11092dae0f8896e82a7080c0a948a790f22daa451c8a70c960814451866692d3333416f43bd9bf22acc6f78e01077914de4b4800882d7173429b415582d60552607c7fb0b512f1655b87f9178930365f88c0b960e27f2604c7210e520aa2603c7c30b21301669f826f1a812d162fc89450b3a19e65a2867882a7056c0a94c03829e05b438a483595720eac41a4c0182ce2a1a14bc297056a0a3a5ffc1f913912b6643e82a8856f0a5c15b4765806a1b6c1b983648ec71d943b189c2919717c453588ca8cbb036440e45418cba150206dc36106ca036c56c4bfd928221d45ea4bd789a625625eac61917a3258c4994a9390ea258c5494a878a4e290423742df97a20b7c543468797ae1a1a3c3cbd50f0d0bc616f8bd105e11d865ea87608a9b2f542a6455b85be2f442ad42e385be0b8a31ec2df17a218f21d2c2df17a20e921cbc2df072d04ee16f813a8ad32f442b4453397a20b7c299469f97a21a7a005cbd10016344c69342d997ae0b622a0cbd70a812fee5ea8e2697f32f446884bf797a2343a5facbd51c512fae4a888329627175c3df8b1302ae194a589c7bf0d4a2fac218450195721404589837097e71b240e78b9a97e31b244eb8b9a97df031421c477d8ef61df25f6c03500592fae020841d06c1031601a80c50059012601a804897d3059c287846e97cf05ac0a94be5881a20720e3c5671a51062e5568161038e025c11441898312062c2d34007800e2b0a5f1cd4b1a2a196a5bacb7517c329040408ab497bf196c344c68906d90576556803d02b92b4e55c8a4315a50576556815d16f3130c0df415f82be2de25eec09704552f6e3fd8ba682ab05540a9435f89860d7a570cab911022b825ecc16716f12f5e7898a6d1e292f56710888f1c452f4e69c866a93e327c45594273901e1f343dd426f84e609bc14c4bd19a0a0804683499f955e34ac69b899e96bb112c5ae454395720eac2a14bcf9c1a0e2c70741698ce619140b44bcd8b461a625e5c03b0712288a5e4c03b0b592f065078ebc975f2f045d78ab8978f10ec2b04bc5956e2754361421d88360872401c19f10052f0e3c1832a94370a6401c8a1a808301045564bc191162ed2428c2bf151a21425dfc2ff06d1087601c836a83df07bc10e89ee977b34542b38d1d14b92eee15f819b054202b41494bb982ce25225dbc4450a1e082a116c1f9045a27ba4a4c2ab12912ed640489ef045a1592529c4c109451afe55984d506661afa1c7c2df071e294a5d9cd1f1a66)))) (q (q (ReplayFast.packedGroup 6 0x2a144534253873e03a427a8b2d0932116422b844b0076094c556426385b20de2129c4d718da2aa44a085d714aa2b5c5f888510c32258c3ff82c3192103a666683050162002c0748c45071e195c55984d519ba19445dd8d230e5e0e7c596803b0cc6131c1a58793155a12fc5548499007a18c44e08e2f17ca398c40e8f010b1e11147518eb51daa379426b868f04c61b4c12986ef1681098e6958327165a1a3c66683050162002c691872f155a12fc4e08e2f17ca398c01e858f088a3a8c75a84991bca17543568d390cd61d5c6998e4104c50c9e4cf8c830eae237c3568d331c82098a074c663073e126401d8a5506962ab425f85d712820c9c01e881d1382197c32e80e914960fcc36c89570fe62acc24c834b097e135c26a8765078e16dc3e682cf098e0ae46048281101e1c52193c9410cc6189401d85d7073e1114225834b155a12fc0428b130082051c1938435105e102a38ac14b0e29102e52a840b0fe622cc41484328f2700ec331839f165a131c55786d309ae1d0453581df1566203c26a82528d5b347c2b482e9084a2fda331c39f165a126422c8457089600ec52a8aad09ae1e4c55485d70d5a08344288619155225045f889630ffe0b0c14782af08b6198c64047ff90762a3c2198c6505511e4e55681ff18d91ab601d8ad6873f2ab41a58aee84a71f243698a6b061a077c0a589fb168109364048b7080772ab401d8c51192a112c22c824d1566115c24c834b097e30dc26984cb09ae1ab414d8253073e2a143188963152624c45b18aa88d5b29044f58aae8c770eec42e45c383c631820a7c14f08610c966138e4884d32a34355424d955a0d2c55984d70076314464a849909961354269824d155e0a9c7178d2b19ba12fc34b8df91e02111422c845708963b546f2837d140a381470c8beb0d1e1a5c6f28ccd060a02c40058d151a421cbc2b38d371a9a1d5c3ad8e2f0a9a1dac0fb8bf119ca2ab41a58c371d460a6c1cf8e63151621745588e5b1c9638d462d8e011bda0c943288bbb177a1a2432d8569115e0794134894106d909a6554865f182e09a45098507170d0e7e14d81f717e21ffc4938909138e18ec64b829305862a3a1becaaf0ace333418280b11a2a34846958d371a9a33945568391177a0a6c5dd8651064b04ec09786ad18b10a9e0fb84bf186e134c2658c9b04a62b741b08c35054e2f5c01a852b11f9094e0fb8c930706326c096424d88961b4c5cd89d113a629ac0ef8a9b13321f245f88ab306962ab425f8c9d0dde1bb4407840b13f60ae430e85ef0e8220b441585c30b6e2aa43bb839f06fa0aa4018865f0556305c1348793064a07041c5824d04a616e264ec6d314d62a6c3e48bf110fa0aa46114c95955a0d2c5774c718b9a16a2628c4cf156500ee1a58aad09ae2e544b28aef0896115c22c85bb155225045ca861b03363244161829b03fe26a425f8963157620ec5578bf1128a1bd401d8c508747052c0a6830c807700ec1d1836498c72fc44b18b9b151e20ec3ed4abb92c623ea38fcabb08711c7638e871f15892cbe41a8b2f0a5931765978370987b0cc45484c3182761942614ce05184f38645f547899c821e22612c08b0db914b61d5852c982f142c2118aa6982b00f420680ec981f144c04082268257141c09545298a5230920c7c18f18291dc64538a0b104a202c3b84bf9904a1fba4d6c7e113592e9e4bb89ea968329ac39881df05011b7e68a8d1d0cb2318a1d0ce4b1cb5079667781e519e10e7649e8ba716821b9a134c2690dbe201a134c80707420e72133c26904ce25624fec131024227f230ec61d182d065662e8cee82eb06540ba4bf799de30246784bf58b762a4c5544b87841a0a8444a8c3d045101965548065156928ee00a800d170d1c160ff8afe823b046408e87048eab00440078a3a86331d5418c430986120c623abc7550ead0e56184875685b30b641ca476197ea1d825f6cbf51c752fae5fa8e38816302c45fc43919ac60e425ddccfb17ed2d564458b548e77325455c41f38e762ae20bac1f302e92ede6078ab495cb1ce45724b9d98622ad25b2cc27157129e61068bba94bf04d45b246af8d5e2ada310c6ef0c4120a60988a788ea71d4c55c477182321dc2315c1f10c55102e1a5882881571314205402d815600b24f9cbeb156925361008b9c90cf2edc55b42d5929a0b523c1c78314bd1eee0cc8bec8e832abc3a085ef0f9213b2370c59d0ce5166e1038075044516162cd8584828b01d4384414383ee31c463781450286201c614460f955e17c44f9433d90ce1b820c3cb9b030e1822060ce5b1c823922024c33d009101ce060808700e506465cd89cd14da183a024c191009114fe3e187bd0a7d0ca65578a6b0f920ca21acc7c90e5a1eea1abc35706b10026533800882af250c20281569937106428983c90826326640382249767352434447ed9c961fb23c1c78317652d1621987db0ba622ca1cec39d0b452c6e7208e4482af2aa404286a502ae2d1237ac4330fb61bd4154468789e2229a131c6971bca0d941318df91a921d6c6b1854d07221da45028a8b1c0a1de470c868717ea2c6a64bcbf106d931461068bf106da0aa40028c92968b29546064a8f824a2d121b6c4330b5e302c04185d30a4e2a3c15480050b450bc6178836c8c77083415f863a93cb25844ad87c30f7a14fc21f8ab713ca) (q (ReplayFast.packedGroup 6 0x21418b859b105a1f24369803b127a1fec26b858b033e065c24d8b97033a0c4c43e871914de2dc440682ed016a09ec103806f16520b642f9817f03da18ea2c5caad0b65102e2c5840b00620ae42db4237846e19ba0bec17d0dfd18ee37f81bb055118762d08ba08b672acc2bd84be8b37066c3824317826e00ec18b893d09ae18ec2c08962881729d4205458b955a0aac17486d90d8a0fec6048c410fb50c363e486ef0b3e0c32205c7c90da6203c14083f110fa1aea1ffcaad055621045cc89e287e3203c43743c9906e2104421860913a216e43ed436d8572166c407828101fa1ada1b0ca8312ce29a218bc085155a2e5405b80b3156616dc5a44137899e2aca095c50b025502ae5a38544810b00ec205836d015604dc554893d0c4a02142c589f30756295426b8361062e112c64443178a26140439c8a85136d04de2058aaf01562aa401d893d0c4a02142c58acb0d4a060c1b689f314aa1fec26b8137099e2aca09bc7db0da620b409b8835102a2acc557882d062d053e3f087df050104de225844510521ab2055c03b08160db409b836109ae2acc26584d3164a194c22c845708962acc0fb8aa90c4a2ab45f880ab0756144c1e483ff0f9a258c547852d107622c2055c44b088a116455981f7199a0c1466e8ce518860e3c3288bbb1a2a3b54554893d0ff62ab471788510e3e22bc2b486df029e3c0427384f3176e020c112825904be02ac2008807084e03a41fe414f9bf22fc42d98ccd060a02c466e8ce518860e3c3288bbb1a46347469c866b00161cbc1c883190eb615343478ea3155239040a787691a5618744178def0cc62a741f8465383ee2aa4312893d0ff61c441d58513106a0b645428a61136e25dc3f9874b175e2fc432982a90cba203c5958b548e232aa4312893d155a1c445208a85136e25dc60684bf100a2cac5fc84f08e2324f45548ccd060a33746728c43071e19445dd8d151daa2ab43888d2b177a20ac5cb84a1097d20ae666830501623374672838f0ca22eec6918d1d1a7219ac005872f07220c647808e2f0d1e39046fc856703ee1fec556837105b2143c0bf8b071d462fdc2b4865b0d122a747028759127615345f587691c92396c1cd885d0776395c7228e350cc62cec41546bb8fb61b3c35d41f983f20aa2296ca61087a14b21ffc6a715210f2620383c907fe32623fac80f16560a021f8cb891c6a2fb47258e451cb60fc238fc7fb127a21445f88c0d0fb60aa437a87f5173620240f785cd087a1b3c4dd871f0a2118762b38cdd199a2ab409288af0c2a18f459d8c58829f2fc455486250f921b4c30e839f1736256c4b087db0a7e162c0a7482f8ace2ab4344865b167631d2415cc5910551c4649e87c90da618745358b711016203c388887d105e052c310482f8fc229d41408b9b181a265435b4361899e2aca09bc40b155e0db426b8aad1566133c592882d06c20c5c2258491099e1d0409b4361905e102c55984cf06da2aa401d84d7155a0d842258491099e1d0409b431787562abc36987c9106a227c1898201040e080c5378b710cce192c18b817704f61f6c15989cb0e821f821b0cab3155e1f2449e87fb0cba1d044078851155e1b4c5358b7110121c6443e82a9115206ec25f82010dfe15ec1b08b9705b2158244fc7c910fa227a428c5d3190d20be205803b1566135c267863a905b29045d3463b904e18ea415c9710c791ffe2b38aad0d12196c1348c7486db2aa41b68bfc8fe7174c46f88b28cbb25e43f7436d8076102c3f9803b1566133c20584d70cba112c22b845909322ab41b681f704d11976556865c8fe71fcc2258aa90f9a2acc2678825104e189449e84d70ffe112c3e68825104e18942e682810d9e318a3ffc84b12c6318c5f886cf08662aac14047f3955a19721b0c433117622f41b047938536088a3b2cbed0ec2323238aca8b19151aee35c86ad97fe0aa2331cdf9156637bc700869718b519761a5819b094212fa329c825104e2d54280836c8c771d043f0836d904a2abc3a085770f921b4c535880f06d9102e2058aad172a03a2205c40b164a2aca205caad15de259401d84d715522ff422c8457155a2e54546819b19220b0c31a844b155224f441b884315f2102a238c2810fc21aec2d3443583362e545798c908817258c5f883f3928a1bd21b0c6c916e10c9e4ab8298854f18e431b89fb0fc2094e3f989e082af0cec5f2403b80760ccc559403b82ae2ab45b1825300762f942c0896282af2ab455482a7064e125c1298625097e2504042804106c22cb401d84d708962aa4312815717f909a614d826887e30e6c72b863a854f2aa44a082530c4a00ec1538a85126e258a1b6c87d11450a9e5598aad064e12fc24c8aa900760fc45598327165a112c5548253155a12fc15c8207026e258c556849715660a9c26b844b165a2fc425f8c371282094c312803b0b0224dc3d5836d16762a3a1f8c5b707e22ff21cfca6b0f921b4c2388b7110fa0de6405880e826f135c26a8bf1155225043128aaf14d61f243698b3116e22744405880f10fa0c344518471153229d44f285d3026e194a193c32706662aca193caad15dd0b662938a4106e1094e556819b097e2e54129803d0f4216ec059842d08ae2bba129caad172a2aa4556803b15662d2422b8459138e2ff2074c33b019603342db8aee807703a401d82530e72) (ReplayFast.packedGroup 6 0x1114254455389f62e041c9450b9a920e42280c9cd16b22722274ca05185112e601e840d01dd1296030829885cf0b9c26a8ab289372ae45428ae089330a8463580bb040226e224bce190ec1100e55684b7155a0a6c201449194522ab2239c445107d0b9e43a82e688e32ab415589e28883081c401440b955e1b4c43e836f8cce0dbc3834215815a23ba109c5c9042608541b6436f82ee0dba201c16703890ffe4c1819487f32ab425b816713250c961928e5a85b722ac16d88af18c10eee28781ff06e10db62168aee85cf2abc556836d077629ac36982a709ae2ae417387c90e8612943a0864b158e05dc55b84b707fe059c1fc43ff8dde203c22f855687f32abc3698a6b10fa22a41b782a908961f3c23942e79572135c55786d314d62ab40cd86050402306c63580c70fa22aa4559861b0be21bfc5a4844b138608145f9880b191e19e216dcd4d05ce0b6a1f6c5f111a10f5e54782a887932acc6fc869718d10eee2678ab2874710cc393858286db2abc55683c9054e135c55c83bb07ae2adc556819b07da2ab425b819b15721b4c535834b03be23ac223829b129e0db4442828f09c20b0c1d143ed97fa2aa4150816716f10f5e0cd8ab909ae1b4c5358ac716e208043a387451016306c1408635053614f44d482c30be2167c4b1866e8793133c55943bb950a1d0c532897509f6112c5208ab7096e30021cfca4113cd0e76155892086df272c102884f05510db60b3829b097e066c55c84a107ea111c35086b5162a22140238527148e088a1b0caad0542066c4918b14862f22144724313853622144d442db9a9a22ac4c185c285770cec57742a7955a00ec55b8445096e2fa2120c80f10f9054e22c845702a508be25f803d18f1068640184a082a7271c5ca4137901e1e742bc40dd8296053457e408582462a3a027ce57077500ee01d84d5156500ee06e8aad010a013c0a9817d0076135c3e68631098e295449e87fb026e2a242ba865d101e0a04595891d0b3e068437a8848842302bc548418d8f9a31fa0bec19b162d054e5598aad00760214027817d01ba07dc52a893d0ff606340a98237172a066c5d48635016e02cc4b18a2f0b6e24cc513857b104e20942e782a682a707dc0a9845708b2126447284c7045d054e2898501075e0ec440185130a020ebc0fb84ff02a6131c117415383ee14f4472824102a5063652a893d09ae1fac419875f031a112c22b845909322fc447282110aa50a9e2608470845f24f454489630aea1602108c4c70aea197415387f4831b24f441987fb073a066c2bd883f09821aba09fc96b15d504ae54e8e0481bb05f4027808500762ab4189812b08120eac040851307b62acc155851303ee020411180fd044a2f64204893d0ff6135c26584d3027e29044bb84d90d8a2fc425c8c35100e03741ee85a3000600dc5a280ea827f2c940fb8513010227742cd84d7106a0c5c225845709322fc44b186310f9a0842095cab3155a0214189859b007624f44b186310256290454289b7126e1d2c3a4857482572ab404283130b3600ec027817d02561f343188963164a1fec26b813f0896115c22c849917e206342258bf10f9a18c44b1893d0ff6020c03a86e70b6e237c21982b3121a17b445d89bb06c10636108852717b610cc2ce890d0ce617b445d8c031376203a09fcaad010a0c4c01d804f03ee1fec09f879505b22e5c2bd84be827f013c0fb8b65155a00ec04283130256166c3e6863112c62c9426984cb0556135c15d85270a1e142c5ed87e511c2236c09f819b155904fe2bd813f098200c405c86af0db616845d0818d0bf603d209fc2ab03ee2c9426984cb0af6130435780fd0456201c09f8153045e1f7209fc403084e10e41fe80b505da0dbc1888441027e168a15dc1f716ca0aac280836d172e0fb41fc80310af61b6c07b84bd0c39084605a81f705561704112825d042200c401786db0532168400281730ce619e4154869101e9084605a81f704f610e4037823909f904ae59284d3099607dc15587fb015e2c9c21783c9042229043ca83ff0a0e04ac27483d704b20aec11582db035e102a108c42f164a2c9c05784d3099607dc15587fb16ca12445cb814504222b341eb87950256096415d839e892315ec25f440b836e15ea1ffc1f713ba089421c825904be0f5a1e4c1f708b216dc21c8144873f08ac0d782da86db07dc4ee84390a010c4e559808500762ab40cd8c2312c624f43fd8aad06da18c42c08931150629fc1cf844b088a12441ff8a4d06250e7e556857b097d0db65ca80b7016616dc5a443618f9a0a0440786cf08f22e6c2ce87da862f144c0fb8b2707be05145664313955a00f40e082e9079108de49e8a850ee10846592852714820b6456684990b1107b6108870882fb133c559413791be2152027caaf010a00ec26b8aad026e0c5c2cd81ed0896115c22c8497016a013c1d5891912d61d045f8839e809f124424c84970896135c559804f104a1fba027c45908ae02d4222844b155e2ab42cd87c90da624f43fd804f08b2115c05a844b155e166c3e486d30b1216dc21c874114d62fc4103806f101e2dc41cf85f310fa2a6445a817c809f0d84186831314ea18c422587c9155a0aac2938a4d14a229541b685b700621b6c17486d90b42013c1f887250e56247c2f5823715890c4e5ed817f081507b609b8aaf155a))) (q (q (ReplayFast.packedGroup 6 0x2b36100820d0c0913fe55c8a6d14d613fc1068aae88ef17c45358476959717c44b187cb0c6219d216ec1ff05b929de3a18a76958f222c23442a5854a1baa551c56d0006216a145c2c30f920a2a255c4bf09552a4651f87f0951f2abc27685e914d61b4c454887d05521f6c40489ce89570ccc255440b955e29ac2054a89810221ba53ec4590871284625f803d017927e61a2885e82d3167c0b449f58dca1c3404180ec91a32abc2708a65148911864fa846084a317cc2f88250871b0e34556476f880a284238acea31c961dbc46887148f13031c548446994c228a45af86b080af01dc02b841b08d1147e28f87891cb127862258977108a2ada4abc2010e720c3a148c6350f620a424a5cab918ba13f206ccc4501b2310a49bc7e107e11f0e17384a68d830a6c55144ad94da29ac2568aae886310c45748b388d0f254452889f90f861b0231cc5c3155913d6228849e861f0aac18742df85be2ab20c2c18502f21bfa1a7caad006a255a11bc61912c614e209fcaad08b213d422b8bab088a2adc11b813f068a2aca09fcaad10f204fc412834f08b2115c05a8445156e290427a8b550b910d3e43c8ab3068a209c09fc45908ae02d42228ab70ff613d42258aad0b9204fc54289e10d0d04fe27984f508b2115c05a8aad0b9204fc1a78a850c72258c49b413f8c62252c1fe8a85027d206e140859f103518b6458862c905702c46668304902b20ac55a4533822a205211bc881046d09a60f88268874b0e94299494b950a252a36ec2070db91fc64bc87f08a5314a455c44b989722aa21c6c333071929be5978ab8845f0cec1174009940600224fec13313f929a64e38bf48fdf21dc3f7454997b62ad227ccab90a9213e2313c627155d153e2a78ab883db0ec40f6442b8dda10aa038c0a900e102ae55780ab0e0d1abe3578ab4828b07d40a24a5d86922c9a525c87b1511216e42d8e5094532b8c55c401d803a00640f140238046007c0f147a1807a1e8223ac52714862f844ee402b88ea00ac0e24a27955a0d2c57747e58fb60aa440489ee8b2b2adc0b385948b8b17143f2459589861652511c49f160612a2510c2010a4e28741b847e3956e25dc52187e2853f12d425441c3853e070a16bca0105ad154e2a98ab8936b26d455a4a1392ee2b8a21ec201087a288427c47dd8fba2ae24ffc2d30ad927ce51e8b8e93d729345288ac492d325a4556414b829613c24f3c90d055127964d0849e93bf154c55c48d594c223524edc34b114d15ae55a82ff0ad5272655981930696135424f43d3955a12fc01e841b0b5a0ccc4ab89c105e6200a17bcab70a462adc17b83d2937712f457849b980f207d4111485b9ca60fac42d46778bf20aa42f386768c5b0a6c5e58b1e8c03167c316860091c7064c55646b38e72290c359402b8056238a4dac2f307a1260e0cd8c1a92eb2acc1a284d5164506ce0da81b301d925b625f8a228cc7198c55c496784021d0c39c85c1155d257631a86250b2d124655684bf0921249655c8923950a248644586638cc62dfc4ba491f8e721ad652186b4872729041c941ed80ee07b2477c4b5177d23b61998ab291cf0f1c13388d780fe0892468cb1b1cb922d629385130d6522c60f8829b0bb1229e26084a09147115c22c84f518d9227e14e851303fe2c32437c1ff0a26025242ec8e711da2b1208cc119021a04545b347f18fe2278242acab90e66298c233485192ee2ada427c68f1c6110ae3a4842a8a6714cc61c484985f20daa419c73913bd11de4b18476803712fc00c801b17911e4e04089dd010d09b607e879280cf0aac586405f80be019a043c6a904d901c60438070905f290c44589b6905b189431a895d155120ae2c18bc6902b1b3c1f845bd8556168c0e781610af90f4e55b81670b79019e55a806713fe0f4a402cd1d133e34e445547838daa1b4c127445b9552175c4a0845a87a7019c02f83d28a670e3c1e28ce518c2347c2998783038d0e4e55c8a8511020e4a3b2cea30ec91fd62048210896312c425146d78dae2ab23f5c0750f2115e655489510af11f962f183068dbb00341ef80790db90fb64b183ec83c7078c55647df95721d0c4da47dd8e861ac21bac2010e720dd23e7cab914c22e121cec39d1559199655682ab1245179653185e50eed156e14e81f112d90bc65548081055619920e3c38f078a339463086510ad21b7c68a855b05e2071c344479d897e24923cac9a1185503d603a80f48f23059c4ed477180f61e423afc80b11ad136e4b184da838714840e14731884e0ff238fcaa905563052388c88110591c262a6876884cf0e0c1c482668d77315c59444db921a136a136cb2704f5099e13682668d6f21d44b185b28d5f21d452688dd17b5094e4bc82528acb10cc2b282a88d5b2abc53a860e890b2ae439c8a8509091a9652385528ce319cc0b9831c839f168c0e782988cd719dc5a686708cc72ae43a18ada8cbb18c453e46538c62258c2ba8aea8b272ae443c85928c7725ac2178a448c6f18dc398427192c618c4351426d84e209b414c4529889a14a230eced5078117ae103806e8607295418145cf8be210cc4048a6b11ad073e03d8b1c834b06940e786fe863b27444e9831c8b87064c5d145b3927a15d4499458b9a3a297461c438d897e0e3225dc4bb18591626056858882cb096c0b2857c8b13069c1628ae68aaf) (ReplayFast.packedGroup 6 0x2ae429884f8825f148455340279566009c142857b097e2ab2096c2810aea2a42053ce5107c2394a013cab30caa009c26a863880bf2ad4030807f00be029a08ec38306cd043e55a80810a2626d202ac44f1519013672883eb0ada0ee41698c7c804f047468a869f19ba20ac690872f0896015455b8285050618cc76a8027009a1ecc3d5810f15723c0422b84590b762a344e38aa9188631647318971010a0e3c4b1860514fe2a0c4b4883b0ace2acc6fc8b19100a1b7c1c88319025e046c08f86cf0a66318c35c8ccd140215b41548a9b179e29ac52d875b1a56241c3ff884d153a1bf47028cf11c8224ec31e812c825f047468a869f19ba20ac690872f021e2ae422c84570b76310c1c78b19100a2a3462c8aa912e225a436f8391063218cc02687ab010a015455b89c712c620ec13f82830896009c6fc87b30c0a159c5418a7f1cc63c0476a812f14da29ac52d8d2b0cb61a2454e8e050eb224ec0a5890714022fc4631856d05521b543c1800504aa016c0f18e410eca0ef4666863c82972db455b884d046e167c2f688bd11863904729814f18661d92097c10f1572116422b8a8d0c6601343d585bb1552021402a8ab712c620ec3ed844b004e2acc4f7880905521b245988aad06662e92096c3bd0ec9043e542804d809a1b3c164802700aa2adc225863300da115c2dd8a8d15521f3463184d715660ccc5d28aac80db2ae43a487ce809b009c2258055156e18cc02680cd019602ec06385b708a22aa2026c14d023a34544158d21025e2c644028e63004e3b5434f872f0896015455b86331bca1d5c0b7811d0896015455b82830c6609e44458655021e18cc32a888b14c2009c08e844b00aa2adc14182790daa01b4026811d08961b54559806d0c6619544458a6100aa2adc1418279015a030c05f8a8d155216dc04f85930f9e24845148ab50f4a1ebc3cd8aaf0a4e28dc51e8aad097e2e94458862d09ae2cc42b5812d0e3227441b2876f03a610fa026c7cd12c62bcc4988797009a115c2dd8aa918c6135c5d28aac821f043c277859312422ad4557804d0ede258a087c055156e0a0c13f814b018602fc2db8921049e043a0a5c6330caa2984013844b00aa2adc141827f0f9a258c0a5845708b216ec554808510761f6c4f7880915660aa43648b31174a2ab20a5c96315ee29843e78921049e17cc0a5416f95723c0422b84590b7629a45468aa9188638c462c89710f9a25a436f8391140a2acc6fc869706661d6c70283c918b225c44b48d15069e258c4b88c5919ba17c455d84f709ae33c45d2816e8793153470c8ded17d60f22228c7cd010a2ae453087cf12c6222c004883b14521f6c4f7880b101213c4154859f17e2213450089f2829b18cc4b18a3904e22ae4446845708b2053452b434f955e34ac2b38bde82df332c0e3404d9566222c55b859314522ad42938aad097e22c41a7402780aa2adc141827f08f6120423f847d089a11442278ab9150a24840b7804d04aa093c216827b00b62acc0138b42869f18b42b5812c83231b0c5a986d082d324bc5bb892c823b18cc08e87a50e6a1cdc39c8ab908b2115c4e38a8d0b762aa413f828308961cb422689631076015455b80850fb62acc556828504f212fc1998ba509ae2e6c5f886d50a020aa43cb8947101227bc5368783009a09542db805b069d05364a389ba823b047455480b7016616dc448411d88960154141827f0c661efc38a87c11122113422c8457151a264408e87b7029a2224139414d93221bb43db8963125605343d38ab70502202c0b489631076135c55d8aaf010a318c3ed8703032219ba0b4cba515590476448845908ae2a3422687150896015455b82850c6626bc02a8ab7098e174422c8457151a264422687c10e2a015455b82850c661f345be8903120a266c4b1883b0896135c0428bf1055218644b18bd5023a05a4140499b9336128a4d7c9af0f562c3426b8c62961b128c4cd49af8f9a2df2448c44b0f9d17464c887c10ba201542638ab68ba32d5c280c6d508b2115c2dd87bf0c662a342e8844d0896015455b85011016202414087cd17e226ba280c50116061f6a280c45908ae2a344b1844d0896015455b828304fe18cc13c8501139a2abc5368191049e013412a85b700b60acc0128a3f029e24c43d58ab30cea2fc42fc8005155a17fc25f8097127e0a6407e8ae311212c0e3e68084935f167c33c4891884a2ad23e0c44b019a032c2db87ce8e2b0ccc55943c98e2a0f2471a40558f8201542228ab88ad70e0c1c48b1e80ab18cc44880b300aa032c0238aa9150a222c4b18a9312621e5c2b548918f8226bc06686a0829722440a5866e935f222c54287c10c66258c57b827112620d2c3cb844708921a845348025135e2ad257ecaad02ce2de23e0cab3108a2ab220ec41b007a1f021f3cab50a2e0f9c1e7436586d210741b280410cbe1ba2579caaf0e86183a578c45f08d126462e5899094e329c4015415982b22f9a4b5c96b0be22c42575c4d7144512ae22684aa95c712fc1998bca95c30ccc559455d866615721b3c2f906cd0d3e5568035069e011436c49bb8aea24ba47ac41f13751e863d08aac8a8b067c19f88f482ef1c1c0bb8666887b151421e86fe95b70c040ab4557896a155a4efcab912ee2b4a3c4c3a9080a1e22435c5270a46143c55a888113bd0b5e435872705ad)) (q (ReplayFast.packedGroup 6 0x2a1439c847f00a5040e0448de5155a091451c8395155a0a8405684b9020604242068320872b2ad4556873914f2117a190c5450bea0cec1d483fc848b1f3439c87bf0c2e091453c8739054217d419d8ab3068e1e2422f8ab4848b15bc5428321128e209440785cb04890e4e09d83c485b72abc6958567091102265598395199a0c140588393072a333418280b10ad20e5466683050162002c04486b31559022668a8d210e5e1d5c4028b19071e1a1c62280890b1202c468a8d2105b5162655c8a8514ee0a743788afd12462ada2b4caaf1a5620a42b387571a9a34dc6908d231a2a2c64441838f188a1efc55c8a850e722ab401e87cd0c9a0c841fc86ef0b122ada1c9cc5902762c644098d230eae20145e9899f1a2a347c3498393053a1f2c3968c590276009c199880119ba2ab43288ba9079e217c2b48ab709ae22bc43f86d304990e4e18280b118b204ec58c88130eae348c4028d15133e1cb455c8aad007a2a14318802707f22adc4bb839315a62ad444b88990b2e1efc1394693955e34a43498488824f049c03e80f691072abc53c8aac8b1312744ef42db8b1233746728aad05b629e46948d3690bb17c45358b6e8d670e5414e885d15722a140cd8a6315fa2adc4bb86b290bb0e543968a790c0920ce17d865e872b333418280b11aaa0e5440987f7163204ec2ad8c58905334ac557800b0ace1d42411c5f30d0a08da409c00b1a461cba3ffcd231a6e22aa3fbcd29155e002c3a8872f0d26345469047e38a4e143c2a747c79846159226ec29b09b91f064a3862502d1064e25f81928dbb004c36e415188f21b3c38c815115311ef6040851304062772208c015001a315c3f540af80ce0aac0b08299082202ba21dc43b087e16023d3c08113b91e6e4ae8aac8a6b149c52085350a051e2e067846e8f0b111415d40198042006414e85a300f607c434c478395720f7c41c477386021fec0ab4327955a0be425f83268297052c55c47478ace2f0a38bcab7148625dc3f182a916d220a2375c59f0f9a2132371c1a9039a1822336cbfb1bf21e12334c08101290846206821085970b2c55a464f956a0b2c62b464d8dda2df21f2caaf0fa21b341f246479182208c154463f955a0a6c2ff460b92c60d022e0caa900ea1c7a0b5c74702d516a6556877316311486530891e880f148415684070dd5160e554808108360a744c4439392ee0e4a29bc2ab0b81146e350883e88bf2ae42428b8109350cf622f8ab884eb020428d426b9216176a12bc3451565092e1358257049609d438b833c8a4b1e2c1308aae8413082461245198666217a0a5c44d029513466fc8ab30eb61a5a258c4b702ce088c0418b0088431f345418a670841114e26584b08843280c29b42cb8836043a057c03701ed022658c8089015e2ab4210879b01120b2c302442195720e3c2cd8c42814b2ad45db8a4101490e7e55a860b0dc60c041cf437b904e1882057c0af01120b2e58c813b18b22cec55640af96320e3c621813b18b202240578aaf155a260c30240a595b616a2028cab312ea0d142178051014a0dea05ec03d097e103419d80bc848b22643a584210cda24c20f6c19b0ab1064e40184a281171f44409408981122c640458b19071e310c09d8c590f4e2ab2045caad11162ae41c78c43027631643cd8a790c0902264b18b19071e310c31f864f0c9a04ec62c8305126624c41a58245155a022c1c78c430c9e18fc4b18931048a191c326813b18b20abc3d387bf0f9a14943cc8a831572064c6778cf10e561c94457887f004600742f385f1055206545578005011207dc0e78c9310ba1f020c9c67b19de33c439587250cd218142a8851910ba02240ca408b98c2339466e81931392220c229844b0f7a14943cc8a831572134422285b7156e081c30282cb03da022c0a28ab50b5e13ac46c85830f0614fc5008b9a8f83149c37147a7842a066c15f894d0c091e964028c668ecb0a6c63b44cd90ea223c55a851309f9132626484cd15851d665208afd156d1cd600c8021163d1c564b4865a8e031a044f546e5826a04c460446e193fe216a284c97710650a8e15184c50a111b7e55a83b10f8d15c63ac8df91c0915be4a38625150a15c42b78ace849b29ac126818084cb0e3c3284191956e1fdc4ea81908437099461c42198432086c0df46c390ea1c02344cce518c106460c88ab68d0f0e3c30c8c4485db0ce41764655889611344f7463d8102089c6078b8c8c6725dc3e74561956a15844a189f48c5b020c50445df8336031c60d8b3b155d176660c8aa88ba30ad41608ac28a032cfc55b44f989ae2e9227bc1e9155913be37285df15b5136e55a88750ac1122669b8d4c86831f441a0448199de33c4392872b158911fe22584a088fb34542b3863c88f702cc2dd842d05e62072234c9bd0b45114620d8ab50f2e220449843eb94fe1a1a1f0c52717c20f421e7c33317490f2626a83330b850ee61998ba486cf1f6c18e86e086cb2a1457b427990ea09e455a431b901208b40f7831a869f0f7417c83ce859311a455c42858bb20a0e25f801b18be0a6213cc88b111e20e2003ce511ca60f84003885c84ab135c26a89c51012203c56c416f8be21f2c0b7424f8f9617c426d41d3868a158a0d1c5f112c612220c0c2a90efa17a43bb416f9596258c0c089e6829f2abc3e585f1034505363e588ce8297) (ReplayFast.packedGroup 6 0xef655684b702ce06fc0208af90abe128c10289cb07120b9c604836f0552118c3898201034a198425840478536066c0b381f10ab214f401282350456011c28d43898e523102195ceb50c0e31646218d15199a2aa44b882df19ba099455b8aad096e059c7178ab51d4a2acc4468d1d078a02c44028629155e34ac35985670e6a0c645d985710a9a250430c882b1aaa066c14d81f1065615640df853d1bde009402082c30d262be434780850aaa3b5428d80cb1cc60ef45d4838890572aa43038619156a22045568ab715661f34199896314c220ec0cd89e11752157c5da87cf0f5e191a0f7c80903de307a303cab7155a2acc5d4882b14c62ab455b8ab3032e2ad442289e10336111c5468c1b0c0e2a1418987ba90572ab455b8ab3155e065c4228447105522f60f882bf0a790f963a283e490d3031c45e473598861cd455447ff98861ffc554486598260aa239acc5912e21c521c8c50b0e6a0e4227ac1ab09e91f7e36488648c2b2adc55689350b2916d61d783b1134113264bb87de86572abc2b38d2b1a2a310c554832b178621fc2fa886902661852253c5b50992129a49dc58f11551b7e36f842c86170a6c1854935955a12d4291894f14761a82497cab914ca2e2a460c64d133d0f06523873314c623021c4c76b1c6a0f0210ec389043922262a08262874b0e94700440f92c6103a2e7c96310ea173a23bc88908ed22663668a3e870b0e1420b836a87c7172c43643dd9032098a196c32d07ba0f8c56143e7956a0bfc20d83e687830e841e0477f9d5222621e0ca8b15621de45e0854b1d9a098c1e08540874f0e9c3bf48ab941e1dfa44cca0f1d7d1db67258e5c8ea339243b6472f9c92397234fc69f0ea118a6314872e8017002c39748918d3e1cba2a5ceff0a950f0e77f83c28a833bfc2a048599e02152a424cf01078520667808540860f020c183477d950a2ae235dc00d12f90e8e35d8ab880bf23641d1405980b2017402f474791222ada329c44510b108263298ab4817f02fc10444cd9116133216fc51d05bd101e25e84068bcb067440c45cb91562aca28ec38f0b95130e2a6876a8967130c44c441f870621221f3c3c712b201f41f342a58966147420f82a4874b0e946f645218efa179219bc337007a130c17a8c2085a32ae44bb852081230244168464f956a080c1ef864e8d7b1af41544639866618e220ecc4504ca314c3a3435f807a106c17f841d16420d7a496cab914c22e2a491c66d1c69145e28b846c92432acc1e48aac923f1ce455c490b857a009c14949078e722a1441749059c62309a343cc5b0d0d22ae09588aa920739441f48e5291eb37b434948e998aa321231cc4d50c711a4e32c869289d31a5c27448dd888a23a246bc0271aa9233e3cb84091269230e556827b10061992460c879146922b65578d290e6622b245ec3ab080a30f2195caaf1a56159c19548ab984e1a5a2c5c5670b15226617f836a90b3112c3e74653810221620cbc013001e065c28d411f9bda194a08dc11b022a1f8408f48978c3228ba1cccdef0731224625b8be88a0b298c28247cb92c618c43e5840e90d317d46298869032917ee30b85fa85331a5c559403985320f1c01c488d999a0e3a01cc40d0071221e12e88d691071f8c3f5469b99ba1a6a349c6931bf238021b2c63106c920ce1c1883290ef066c14d82929057066c134482985861f34143481b928e2f5214fc443099e0ccc14f40f595520a7407a47fd851e304429d40d1956a03442d7438f871e31845dd881104c914c65368531139900e601c87fc8e6b159c39a481387aa00a44c547ff98b225c417147f78a462cca3f8c4910126278a3d2c5750f810e8e46e871d07450636377818c8f131e2455983cf15591e262678ab28f0b009c14947618c66267a39acd2918a5199e55787c90ccd068625f81a08d672abc69585671a66142a34dc39319ca2eec6668c3084331a7c10c43218c5218cc397899f0641095626782548d27386c5f546879c362fb232dce1b0ec115c654e85708cb32a747034657940a15c2329ca051c0d0e466a583908ca320ac690464d9056348a005c82b001502c60588d208c6702c469146298162002a16fc2df0cb117d616f865a8b970b7c68f438f871e195a1e2c38f07891626542865284130034104453395e22ae2266c4cd15710cc6314881a823f047c2994211866208422b7ca13157115a600f873489ff18cc55c43e194820f8222fc42f12d51146206845087f3298427f42b1856223d2148c2010521092e34d824a872b168416181170ce505ae443816a84d709ac55442a388320a8a129c87704a50dd64c8812c864f28fc138413b8d0a2a7a084c82511121fc2081c97710a9014e5568109155e040c62c813b078a02c43fb8d2916321ffc18c8c671aaa00f41fc8ab712ee00f41fc8ab714862a14399805284331cbc10c4309936600fc1938c4882132acc1ca810318b204ec1e280b106662c644098375016e009c0598d550612319c0848aad15de066c28d88a3156e290c42a4375955a0e540448de50542066c2ac837514722a1422f8785105e2ada22fca85158d0e5655989e1155907b615081ec8643319c18442458d422afa10cc7a50611040e0818aad054200f40cd84bf043226a2084cd23133d040e0818aad155e00f408483f9156d04265598aad0336290c1998aad097e))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc03b82fd10460fba20cc5ed0259091e1238ad68097012c3aa424795722adc22286b4837f2ab40df8ae112c906fe55681bf09ae0f3c55941bf9242215431b8ab9155a29e43e68631097e00f40cd82a1037e03f455a88bf14aa2334225844508ae116421285bb15660f3c43a896308422fc415383010a021bdc2b088df116e0d9c20c8247126123365a48ab28a43012c2db43258e120c9429048bf95722adc5568ba9156518de55688bf15722154557872d156a248431b83790d562aca1bccaaf0f921b4c5358ab306662d2427c844b16e20de420548bf95722adc2228b491565208e41180f6913321d461140ff80ee0bf407f80f690bb17a437f48559572215422b84590b762e545564855955a2d2455946b5956e1ad43a348398b1e1e3a3e1c0fd17051e1631a8a2e8dfb3904135464795720a7441c81ff0c8d1476666851c85af274416b4375898e0dec1ba46bd957208340a546b39572144c0ff894a88d72ab425b846b0f85148675a858f0a411a9610087b30b910f96557860b07ca245a307c963155e05bc1a08aaf0c1e22640d145d79752175c422426b8cae09aa053c0a712061742349c2a1033621140cb8559088e16ea323c5b50511187e55883c395160f0a2ebc44b10a9155631a8bd0890b220457d41f383e62ae221bcab911021a920f9ca430be9043655c888b0c3e04320efcab914ca1aca0a3c1df156a051c556857303e615545574147828e2ab20efc48515660ccc55681ff156a21d455489410bae066c27c8435086e077c3128c1c890b2ad443a8aa9128218645568aa911da07fc27c84b1090a10de5548ab50bae066c57788dd12ca112c21b457383e2066c30a88a889630a6c0cd87850a791216161808488b7153c5458c4b0d260f0a224c2c315750a3e554861912c629ac369860b0fa206946318a9b0b3a1bf435e426b8e1223d442e41f3833607cc1998ab283e72af422488be83bf0abc3df89a8828f2aa455c8a4714c22504476861912c6066c5d2896507ea135c1de892d090a2a0453d8201028e2ae4554894111da0fd44968201090a298430c89630bae2acc3038baf034a0aa40428b4f1839051e55b8ab309622ebc0d2857308b609ac15789a3051e2ff416181470c8e19cc0f9870303bd15ce2b98aa8886f10dc55b48bf95720fd4572892c88ab111455e43dd874e0f720b5c44d08aa133c0b548ab8d420566401815891530a6c0cd89a8911326842ac43c3978222ac1e1455582062ada224c55508922a3243ec3a707871e3c1e1888890cf1efc568461d8f1e187442488be909f03f44274865889625dc41c485d90da148242ccbc10f1d213e14d81be9093163c752400b8ca2002a326c88d0c99196e436868d0d1e196a004c961001110de55a8a5517e210da0f7c9e903de0aa20d2c67d034920ee1cc892290571a3c3b54481890223dc5fb405f88661c8c02f47e38586251232dce311895148655883bf0ef21d44290826287bb1e3c3ce83dc8b9f22fc30e454f9c82196a1ffcab5026204cc4a08712872f0e5c16f839107fe142a290cbc10f1e206220cc7b90a9d0ab60908520826b049409a85ce825f1064156812e8c3b3b3c30e43c39d9a0f0a3cececd10911e3e766861c8cb337bc32c47519daa21622a5ced50a95125e24b87508cb7196c3a8454d8a9a1d423b4c4970ed11dae32d876a8cdb19b471b478d889612820c0c72d030118560f88614800f240c003446b88d62ab23b6c57d16c10bee17d8a1a829b29ac0a64607899e181a1dec3bd157112b653084ac8d77003c35d40bf802a02fa3a3cab7157a06b439d426784ce239c0b082288e27219455a46ab889a1aaa385c3f7134e2332366cab9146e296434e46cb897e200c4af46b583562af2196c2f906591ace55c87330d690d062cf83408d570ccc3ce40c38a76030c189446b896e11ac0df45f5957225dc560454f8f9a1edc323453398862aa462c89710be905de5578a6b02ee135c26a887d11521f6c12a44f5957214cc358424b84962b12264c4c915710a1e55c8a6112ee290443c854e80ab13d41438055093d14ce5bf84fa821b2ae408685328a3b147469941039572290c081451f9356213c28f452182661ccc290414d8e5a1dec365814c830329ac36987c90301148636987d10a411a4e3468ab08a3f1e3c28f468d96361db2330c02710011496292878c8c472abc3a1860485af27dc16b46158536009c355460d92c620ea303c4d717e1157653686548aab111c55e4405875210141fe40ab955e0a0453a86cd01550fb64458a6507d90f961f28aae804b009455b8ab3034e1572258c1a70ab9110e0028b1e877b21e451442fb896a0ccc17d838306d1071615781c48657261c036410d822a0434311868c845b202c4f7421783fe29ba012c0250c2907be116821703dd06962f3853882d70d141da83b313c900960128ab902932adc2228aad0e8e219c06784b702ce143c0ff819b053629c2023c803107d009655b8ab3155a06943038ab7155a12dc0b38ab515662aa419587d114c61b4c43c819b0536278420181bf0962011c4f0819b0da6298c0b583450abe08144e189cb1016052443c89e109620a6c2ac80250196146a023cbfd12821864023834b077a21120d2c443108905262f88a630fa20f940d282810c1a19e40a48b4a89631b4c531874315e61f8c42e82610e15) (q (ReplayFast.packedGroup 6 0x15cc0c8caa90f9a1832034c069028d054e5548617160501a655680c300d210d40348aad01860f2428c83330f661edc3d58aef09f215cc225840a80d3310c55680c30c9a146475a888d06660f145548c5912e2186456b8153155a030c55486190f9a02141998ad7150a01a44b18519097e07dc01387b315de13e41ba844b18c62fc45e586d505521f940028a6d0b4623f412885450b42180a0a9cd55174a2ea410682a315de13e425884cb156e3a8c225815317e20b0c053858f1576398c0428d2b133e0c8415487e50a3a319c5368a1f0436133447e8e41006a075c554881b108206420ebcde512da09ac1c586f51c610726554837b0391043630387e480d32adc22284b508aa0bfc286846f00d21d1a035c44508aa16d403540c381862adc0f98201021a030c55b81df03e608044548aac81872ae444580c315ae07c40a38523155223fc14f84b506662ab40eb89e109f2059c4f48bf108d9030e0ef80c3040222a455640c383e6077c55c814714c20784233875d03de2ab40cd82f7018507be16182bf12e5078655c89e11559077e0ef8ab911162a1416882c90896165455641df95721ce4530849b1569075e2918ab91552222c47f84b502ce2aa430c8963034a2ae4530833313c213e425882c3010a0aa40f7846d157229844bb8bae821b2aa430c8963034a2ae45308333156e25dc55684f9096225945f882c3175e0f5a078cab71d4603c408641398a9e1a3409c4163907e067c0b141c9898e04b20dfcc4f037d040e1cd8102837f1a1c34b41978ed21a5a0b5c86d15622f043c7881904c61e743bc8a8b0d2e125a0b1c1970e7503be2ce8c031099013628c8eb51c8200f419986971bca2ad471883ab0836013473187091bf22a2c5d88779184e1d4443680ee813323d4462886d18962ac472289ab0131040e3bc804f020505766fc8c4c829b11642ee40099506002204cc3bf18e60e9c04c413995162ac4086c77902072f0404cc751013103be5588bc101331e3c40c826280fb29ac03e40578b3a021402b884c80fb18c412740578d2212e2029c9630c321b0a00fc0570da6007c53580530ef62ab40cd8499029901ae1dd8ab880a7014c55c801f15662b5c566816b155a2ea455b8057003e248456b817d0e5a066c3e886d315660d1427c849107120932029c01f15660d1402b873300d62ab449c89e100fa2ea40cb892f00a501f602b819b1242007c05d82a105162acc4f0888b0e661b4c55b81df13f229e424383790741014e0298ab480d7007c559888b00ae29ac49086d3068a1f4456b82ad0f1201ac556819b175227840be855f05921edc61f406b8f12015c49082ad15ae1f4400f888b0e6629ac3698ab7148625dc4db8bb505521674556817d0c621edc38d884c80af015c556806b15662ea455b84c7003e2abc10682a1033629e415d844b00ee2ad45258a550ee6278c3f880fd0b4e01f442988410fde0cc203ecab5003e12fc01e840d054202ec0ab85ad136621d44a0830280ef2ea455b807680d7015c5598aad1572278439c87ce80af007c55780bb03da2ab2029c3a90fe9007e0df8053150a2acc199801f155a01f40df8053150a007c55684bf00d6066c15087f1007a298c5598027083618c402b87bf06b21bbc24e8509156e11cc086835e80fb2ad41e0844b15dd007e559833300a6009c0df8739150a2484557801f148e220421b8631041a2ab4150803d097e066c5d483cf15de13e44f0806b05262adc09f89ed05860a9c2ff87f113260c0407e86f7136206341c487db059e171c2ea80450502106c3cb81d6803f014c0df807d156a2acc1998053004e06fc39c8a85096a0a9441786530952134c55682a10336007a03ec907156d01ae02981bf0f8610aa032c9b30089014e0298aac80af1b64199830901dd007e01e841b156e015c259801f00fa0f9c09c80f680af2adc17f84b3078e058c0e481e10132145c4ac40538206066c25f8053037e015c5218ab3074215ec0ae821300ca0b0c519820103e501960cd82a100ca01ac4f14065815a18d40df819b097e0ccc4bb8a43007a0a8420d847b0b760bcc0518a2b0fe2264c1e380fd059e019436280850fb5015e0cd84bf007a014c20d81bf156e2acc199857b077205740cb84b3088e31b41b980571125040e0df8ab304860e840818aaf033612fc1508053083615ec34981ed048a06fc25f8977110200f449e87fb132603f457688410aa9091623d806b13c5084e0df821303da040c5574243837e291c55b8ab302bb175c3498aae80a735540df80531cc6248466e8ab5148e2ab466682a1007a12fc0cd87f10db2264c07e83c307de29ec540815d1d462acc34b833312ee0e842bd8965020601ac75a8aaf0b1e0fec0f680ad0b76316404f869b1182319c6fc84d1048a2ad452383fb1102207c26c85490fce1c5c4fb884710a6090c2dc42459bca197c40e8bb10706036417e887317c60e920aecaad097e00f44c9819b05420574232846b048a07b21f7c3c3155a06fc55a8ab30742164a1e1caad156e0a840cd8afc848b02cc05b824485fb38bc61382fd15690e860cd88a316910bf64158c4b07861a3c3f642478742187a109c19b1146084a0dfcab9037e21545598333048e131c56b820d155a29e403bc02708360a8401e8b49079e01dc01e896306660acc3aa85a106e6180c20c896c80ef) (ReplayFast.packedGroup 6 0x1c240e38102830305143f24051867601440a68aac80a3031c0128ab3067601443038ba5155901460638049004a094c04d8ab306762aa4039805103362ab2028c563155a2bbc5ca84f902a6037421987db05521f945cd87f914da29ac3678aaf03020ae443d85b70e1a014428841818c2e0a0419882b30dd6190421c86450a2216920a2c153172a2ab2081c3e302050336066819b155903360638ab303fe0cec0128aa900e60334296883508ae11644e384df0c3221d4611808501f2181c5d28aac819b0cec0348ab30ac61a5c62580c700e62aa4621888d1a2a00940a2845708b2271c0668de5155a2e945ca860702a603743f28a6b155e34ac2b3873510ae2ecc6fc88c4828b0aec55640dd90ea0ffa066c07306762acc2b180c7009200941298aa912a22ab45d28b9509f2181c0a98621019a0a043678b9b13aa21d438940cd9552184c2e6887b004a1fec4a88a5f10961632063c44b05762ab204dcab30c7101ce556807303762aca039c073086a2ab2039c145155a037404d8049004a033412981ff0676031c59d887700e613e45578741058609020a2c18f155903764348ab2819b2ad44348ab2819705143ca409b81360844559409b87660ed44d0824508722acc1a38aac80930d2c02483b5013610e42db85dd1559026e04d834b051e0a7c024805183fe0334414800f15660ed41db83b3156a00945548aad00a212fc14d86bb006a1d9427c894f127e16842ff861702a603f43ef83ff109a19e42b287db0dea1a043418b070ff2299c29389eb07f208fc22586d08137012414f809b14fa0334556829b0d7600d436081cb0bfd026e4108ab28093026c024834b1566134c5d28aac81372acc257829f0696132c2514049853e0d2c1148ab30196012404d8295154a1004398409b83fe0a4c15a84010e620ab2024c0dd155e29ac02482a50c0a032c5598229053e07fc1a5844d0302100404d899909f22ab20c0c3fd0302109c552828881bb0a9455786d314d6032c5598229053e07fc1a58b3501ba0bf414f834b15662cd45578a6b0c0a07fc20082d11332026a17ec3fd08ee109c3568aa501360ab2065c0cd019616dc51342d18696158a156cac30bc22272152c639156508a611482a505362ab2152c0490a0e0a7c0ff82a50a520dc422b8459138e060414442a5853e07fc3118289019a032c2db8a26845301a42838049053e0a3c55a81ff004a2aa41a5852b04be0b4429a850312ee21e422b8459138e25044fe8ab3055a0a24114815301fa2cf45b982a4855b0a6c556404980920ab2168c1ff0a0e14ac27e42ad955a0d2c559829f0ac6031c0128b95167613e4557874114d626641bc42a5804a1f6c0ff8aa90ac6128c3038c0b054a28543f240739566031c5ca86ab167601ca090c12103210a9655a8c0b0e26149c16c88090aba13f214fc19b15590a3e147819b15590a3e5598a2708ae11644e3891b122a249c2268025075621940ff852d15520d2c43481a5105202145da82a917e213e455640f9804a158c3f240e1813a038407c8ac285172ae453287dc84e72ae423a856e84d718d4318828c84ab06ac1224171956a1adc0b885b0849b2ae43a18a6511022a1427a4245955a12fc3d0409381262f72121c2010a4e119a116c33307e9086e29188511169084e6f2869701121d6a107ca4f119e03b2106c01f03f61e9a04bcaad02c2066c2918403012e08820afc1fb02bd02d60ad80b501ed07ce3d0842c83df1bc423841e191e223cc5fb41df955a12dc1ce41d98a1e10420e4cab508120822012c069004906ee19d814d00a101ce55a8aa912822abc3e486d314d61d040348ab3067600940c887db155a12fc039844b12f2205c5758a2302ee2dc438c8255144206ec173843d060222ec26d407380d200943ed842f067601cc4e58377040e14845754191956a21d4554894100d2009409881330e2501ce03480250fb60cec3f289ef05a62fc4303880d15d60b8422b83c700e6064a0c0caaf14d61d043028aa90c2e054c034802512c606441a087db0fc208b453a4051972e2fba024c33b15660144217838d11c627c4556845708b2012462b86a704f610e461e807303b20d5a0a3c1530fc901a60348ab281872aa430c40a7853215b404c406998860f145548333018601a40c08d5503fe2ab40cd86ab086a2e5429e8eb518b2186c161897115ae2234042814705462ea45778ba508a603a455b8ea30896181c0538e631526163c14789630c1a38c4695876106421f9428e8c6714da298410d84cd1c821a8c6f2826a83030724099812102622aa43128aad032206042b98aae83af2aa44b18676839307240a34139984e312c09c41c9955a12fc55486250f7e01a406183330a32077c0618aad0a3212fc55486250f7e01a4199820d039206745ad8b5d0bca23742518ab70c0e15cc3d7815318c62644139896306ea1f6c15486d50e06202c5718531000a075c27141c981862aa431287bf00d2083455685190666009c0cd829b17522bbc2b984f9096216ac55b844b02a62fc416187370e9a1d3c3ed82a90fca318c0e486f7000a29b436a8ae3041e168c26682510aa1077e55783290e821b4c53583590e5a1f24433870716ba1794405876283af168c128406981862aa4556806903ae066c21a8b951922186c161860c83af2ab40348121026604c40c08aaf16a2))) (q (q (ReplayFast.packedGroup 6 0x258c2ce85f10cf5027e5568015802200540498ab90b6e2bba049ca8502f22a140918ea3156e066c6aa8b7b150229ec0088015003e0a8468a80ed156a38bc0988b170ace30ac5b581f10ab20a5c7318c590d3614f406e80930ca2201410c82c118ce04ec04f80ed16f6034c09881f1033630ac150809301ba000427087670b3e258c33740d394ca2ad40918ab70022005446985b715dd027e6958857172615c40c08457013e2b5475a858f01a62adc5ce8ab5156e1fec52089630bea05c453083670bf9034e6f2881d097e00f45d2811f11ea105c21180d701b2034c32f80df01b6201c6378a950e2a039c5e18e51073220ec3b582468303005c00a836c82f32e9426b8123156e25dc4b2800117e2051c2b988a9040218120a3ca6112ee2aa430c8963034a1f942ce808507ca0b0c0f884b0828b2a1414d8a6112ee066c5bd88d3040214f406e89a90586258c5f88baf023104ee00b801516c6027c1b6413181da04c404f8ab505ce2e92098c017002a0db208cc60d15bd03b60768017002a0db2076c001150a048c55b844b08ae027c0518ab301da04ec5578a650336114c1588b7b023202b44548215056e0b1c3528243158626340a283d8823304c404f8ab301da27040a3879716f60004557811909c218120a3c0010246112c22b809f01462acc0768aaf156e29940cd82a107c2119c10084e101ba167c305414587d20fb209dca85155e29940cd82a1082a0f84233820109c203744d48aaf0b3e182a076ca850336114c158801f01020a8407684bf007a0e12098ca8503362dec05d8b1703ce24a43528aaf058629945598aaf0812005c00883a901760ff42f8863a8247111c47540ed945a07c42e8853c81d3003400a831681cb2ab41b084471089038e3438eb50b1e116a070c6350c620a2206ec6350f720a22063c6350c620a2204ecab51c5e1a3c192409385861f345194091853a1984430408f834e242c4b7402987aa00a4030898a80e71bd41c58ab280b70a7405d813b01d901463d98604807f0274118805b011e0244166403780a2007c0ff829d017600dc01f8ab50756144c2048c0f01022a2423081c900c6204a01fc051003e2ab42cd819b01ba18ac5598345018e024c01b81ff053a02ec03982450fe211c424884f90b821c7c01e84b9007e01ec10f81cf078e001411782ef112616843ef82a90d16179c4b1866a81bb2abc039805101ba17c44b186010b362ab206ec963155e1b4c53588cb10161ab42cd8aac81a32abc2f886010d59031e02880c70c562abc16e80730f95031e02880370246049414e80bb155a031c34584b8818f031c028819d0e0a1ed4039859d01262132063caad0b3a024c21480510b36258c039859d012605b431886728127014405d80cc806f00dc02880bb00e6033404286170b362ab201bc051003e0524028829d01762ab42cd80370756102404080d112322acc06e8aaf08be1a1454f803c806f00dc1a28ab2806f038c072803700e60144556859b0c2e2ad43b981ff05b2250406382a9012625ec07440dd80a202ec1d58919084e007c203819b0d8207fc14e827508a61742068c3451565024e55a8051003e07fc16c8aad053a066c06e8092818f2ad42e9814502f21692049c8a7178900de07280e3155a014455a8773003e0a740ff819b01ba01cc2cd861701760334225845708b200dc07280e3156a014400f829d03fe2ab40cd80dd01761b042938a4109fa024c36986cf155e08cc4648a950b6e10cc04182b312820342049c52704ae11342258ab50ee6024c06387da812729b44e584d701c22aca01bc037068a2aca01bc941026209ec03a85eb0be605141548005178a0fec08184c101fa00dc36b822b01261f5a0a2c67d02fe243c29c4131956a2ab42cd89110062168408182a90bf6243c0bf4103978a0fec26082e881d32ad430b8433181616941fb86430dd503960718aad00a22ad43b9801f053a07fc0cd80dd01761b042cd813101ca066c0e98ab281cb275c36480e5089603a42938a4109fa29b45188ab309ae0d1407040e993ae014400f829d03fe2ab40cd80dd0dee03f423840e58d922ab455a877303360b6412b894115d62fc44bd849f03aa06341fb8c710fc1038622984a314a612f436880fd05d6039439880e081c72ab40cd80e301d2074c55940e9956a01cc028859b0c2e066c05d80cd0576095c3b9844b088a29f45f8891109ae280c50085a114a621340dc86830e01038e1db8aad00a22ad43b980730b36185c0cd80bb019a10cc386852704ae031c2b283f914fa24442d0884d0c8619242d740dd955a077c071889a819b0b0c3e68482818f037455a409b84c214945574051955a01cc5548051156a2acc04d8025075621940ff852d067612c435584f905862fc43f28153010a186c5ca409b8cfa179c11b405180a203a45564051955201cc028867d0bce08da028c05114c2031c559833b004a01cc55686ab09f22e545f8814680a3031c55981ff0676009403980511c5e14b410b883508ae11644e3887518462ed40a282a90c0e2e945564051818e1a3c621807318b22aa44b8809b19ba0b8c0348ab31a2a0e4c4468633100a07fc012858f0676033402880e915590146028852d0a86085c7518e4110ea308c7228bb517ee23a41c881811a2a0e4c4468633100a18a418c8eb50c0e2e946fc84d11996) (ReplayFast.packedGroup 6 0x51c30c8963000206943fe87e30fc9011655b84b702ce1e2c105403b804a05f455b844b088a1a8455c81f5150a298444582c9110500c655b81ad0cc9008655a83df05950016010801f000a2ab40ee84bf033600f43d0839d05d22adc02286a5006200341598011067e30bc2d0804d14fe2a0c5428b510f6e1eac1b681930d962ae40ff844b09ae2acc2058479005a01dc51f8ab512c600ec0b986710602065437b8527112901360228031067e00440068005155a0084352819b097e07744578cf103da2e5429d8aaf15720b0c532808d08fe1b2c26b840b0de60dba022caad0336008425f87a1000a02cc02285ba806300c41998ab28063001402687ab16a22a1455c87b703fe2ab401086a500c2066c0028037067600c455c809311090186731819b007a12fc1ce8ea3156e0ba40ee8cf119de1b9400f881115de2e944b2844b0b6e135c20582b9023629e45598e4112c61a5c03b8ab510ea16cc03e8df91bca084c1be8bb101390136556819b004212fc3d0800501d22c54022c1f3002900ce26a8ab28063008414e8005006e02ec3ba8ab8804300845564023956a2904583402195660ccc010844b15dd0086559833309f222bc6788cef0dca2aa401081f10ae612c416186190c1a065412e8965155218344b180250fca318c53686d50df209442714021955e00146788cef0dca2acc4578021004600940ff8a19144a2e9c019402394d61b4c19984f903d207940128aa9077225942698145040a2ad45f1812f0191008653586d315660ccc27c88af0336009455c81ff095612c4518810b032100160188005155200942c980371525007634c82210a4e080427d400595660074002803110fe22bc3e3401d90ea00c2002caad03360a6c57e8333007a007c0188023003a01340028aad097e066c122833305362bf455b804514da00c40f28cf119de13dc01083830a2a01842938759157207fc27e888f00c62ab41ae82a7079d018e32f80d5019e018c2698ba480c7108c20b8a6d1612123c4038a6b155d01861c18943155a066c14d8afd156e12fc19980610ff621d40bf40618cbe0c0443a817e809b2f8c0268ab903fe02840818527039e29ac5574005955a12fc0cd824506660a6c57e8ab7008a00f41748a6d006233c467780610042284428a80c3155a066c1228a6d0666018425f803d07060dac17785bb00620a6c57e8ab714221fec6788cef00421454002804503fe00dc36082c303d62bbc09f80eb155a066c1228c6d0b7600c414d8afd156e1fec1998471007a29b42938a5109fa223c091808300ea1b9c043889300c6168412480e102e5048e5568cef036620b42e986a30dce092403140eb90ea05fa061cab912ee290443c87a91739018e0f0848080c32ab40cd829b15fa091401e801f0062078c5f1807b009a2ae4050810303fe149c27e805d01ee03ac39e85ba809b2adc4bb8a4102050116556803d00620a6c43f88af0836107c0f182cf00e6106c040801f06d628ac1e585bb01ee018c54b859280632ad45568cf119de0a6c0188aa900d22acc061803115660ccc0128aad156a21fc4578a6112ee0184018802512ee29845598aad10fe22bc02686ab008a1f92026cab500620134100802512ee2984556819b00d22acc19984bf053633c467787250e56008c00e8123057e2cec44582910d3a1b342938a3d163e15ac21f82f90ede1a8c1b44123956a00c40268201004a25dc530806915522ab414d887f0046007425882c31116258c30c869d0232149c2214061955e1b4c0918aad009a0804557874303362aa414d89a900c1048e15487db101213e44e740c3957207fc28984b10586042c5368a6b11fa2abc3dd85690186183428a410b955a00941998ab9014213e435582a303ca33c467784f710fe22bc01187e5059e04cc0f183c702161b4c37c8aaf0ae6030c0eb410b96e22e6c40689d9065a042c269838081932dc4598880d13b20cb2050c44b15dd018655785e9026621fc2fc8236806700944bb8a6103362aa414d86ab086a324406380330fc901365308069155a0a6c6788cef043618140f885690a2a01160f8819b15520a6c2b980c7096200ce161860c806300c40198ab9008a222c073404580b62ad2018c033157200c455a8081003e2ab414d830f156e0134293841b166e0114030404d9572222c2b74045966e03241f0403380622ad400f8aad053607fc091841a8063204400f8d150ca2002c55a8aad10fe22bc677888f0336016c01980e7061e3a8c01880370f7a144c44f83af07622acc1ef85bb036e13742bd86a90b521e4c03e84f3100a0df4138831909a20132018cab519de33c43958725155a0a6c040805b111e039c0508ab912ee007c011856f04e629843668527147a2dd42dd8695036a06dc022840900610116098843f041e106c1a580f700ba0112098cab901ce15bc51e89770d9a10fc35186310615028655c819b111e028c050856f16ea06dc25040e783fe039c55c405b8102007c556829b156e0bdc291815f1476230a018c19b01020a6c05d8aff075a0ea414987b1069a00c436d805b12c60e5208ec11d0b45048e55a8513010208241ea80c900c301840f140e7840207c407384f481db032410440e794ca2aba06fc88b1571037614e862b057a09ac49540db911615ba06ccab900d61af47518eb50df9035e1998ab281a7)) (q (ReplayFast.packedGroup 6 0x21ac55c4179889605e202dc05b0049063e01f86b2831b007c51d418b803e2a5a0c1c3b1007e1f4a0c0c1bf1565052600f81488033007c00c417f803e22c20bec21909a1028e0518ab316922ab20afc15f04c505e626b84a882e7268457f401f803e01a20b8c01f00d105ae0348d1518860f1405841618b1e00920afc541007e2062011c0231571036601f80d882b3299455c40f1807e03c2035c03f00d5055e01f816a813300fc04c4139807e04e2053c03f014d05564bb8ab8829f00fc3a8414b912e2ae20a3c8ad157104fe01f83a2827b0d9455c413b8a0a2ae2099c03f029504c61cf8ab8824718b455c410f88a22ae2086c03f1295042e01f852882072a1c55c40ff94162ae2076ca39157103ae01f8b2881d32bdc55c40db92a62ae206ac03f11f9033e4d28ab88197138455c40c997022ae2063c97f157103164c28ab881871d1455c40bd91022ae205cc977157102d64c08ab8814b00fc1b8409d930e2ae2049c287004901fe720868f1875018e04a84a480b3122c5398892807f2ab401f8ab30791013607683d4807f00fc012801f029100fe556803f155e07fc0cd829b00b200fc557806300fa2ab414d819b03fe00fc5578a650f7a222c03f81ff015a22a443b804c80ff1f44070807f12c617c44728a450682311a031cab50e22018a02ccaa9156601641168333018e1aac25888a909f21122037caaf0fa2258c2f88477122e0d044684029812a00a2036c41b055602e201fc03f0ae62ab201fc1ff007e009c0268877155900fe01f8963155218640d2888b00da00944bb8a61176a2ab40cd8c9115660b0c1998085023213e43648a308093009427c8bf112c62aa430c8119058614f4556403f8092115c22c85bb09e6139c01f807f03362ab201fc29d1002032c03e81ff0072120c03a806f058200fc54a4049813a024c55a806303fe012443b8aac8127222c4b180a50022024a052c29d03fe01f4607809d016a004c0d580a4816b02d400681ad014902d628981ff04f60f7c36e82390a05029603f8038813b009c0314093883602042898017160a008419c87d505e620341ed88e111a901fe0138ae7009901f600f806880c707fc55680630a7901b655986ab155901965fe8aa880c701340ff8aad0b92066c45180b3048a0db2026cab3009a0afc1628049156a144c13b827f03fe016400f841b00c62ab420d803d01fe1e4a02ccaaf0e8600943a08aad0d560de2026c049156a144c13b827d006e2a140ff863115660194554806912c608b444b888b0ede013403f8333155a062c141404d806e18c4542888b156a1dbc53088970a2607fc437822301fa013455a8ae31559013602683d100b2281a026c0370c622a14445876f15ee0ccc28981ff09e6276c036856b155e1d0c026406d806e222c54288970c62144c0ff88ef00da0c0417c85a7163e2874026406d95ba2ab2032c049150a222c01b8271156a09fc289801f010207fc14e82270c4609741188ab30dba0f4a024cab3066600dc440827704fa09fc5428455156e2904318896304e22a4c0248451155a12443f884bf007a0192029c28d146606ac2dd404992c62aa430c8053079a012402b4063960a043a026caaf029e093a01dcab511b6184201cc29d111100c631a86190b05006e5568001800200dc55c804d02fa2abc0cd80bb18361812000c037006213fc0008ab3009a103400d801f017a00dc03e8ab9150a00c42648aaf040216f4293805680630134000801f055612fc031840d007a0d8c559801b017a00dc55c8ab700620cdc03682010e862abc5e6803b177201d401c815904f501b60b382ab150a066c4358913110a2c3a000c04d0176013401b8ab900c601b455b800112ae1f3c0cd84b70f19000601b8ab900022ad42f6832b0b1101b601b809d006e2ae44bb804d0c5a0004204806d08321bbc049409d850e2ad2049c5ed00da04b42ba8587123901f644580371571000601b8ab9013a024c3a48001121e180424e4001809a00dc55c80930e720aac3a18aaf0e961d24100809d0f9a18c403180c3156a00044b3825b02c201d42be852700fa013401b8ab901261ce4155800112ce020c061816104021d0c557825b0afa149c27782d3156a1d2c04e87cd0c621dcc052890912021804486867509e21e7c0c181f90df501f655b80b5009a240449e8b630cde0cdc23185a11006055403e827a816b2554180858902ad00060618ab5009a00dc55c80930e720aac3a18aaf0e961d24100809d15661f3431889630b12180433a84f1097e103401e80010b5a01ec4a4813d0169030e049804d006e2ae44ab8ab70e721d0c5578201055610243a5809d15662a1403189630c0213c43cf8a290212149c05cc8870509024e01b8ab911162a140cd8ab30172024c01b804d03e2007c18784ff156d02e655a855314822adc329883e81270274318803715722abc0498a650d8e183c313409d813a2cec557409d806e2ae44458a8500c624941458ab7096e066c3c640938e862994333407d833e02e44884063868a2aca030cab9150a015e06d8ab8809b12fc19d804d0336128a026caa9009a189455984cf004a0a6c0cd8037004e2ae427f8b9f12ee29842ef860d00ae0432026cab3099e0cec012829b033600dc55c89771116181c02689a9018a039c04f8884809b00dc55c8a61004a25dc0cd829b1552) (ReplayFast.packedGroup 6 0x115c0c984d717e2200c22984d3000e116426a810d0b6e0acc01a80ab1c82345432882db001611147518e311cc6009c5d68c67063207742b887091516058c558886d1bf2172a013c003156a011c22b88030b6e0acc01a814912ba12fc14d80af147e04b401380831061009e0018ab500fa011c2db82b30292115c40180350536042422c805f0326135c26a80ab155e134c229812f0a260894403841300e2324c013802e813701f40a4803f02120ae40018ab5030629b4023845708b2017c2898079044a112c18d880f12ba04b42ba85850552026c09b87c90da608ec42e413780062ad403e81830292011c084851300f2115c22c805f044a2abc11984b0800f15b416b8006821b1a6c4468c59010e310a057cb91023502ae01f81490212011c22b845900be112c0018ab512ba12fc28987c90da629ac53a80670156213c1f840ab80fa23e42f780830eee098411240678e82203c205405f897e052410081f7040e2abc3a08803085a1f24369880f094605dc5594047808e081c101842d015d011e0018ab50a2602941d783b103420ccc559403f83fe000c55a8513021a0ec40018ab515660cbc2678333089a2792001c963026e00dc49e8875000629fc3cd8930800700dc43a893d0b02210c4208137156605240018047155218941e68639155a086c02f80ab006e2acc09b8875127a160442088430006011c5548625079a2ab40048827007e1e8c03340ab8e820de2033caa90c4a05243fd893d0af2176437487e1114a164202fcaa90c4a05243fd85770f322abc2bc85d9007e15d44528188808f00dc49e8ab3026e21d4556895d008e24c43d68213184608b2023c1ff026e00dc03e808110ea24f42c088271082144c0a487fb0f22019c07e811b0a0204b44508aaa8007011c02f80ab006e21d449e8581106e04dc5598125155a01f40fb841b066621d40a484bf055600f420f8c931846000c37a4125904a209c0a48aaf0e821b4c2bb8936815704dc20d803700fa020443a893d0b022094413851315660ccc07e8aad097e0aac01e8b33037a107c11087410155017e023803710ea24f42c08843106e210403e81370a262acc0a487fb155218941e6800900be04fc07e81250ff6274c4ca87f3033904960928037155218941e68875156605243fd893d15d2174c3f982d50f32176c526898f133a074455685c5047a086c0c385b2824b067437a8a4d024a2ab439488b3086212fc1098083055e07142208222827f00dc0048aa90c4a0f340238875127a16044138837108204dc0a487fb027e05442e989d3033904fe5548625104a210c4138837127a052424685db0f3205b408d870b0dea178c0964047806e21d449e8581108204dc5598333039a1c840d48aad12ba24c40a6817b155a084c25f803d008e0704371819f089604fa0bdc03710ea2ab449e813712ba24c42c08843104e21040a487fb155205443d1848c82f33904751815682a322942e689ac826f00dc49e887502921abc0bc863102f62aa409083eb001204244b185811262210441b8827108604dc0ce871d11b216bc2e681510fc21b8a0cec05f0dea1c9c391824a82f705ec556803d0c7d05ee01b800902f20524357893d10ea1c8439487250e5610cc2a485af14a210fc21d88370dea05ec2bf417992c600dc5568ab3127a21d42c08843104a08bc01b8875127a16044128841155a12fc5598149007a05e40ce81ef0dda203c17489fb057224c40e58a7f15061eb45ae8c7b0fb20c7430441798c622ab401b8ab310ea24f449880470426160441b8841079212fc19981490f9a10a42ce88990dea1f6c364831f0e3205e40c9422f9552048431283cd042604dc1164151955a00dc43a893d15660ccc2228aeb095a155c10d80090b02209c1e481490d5e1fec2d987e10d9e2cc40a889d1132e1f1440a422d806e21d449e8581106e210455983c9097e0ccc0a487cd0852167437a87db0d920c7c38c81930aae05e60bc82b90c121ae42d9422b928624f417d41d983ee0afc258404780fa11140ec8046845311340b140ab84de02aa113c65b0531079633681e4843f31cc3c0861d029d086e199885e808f084c02342178336185427c8a8e842b066c472421386860052107cde509d1072e1998a5d0395082e5ca814d002a16ea104c77f127620e40a7420588ee29d20fcc4b5106507be56481ee83eb144c33440c18d1e03020f1ce4103c507ce0b382ab16161e42021c335008502ae0558aae828304a40a08aca83d3020420d80f680b7016c55a41639d6a2adc751858f02c5079e4628c4b1c8a26ac2cc8c7301321e0442485cf029d0796722851e83c71da424b868f120907860008e6283bf38c4720854c83bb2abc695858a83af2abc695800518a6159c5d940ab8f9202aa026cab50f7a0f7c026827a83a700f412f8259100e2c242628362839f2ab4155815b1419072e2db80af802a0682054caad03362bf2038c34f156901361038071015201e4289804d015d04e6718813882c71de442c814e805300a41e8409f8686027a01fc445007e058a0e4c87d007e0f72010c011002e00820afc29d003e2a220a7c15f029e152a0e3c1710509016601e805881a71f4406941bf8fca009204bc01f012d06ee01f8646837302ec3c28ab8811f07c4047409183e202420cbc197156506de2428ab8836b00fc3c141918a1e)))) (q (q (ReplayFast.packedGroup 6 0x1d6c09c811f155a142c5718c04809b010c55a802f156600fc199844d099e063c1d889e4808700dc0178aa915262ab421a81d900a100d600186970d1e010c01b8e63004e37944628c4b11ea1a3455883bf00fe00d2021c0371cc6009c0018de5118a312c47a868d15623ad472081e6807f2aa401b8011002e115c0da8ab5013e2a4a017c02f086a2ab2017c03f15662ab452e802e808308040fb8604807f2ab405681ff0c6200f443b803b022e041c5598b49008603d42db403582920c8c751877f0b1e0722017c07d156a008420d804c804f000c6f28063005e009c01a8657007e3ad455986ab155900d60018de500fa34540448c4302d622443ab888d1009009e556807d1c5e144c718805d12c6000c0a481ff05360a8c0cd8ab306661aac25882c309f202845f8803500ba009c02c4035955225040a683b915de134c133896d008200d457c80d50b6e0f7c53680f900f2011c4a280bf155d00be556802f15662aa43478ab500ba000c57186e110b6011c0bf8aae805f1a3c55a8513004207fc556820d042a1f34347800300fa008455a805d0f7a019c3478ab500fa000c2898e531ca20b940fb802f1565019e5578067142e2acc2078ae30dc1019e01e82ab0d1e2ad42cb81e9008e050437040639566018c02e802700b22ab2013c0b3004d018e02e814900fa34545548c4302d62acc1998aad00c61f4453586d3079222344028c671aaa066c27c86ab15de02840a68b71061a2aec22b8269101629d4302406382d6310c03e8d15155e34ac16d85670a16223442b403f80c6058401f8ea3155a2ea4559406380c62acc059802680c7017402c8aac80bb18d43188b951559016603e829d03fe000c01e84bf00ba07fc43b8037007a258c43a803b00b2041c07980f50f2e2acc0e5893080b32e54066814900c607fc43b82c1056a00ec0cd803d0976016422681750216129c1b6841703b5016601d8c45111a07fc43b82c10b2e2e5401e80cd15660ccc5a483cf029a115c033879703d6076c1b9805880cf052401b896301222acc19984f901422fc40cd845319ba316443a829d000a01f425d8d1512621edc07784330b5e020c44c814305520b8c09a88e903ad018e55785f115660ccc35584f9014229ac369813517e205bc37f405d956a144c20d815f03d201742d68ab2807700dc43a819b03fe21dc03e8b95000612fc01e80cd053a258c0a48941152623b43d987b715de2e944af844b09ae075407d821717e22a3c0578007128a2acc154843300e601dc229803b0b5e0d8c2938083082e074c112405f956637e4107403f800600dc7318ab31bf2083c2618a8b0ef200fa023c67f01a500fe01b8e63029e1e3c5e08ab11c8221b2017c08105562b8c0314027816e16dc1998aef1559000e5598333004e258c0018aad053607fc0a4802f111e21d413c8ab50896115c22c818f0a7a22a40cd80d518da13e416180e114da2aa45f8831b023100be556802f004e00dc4b18003155a0a6c0ff814900fa028427c853d1152066c25580d5058603845f88a6d0d460c6c109811915521ef418b402f92ca00dc55a893d12c6000c556829b03fe052405084f90a7a22a40cd8bf1058603843518933041620dc554812107e5009e01b896300062ab414d81ff1aaa052403e8d151cc60034007801103322acc2458c6d192226a40708aa9188605840b582c318b2001c4a28971111a028427c84ab100a086447d8eb517e2319c5578d2b03ba06fc2b685670e2a15c46fc84ad178604ac0c08178801301f414e81ff181e03541198a3300a606ac22b80ea8007000c556400792c60692001c00315660ccc5774003800e00dc0018ab512ba12fc0a4803f0212002475a8e310896111422b84591d46017c01385b7085a064c01a84d717e201c404d86cf17362acc20f802f0106020455489470f82210c033402f80fa05242c78513044a09b408d873f155e096c55185a3006e01f4720842d100634547318ab31bf20f24017810d11ae1944402817d03ba319c023409b806e009c2db82b3000e0c9a038c037004e16dc159814908b210b422b81931006042402f807d00062ad409784450896001c4ae80090a26106c3cb8413155205a44208843107a2acc22984d300e2001c01b8003156a25743cb81691086106c5548149007e1164013842d08ae064c26b844b00121b3c5cd809b0106019a04dc03702921164013842d08ae064c0038003156a2acc269880308a601f44ae879702d2104c084805f025e144c112826d100e0492038c12d147e1d04351880712b608943b6808301fa123429f86d080cf123460385da804f052401b810908ae116402f807d00062ad409784450896001c4ae84bf0a26060c03c822515660ccc013879708260d6c0b48841107a09b4368812513b214bc40384cb08a613940d881af1371009e0a4810900062ad403e818308ae116402f851300f20894013826d02361cfc55782330961011e09585cb02ad009e0018ab5006e01f403c83b10a260f4417c82b9000e25740a4812d0f4a2aa41788a49055607d443886ea800f000c0238459000e0d441a986de800f001c27c8003156a01f40c18149008e112c01f810915660f24289807908ae116402f822517e2026c08a80270f9229d411d8066804f2abc11984b0800f2acc0a48003156a00fc01b800914fe01f409780470896) (q (ReplayFast.packedGroup 6 0x107c188849305c100360168ab28013001c009801703f605ca000c001001a01ac55b4001955a0004004834b00ed00260008053000e003c55a8201001200a45578ab300da149c0068061156d003e010800d00b22ada006c00702e22ab40b382ab096e016c0138021001e0034223801100422ab40b384b700b6009c17a805700b9003e557808b00520194048864b0322112c3b88045033600aa006c007039e001c02d8171004e00840088aad001a17dc13d87eb0a4e0172006c007001a003a008c007003a01d40078007003a024c01b89fb089605c40108aad00f6059c3fb8ab3096e00ec01e8011000e2ab40b8805b15660ccc04d82f516c60272008c5ad12c601a2007c00f0022230a01dc08313f62ab425b800100b6009c010893d0d460124039805511720c1a00ec0070042016c0138ab3012600dc4fd803b02e22ab403d81670556000400e825b045624c44b1409d955a000402d802700421972031c9bf000d016e02d8007156a2ab4291808102e207ca02dc03300422abc031805a80f7001c03d8bb903e608040c8409b800e17dc29b8075115609ea016c007035a00b204cc2130625000e001845c8127000c04e406f800601bc55c406180060182048c0030499023e00181b8803b000c00e408b80060562042c00302a901fe00181b680fb000c27a407980060ef203bc003027901ce001813080e3000c091406b800613fa034c003021d019e001897715710196001828a80c7000c331405d800628a202cc0030b25015e001810280ab000c07f4053800603b2028c00301d1013600187528093000c06d40478006033a020c00311a500fe00180ca8077000c06440398006031a01bc003018900d6001833c8067000c06f40318006030a014c0030929009e00180bc804b000c05c4023800602d2010c0030ef9002e00184fa8013000c48f4007800601a40b5800905b6001c55785670a1634ac68a8aad0ae633342998bb30536023c66e8c43155225c40028c5908fa1964559869711220c642b8806303c2002c75180211c6200944b280e31bf2313a005c00b096a148c5598aad129e066c0c6851a80432ab40018ab3066600942c98aa909f225940a28ab88017000c0048aaf03e2009405c8aa9156a024c5508ab300460ccc5568965117a0122004c003004a02e422e86d31566002459883b9155900260018aa90c32011c36987d112c6037c2f8845d004a1f6c045859f00160094554861913aa258c3e889d700120462005c4ed030a1d7c06540098ae62ab2003c00300d2345401280b918862aa40038c59001618644b1877d000a0084665838f10ae23a46958d2904ca0afc0f88cdd0da6011c0d388630222044c55986bf06661354004880d00aa1f6c09d870f01150086001800b0efa001c62c88bd11520804302400b999a0084556800718b201a468a8c43071e002c42b402180062ab40128593156a01a405c845d18862aa40a580df0c32258c02b86b101ae1dbc2938201199a0e3c0a388870536071c559400b967634a2004c003004a02e422e8333166201541bb400780d234546218aa912e2333416f40039bf2000c55983c91559000e01380031bca23140108037001221d43478e4100fa34540058c59072602c43148e630d3620143ab8aad199a12fc0148aa9188605840328ab312e2001c1cb834b0d2e047c02186870a32030475a8ab1077e026402681631c5e12a417f82a68053000c556803d00fa073c66e800b18b2333461884bf1a2a0e4c05886291bca1a6c402875700121a3c7208027000a18fc5c188e90722195c08f81970052008400480030102106c23d803b036500a671780351565008631881ff0c322aa431a85c91559002603e8ab50a26002431a86310c3200c4554864f053a020420d81bb01aa13ac0144009956a00cc01080091566002c020803f006601f455a851312c6000c556806d155e18141a08204801301040408513053a062c02980090586002c4b181490be2103c3698a6b046a1bfc3f485250fb6068c404865504f100265578009001a02dc01c403f86662aca019c063006e002c554800700ba01f455a8513007e010444381950ace345462c8393016218a40018de518862234402875702c238c40138e6300a2054c02c80330b85016666e8ab30ffe2b8c47486e10a160362028c05d00b2112c55a803f00a200dc03e8d15001631641c980b10c52000c6f28c431552223440287570082058471880270292398c6aa853d09f2319c1618bf101b202142b6406386662aca02ec059088a3a8c01f803700fa159c68a800b18b20e4c0588629000637946218aa912e2223440287571c62009c7318ccb05be142c32b88f503be2a2c0268ab1005e37e44624059956a010428980a5075e0ec455681a080a30104099403f806e01f468a800b18b20e4c058862900063794621888d100a1d5c7188ab51c82258c0138e63155e1f4420784770da629ac5598df901a21a5c19988c51aaa312c01f8c671c8a010c47a872f15620efc028844d031e133c1d889e480a305847188ab51c82009c0018de5006e398c75a80a700d603c2026c4450451010e32b811f03c500be7208226801700dc0178aa90c3201f468a800b000637943288c43111a20143ab8ab306661a5c0b080271cc6010c55a804d1d6a01ac75180510ae62ab2028caaf1a52011c42b8df9118a) (ReplayFast.packedGroup 4 0x4401e8aac8023001c0058003003e07c414e802500b22ad408e863c801f001c00581f1053a007c0fc8bcc801b002c003841b18be11a2005c00b155e1814018803300dd002e5568007000202b42e48ab303fa2abc0458033001a149c100800b03f60044556400d800e003455b8ab3000202b4072400d800e004c3478e41156600046aa8d29003e34540068af50d3e00140108cdd0ca21224633831909a200ac040807500e238bc12a8de500be1c24354804b002e1a5c060827b19960c1434488571726231c722804f077e003c0038ab3009600a42678ad5062a0b841aa80a305d9003e0078e6301460842015c00700260034019801f053a2abc045809504020102014c4cf011a113c2544013800e003414e801f156a020404a803300262adc07381fd03f62acc0088aac8027001c006829d156a020404b400d803a2acc0068ab70026005c5564021800e02b40d382c50a75005e557801700ce013200ec007053a02a200bc00103360262009cab3000e0d2449c8aac8023001c1098086801f3ad40ae821e801b001c006803d15590036003800f053a2ad420d8081015a03dc08081050252049c006833906fd00360068001110a22a4556400f800e2ad420d829d010202b409385bf001a000414681fb03fa2214216853b000e2ad420d8ab3078e))) (q (q (ReplayFast.packedGroup 3 0x33747518ab71c8234ac0028e6300a2293c54586350b2e332c20e83990d0e00bc55882090f0e0792009c0070022004c31a80bb00a1004e01980070016000400f81f1053a004c55b828d046a156c045863d00fa008c01c8917007e167c3054013800e002c00f808103e20a7434c82350016001c000829d002207c4146863501760142008c03300222ad400e8059156d00460008011097e2ab2008c013000e2acc20d8081069600440e78006802316ec179821d011e0042009c00b000e07b45564009800e002c14e801f03e209d405d8aff03860a340d685d1084e0024202400f800e0204031800e8023001c559800f156e) (ReplayFast.packedGroup 2 0x7c402c8079156e149c00c816505f5000e559800700660044001808f0036206c2cb8aac8007001c00586970066000400f81f1053a0ccc0078ab7000a00241c384af001a0214001863c800b001c0058de5011200046aa8013003e34542ad8c59072602c416d8c6703e200cc008896301ba1a6c0ee8043023e)) (q (ReplayFast.packedGroup 1 0x2acc0018333000207c400a84bf042a056c5c140038036258c0018ab50022009c495862f008e00d4003800b00062ad4008807f003e2acc01385470f2e) (ReplayFast.packedGroup 0 0x55680070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000000090008000000004000800004020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000000090008000000004000800004020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000000090008000000004000800004020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 86, 107, 122, 159, 172, 175, 206, 215, 219, 231, 234] 0x48008804000000090008000000004000800004020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

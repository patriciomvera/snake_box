import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xf21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x112a23)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c631461883)) (.fork (leaf 0xe619431843) (leaf 0x121892))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742a84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16228448889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10915f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1e9)) (.fork (leaf 0x11318f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b43584d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10613d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22844c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x72064)) (.fork (leaf 0x1ca2d452825) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1a433827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3284d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x107147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea1b432825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108177) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2581b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1111a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10a133) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544a855)) (.fork (leaf 0xda1942682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45288d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x6604c)) (.fork (leaf 0x16a2b452825) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x104147) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x105177) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d452895) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235462855)) (.fork (leaf 0xfa1b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10a13d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c678c7)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101bf)) (.fork (leaf 0x10218428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432825) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10615f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631461883)) (.fork (leaf 0xd619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10716d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10a131) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x101147) (leaf 0x10ea1b)) (.fork (leaf 0x1422744c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10314b) (leaf 0x15222414809)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xb614c2581b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xea1b432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3b4758e3)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459833) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239462865)) (.fork (leaf 0x14622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c678c7)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13623445883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d4598a5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10a177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0x1021842c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3785f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd219c32863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x105147) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14227448821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x106a0b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d639471863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102151) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8a1)) (.fork (leaf 0xce19431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x13623c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d459895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc21742d84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x11218f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f470881)) (.fork (leaf 0x15629c51883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1141bf)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1be36c6b8d3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e62668e2c889311246a445778892351a2b7c4491a8915ae2248d428ad311246a0446b88d634ea2b0c46b1a71157e2358d368abb11ac69a454f88d634ca23dc47b1a39151623d8d1a8a8711ec68c454188f6345a29fc47b1a2914f60058d0c8a6f127c65b4531893e32d2296c49f1965149e24f8cb08a3711b464a44918922321228bc4911905125624a8c76894f125463a446998ce129c2348c588a2b129c62a4509967218b2190cb37064105ae599816a81632cdc0584065966e0192024cb3300910c4e1898b488a0f10cc21044ef8d562c7c41f40bd817a0e5a270c1231675133671480011c55132668f87451a41131e0fe8b3e898b025c04844bf93ce27a41cd44af967a1e5c310836e895b2c6452a44a383ba1e5a036cb4506e201b41bc4497991a323c247c665168111ee68883d51a2511ae6978d31030b061459f44679a3e2e3469044659a963534230c1b7167d112669e83db1a7d044e67e8cfb170e3342085cce50216339a005c00b19ee339467382b30016126424f8cf70226329c65b8cc90016127c2368cf7022633e466e8cdf19a2331465a84ad19490ace65d8b831979044e6738ce5193a2de464f400b895e044c24f8cb9093232ac24b8c9b0922322c159846108ca119c235844900163f947f18c1a8017002c6144449889230da235c47b1881119e2358c4e88cb119c62f446188c231ba159c48f18f9044e24f849908da124424a8ccd199e32ec65e8cb7194e32a464e8c9f192e321463b811308d2119462b8c5918a6311c1598c448227319c6308c630226128a257c49f093211b46708ce319a212ac6648cb7195212b664a8c8d16ea323a255ccd119762dfc65e44a7894e310c1e78c44894f119462344a38dda2cea24fccad07b232ba24cc46d092e3262236c499093e11b4234846518d231ac6318c5718b2314c62382ad1889127e24a8c78893312446434497892e12542478c7a892f1244644449598e2000c639449198fe0f4c640448f88c211b4636446188ce118462e446788d6119c626446b88f611ac61f447b88f6123c7f18fe11831123e0058c2688f7112461a446d88c211a462d446188ce1184625446788d6119c61e446b88d611b47f08fdf182d11b60058c2488d71124619446988c21194624446188ce118461d446788ce11a47ef8fdd182911a60058c2288cf1124618446588c230e423284671fb63f6460844678016307a232c4491859118623084651fba3f6c609446580163082230cc2f08932cdc615400b96663072004c009178e002a220c009178a002a21fc0091786002a21ac0091782002a216c0091772002a003c0091746002a002c00516ca001a1edc00516c6001a1ecc00516c2001a001c00516be001a000c00116ba000a1eac00116b6000a1e9c00116b2000a1e7c00116ae000a1e4cb39166a2d421d4cb3716662d3a1cdcb3516722d321cbcb33166e2d2a1c7cb2b00150e1e593800a86db2c24005436b960e002a1b1cb0500150d86541800a86af2a04005433d94fa002a19dc9bf00150ce64de800a866f22e40034335916a001a199c8af000d0cc64568006865f22ac003432d9106000a192c88100050c7e43b800a862f21d4005431590e6002a188c87100150c063b4800685f71d9400342f98ec6001a17bc75d000d0bd6397800285e71cb400142f18d0e001a177c685000d0bb6341800685d319fc00342e78c96000a172c63d000d0b8e31d800685c318e400342df8c6e001a16ec635000d0b66319800685a3185400142cf8c26000a159c60b00050ab630480028557001c3038004850b001c302800484f3001c301800484ef001c2ff800484cb001c2fe800484a3000c2fd80008487000c2fc80008483000c2fb8000847b000c2fa80008477000c2f980008473000c2f88000846f17a400442358bce0022111c5e3001108862f0800883f716ec00441f78b7200220f9c5b5001107c62d9800883db16c400441d58abe00220dfc55d001106b62368008834f11ac004419788d200220cac4670011064e232800883230cf4002418f867600120c6c3390009062e19b800483130cd40024187866600120b8c331000905be197800482d30cb4002415985f600020abc2f90001055617b800082a70bd4000415185e600020a7c2e900110536173800882970b94004414985c6002208dc2e10011044616f8008821f065c002410d832a0012081c193000903c60c8800481bf063c00240c7831a0012062c18b0009030e0c480048183061c00240bf82b2000205ec157000102ee0a780008173052c00040b78292000205ac0c70009029606280048143030c002409d8182001204cc0bf0009023e05e8004811b02ec002408b81720012044c0b70009021e05a8004810b023c0004083811a0002040c08b000101f6044800080f7021c0004079810a000203bc083000101d6040800080e701f4002407180f60012037c079000901b603b800480d701d4002405d80e6001202bc0710009012e0378004806b01b4002402f80d60012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cf23d6c7a70b69177e45385de8f572cfc0bb820b040d11fe23f8396824b049459d477d8efa3192296c52d19dd18ce3198faa8f5318cc7d447a58a5a33c224bc497192108061008ca08f4729c452e47a1968a01040398372874f3a6c1d38e9c8f373bac4b68eec83132d141b8818906e51e662d18437084d1e4e00283a88f23383c1648e0c8f1b378c6e38dbe86eb0dd45a24781830613aa05ccb4506f22d9c1ba40b7817202dc263477f861e0f823bbc5b90af91ad61878b468c572d0c126876109d6022c36e406380c618ac59d447b9692146c302847a8ba723d42e988a909d1185e07485d1053908161028b3e8a7b05fc59f4531958a2afc5aa451b96922b2c5678b47061e12ca255c425175e107a24fc96912ca2d5224ccb49061613d425b447b956a243c5a3446d8ee21ddc1cd42c985922d0a235c23304620e5a233c3f512da2d1a224c7790ef60e6a085c3cf0c2d042627584e3030e22a4190400b88ce1dfc224846b092234b423d85310a36002c2368499093e343467d8d0f197612ac0848cbd19fa1ad46474109992a32a40858cbd197633f467d8c9d193e042436f8b3a821732dc6528cb5199633740858cf28a37146c662853d02263362298c53d022614c466e8cf50016343a3bfc4651aad119e6b58d690efe35642338d5a8eff124469485610aee15162328d54892315143bf852d19ea12442988cde8eff342c2968cef19ca339c6848cfd171233ea296c49119b63364255849588d23302248c4690a36331a234c52d0efe1e0424884950efa11a23c0c49719251dfe1008ca28efb1df459d8c610c56318a3becc6100c6318a3b6ce1b000e38723b5ce55000a395a3b4cb451cc60d4473244578ed22cec78d84571e391da678d89bb1e391d9e5a48f7d0a763dfa319c63316911d967e384411f9114de7e780091fa114c628d8ccb0a6e080424c8ca68a3714c43b284970a351d961008ca48ec7391c4548e488ec309145a1475f969211c42fe45d9967e083c02985d8840332740578c9e83fb33ec67e87270e460f22061cb3f03fa030c100475d87920f641d4475b8c3e1e5a3abc00106921d223aac8ed11ee189c3a883c911fa2d523a8c8fb0e811d3e5868a6b14ad1d2e5398a6514b51d2618282fc8e8f29745fc8a568e871f8c5a0474192020f22394c7290e751a46348861d0c2d1cfe0c280af04891a3e347869107350ec61d88b448e772314465842089ff3d8427f8f628e731f6c5a0473587660eac1d4472f9ba637544148b40849f093c5a1472d95de2774557472b8f222cf2394c43b16891b2e59d87050d961c9638883c88e4303a42298422831f2d141bc806d169212ec259818f01e20ea238fc16f07511c762d783a90e3700fc083471983020912386c8c311920e6a385c0d11675018e0318b3e8e032d2423a84b50dbb13d427b83a8867f035406c839683ef00140fd81f7067d1b2e59d870505d21c02363c93d168d1b165368b49061e0dc223ccb4908f212b229dc53b16891b0e0b286048d7f2d2427b8165096d1af65a484f702ca12e22f1c2cb033a178a35cc4ed1722139a0bdcb4302f6096c1234575968615ec2ba82448d6f374c12f8dd48d1b3b044988ec28d171ca43958b548d131e943d08b548d0f1e8c3d48b548c673e947d38633159a2d1a342c97d12ee0f22341c60b155d1a064f089df073519fe6c38d9c806700cc5a2467d935e263233dcaef124a229433cc96117aa256a093c127167519de4a28b4685eb2cfc1038b910bb10bce17a82f282532cec16581288ce73e4421a8f928ce32e74149466d96760b1409446698586183231cc8a715de18e2333cb3b0ccb0b4c094465382522cea326c9ad0bc1048e59d8b770245192e2118bb5083d02be057867b1675192675f8ed28c8b3c9c2168f288c873ec4321455b96760b2c09143298ab60ca230cc6191f75190e30c8fb887cb0f945a3464195d22b7c5aa463f908e1a4c36a42f9967a1e4417c878e8c7b1dd458d8a5c8c5b2bbc316463b8d1e193a31cc60b12ad18de44d895e87cb0f945d483e68c6b296c6078a5889f33d8427c8f628c673e942c78fa68c5b229c4ab46199f6a10fc7db4615924e12fa309c7c90f8e0e6a305c9270c1518465898b2c8c1f26a44af460d84520a42179c2f30f1d182e492839a840f081c59f460985e20bec1e4460795c22bac5aa4605896e2ea425c460392be30044ac46019ba6095c6ea45b78b6e2d1a057c0af168517fe1a38341072d17f65a484b3097603c427a83a88bf72cfc0c1854d098d0d2e1a9834a8bf3255c199895c8bef0f543dd87370e6117d60c184e28be71eec2f8cacb156117be5a18177049d17ae3cd87a10b6917a61ea87370ee21cc22f3c8a512ad178e14d8b9f052917864af8bf712b9177e577890f12ad17661008b3e8baf21244278b548ba723c45fa88f48b8f2b2c56783e08b8b278c4f2839a8b83173c11881bb052116fe4658a7711d916f61df8aef12ad16d64b385b48b7710ec21085b9878a0f1c1cb45b78b4a25042dac96b07910d2e1a583968b672d0c2cd85b1815a09122d7c12b025a0ea22d6c90d12220e6a2d5cb43049e2e4c12545a9815a2d0a2d2cb47127a0cd44a045a3877a0ee41cb459d869a141a1e1c3c307820e5a2cbc39f074a0ea22c8cfd71fcd13362668e348b1313347194585899a38c22c0c4cd1c5d) (ReplayFast.packedGroup 6 0x20be105820f0751207e5a2830f0a720dc23f9c5870af91dfe5a3858f16922d1c2d184330efd1e4616182a3033a0a722c7c58f16911df659e8041041e07a23b6c037037200c23b5c6a30a850d761ae835f072d0c4e1898b448ed33b1c77047679d8e3b6a3b2cea11d6d1d8e73b8e8a8ebb39dc74847598eda1da23a4cdd91bd91c7e6ec8df28ad315a46e146b59b5a370a348cdad1b91153e2a78d9c88b7116c6bc46739abe35e231dc45b1ae515e66af8d728a4f129c3c88ea2894f129c3b58e8c894f18ec25385270af238fa31dc7631cf1129e31984a70efa3812319c6310ece37ba318c6310eca376a318c5690e9237122b4c5690e3e36ba2b4c54f0d6a367a2a7c4c50ad23622262c45b0a9e35d2232c3d300260f0c262445b8a7e11946b040d5936e116a048c3d301aa025c11380908bbb0ecc47f890907561d722d3c9270cae0f4c3de86750c75118e53d863085b72c043ac406985b601a2026c46300990c9e2d383268147169c05143b78bba0eda131c5dd04c505b62ee816c88d311a43f9437988d233ac1bc86911a0514fe234853f0ce633b22c4c5890c65191632286328fdf16243f7481b8c8a1fba40ccf5d1edd205e7af8f6c902b3d747b648139e7a3d3a408cf3d1e99203e785856e901b3ba477e480b9dce3bf2404cee91df5201e7738efa900b3afc76a48039d2e3ab2400ce991d591ffe74c8eae8ffb157c74144cd9bf213323fdcdfb09991fe66e88de68fef36946dc400b801636523fac00b1b251fce675853e88d31fcc2348cc28fe732fc66b45379f7e14da2bbcfbd0a6d15867df8fc28a8b3ef47e140d381a635f224bc0d31af5002e069800b1afd124624b8d6281a71fcc2a285770ac2034c2488d2a8fe7125c6b347f1892e359229bcfc10a6d18667d986188c673e8c31947ef9f4218ca3d4cf9f0f511fb67ce87a88b133dec2c446459ef216222c2cf750b0916067b985808adf3c642b7456b9e2e15aa22bcf150c8a115c79046458c8a3cb23c8ce890ed71d8c73a455f9c8a157a2aece430ab9150672085408ed338f429347638af21da43b58e3b0ec6392a3b5c76b1cb11da63b48e66899b382c26645179c12145a28ace070a291db670184a68af31df42bc876d1c021e44708476d8eda387a3becdeb0ecf375c3b2cdc10e9336ac38fcd9b0d6b36142b4cd710a9f11946ae453f9a020de2232c69108ca15a42a78d2319fe14fa232c4651a9d1a466748673997e334a100cc530401164662882008a6f164429b87651f9914de29b8fd48b23164433987651f9519ce29b8fd28b1316247c787671f0916263398f988b0b16147c687671f0516163398f968b0316047c587671f0116063398f948adf15bc22b8f248adf1914798456b8ad6115c791456b8c8a3cba2afc55f0ad61d8c729456b8ed639822afc7691cdd15762ae855f0ec639422afc76b1cbd15763b48e6c8a8315042ae87631c9d15763b58e5c8a831da473545278a4e15043b18e4c8a831dac72d45278ed239a2266c4cd0a4e1e4470c45278eda389a28bc5890a2e1e4470b45178eda389228ac5850a2a1e4470a45158eda388a253c581094e1e4470944a78eda388224bc4970ade034c693855e892f11946a9437986f215ac2ae85411a490de62328d508403149c10084970a2e129c28a877c85fb00045a2837900da1c7c17e465588da1c341cd86290d2118fe00088cb0e922d1201dc037007200ec31f464f87a61954327444188822c3459444bb96922b3c56586b50975056e1ea847702c2056a3f5c3d3019602b404847e996862bd438c47e7879e1a42361cb4909ee1b0a3f2c001060a11d417e470b935226dc4da870b084d18461ea81af02fe056a004c0090c211f8e5778af50bea2d0a26eca6514e2296a122cb4309b2137412247e1859221a23efc6d5179e1b6a149c29317320a5a3edcb410fca2f443f1419987b613dc0bc820b02ca0662179c2f31679048e09181268c0b18145a440c987b203223ecc7e116811f4e3ef8b408f9b1f945a047c7800e21e23cbc79716790f861f08b468f8b0004442443f887e2c2a2f2c4410bc91f0e49f8b46816302bc05847c180020bf23dfc941168d191e0018646896712cc5a4446f87aa056a1efc3df168d0f8e1f18b4687d30fa45a3442d885a11ba1f3c3e7168d1e961e9809086e30dc45a24031879e00c2101c203167d0dbe1b78b448ac712ec5a444b189622d2225bc4b7169112d625a8b48897312e45a44435886a158a0ffc1ff167d079e0f38b3c80ff000c03f41e383c62cf20f4c1e9167907ae0f58b3c8ea7061459c87528e630f54398424984922d0a125c24b1685091e1238b4285d7001c175424d849a2d0a3cac37916890dde1bb8b4486e70dcc5a2478f8f2a2cf2384c78f16791c1e2208b288e0b002459647038fba2d02090c1211675047e08f8b3a8bdb1c1c59d454387a6193a296c709167514063818b3a89f71c1459d4495801217b2159c4fb0a022d4a022c0451689034e2a180d31a0a044c67d8cfd1a0e1c5c59d8ce719d6335424a8cbb01d632f2069c7a50a5a339c67282b30a5a33943d280d3092a335c65f85270402125c28b84a70efa14546288b6918a50ace6688cd505661252069ccbb01a632f23d9ceeb0d0a3bb23d8cb410cc62b2c3a287dc83cb079459e40e381ce038c1cb47af908a198c36b463f8c7e))) (q (q (ReplayFast.packedGroup 6 0x2aea509c9ff168528462708089023d059e0b38b48941f3a1c7538e730ec5283621b83bf11111a9635288749417168448f8ab4845708ac5a147258e1e1c92504c5c7061e2d22503cb45061e14a41b84a05968a0c243ca49bd825e04c45a949bb82ea11ba4c3c1910751228e7a88815103618642c88f591ed216143f68643163a26ea448c5a31145203e1ed83c88cef2d1c565898689932d1c33b87c2892313246b78b3f167a356c10984911aee362a2c8c591112119162c886448fe326f440745818b22160222bc9bd08ad1d6626487f08c6322cc3ac454191661502100c4c9040218c46f9455d916615723fec8b30ff9125e264849694071324248445b8402132422d40d38992034a253c4c9116608042534569899208042b445278402132445985271d6d18ee10084c90c7518ce26482010c65224e10084c90c6237b22a7c4c90402153a262c4c90402131229fc4c9040214fa089c4c90402044a3fbc00b0fed206e2c8881a8b1316442c447ef8b221fba2c2c5910b09204e44988129023224c408456b937a15aa2b7c9bd1e1a15ba2e4c8931e7115264498f3a85af167c2a4845505ae172424a4a018d321a7425f49ff830211ba289c5130a7618d24fecb4907521b7418684b493f706bc0d9839693f32d241d486dd061612d24fbc183049906f614c8b85053506ee0dd81bd072d27d63dc8b43058627145c2829893e71e346d38db09237209c41283c89233246448d839a93e32cec068812493df3a6c2ee8e9c8d8f265436349ed968a00dc43049e5968a0e9401f837693c7176c58d829293c30d241a7839693b72d1c21b83e48e2f33f438b8cfa93b332ec34b8cbc93af17542ce49d5836a274e161829885d325ac174895c93a32cf430e884d0e11273e16280cf052d273610084c91ade153a4e5c3a107462d4a4e4c9a91319188e311861b0215271e59f82c3030608124e2c7b9168608ac161829a938739c473d49c18c321fb432189ba9363112452a47f5936e26a4325400b89921fd44e08d6d137e26c400549c1892e002a4dfc2131ab1224e79989eb1e6913265a48d1f1a42224c2648b409127059c59e459191262cfa100c9bf040218842c849bf967a2d142c88047040126f678884471e1d26ee7e285369363124406941ab8356152e2a585249357037445145598ab2153452c4059843a016417a49a7836a06dc52b41eb841607aa2f1c0cf0bc5268e2ac854d14bd268602d89af1675267e35286a907350cc619b833112b1265e59e839b08da1cdc172498f891e198c1f3498b8e261c545aa4987968e0c4c363c6630d8d19de5e786769307123c33183e48d972cec1e486270d9501460198051006125fe2a6852492f314ec5a449758a7214ec59e846d0c69212e389884b0db525c6183894e92df2cfc02f8b3f0aae060c0d984c692c721544268295033a2cf217dc70305f61f62440cb41109a22024a7c31d0f81111e4a784471689253e4cf8b46929b00e4018494983220fec1d4457d8afe15f24a3c59516a525162cd857c915f02b404840938152024a456c2c3115d0026575800885db255c456896105da0f224a1c0af0ec125065a08825117924fe1a7834911f124f61d9836e92773d547b249379b0208746c147d39ade15e2234c53508d11796187836e88d316342f2437996821f4c5ee87d8822711a40898378925739ec747479f9b021e7c6c142139b02084c6c145e18b6a19e42f0889f0cde0f22491c675073524762d0859b117d245e2738bab09d50aa65a08b3d055222f439e83010f1d241e4b5866f12b924167a28f54801329e4004490196821cf4424874289e3156459f4255848e13ac27986dd09e209545a9435b86b60d541cb48f9844a089c1cb40c981560322478c8f117e623ca473c737073523967618eca91a7014c0ff48919ea213e440a8f591ed22242465c307072d223e279888e918f258417689569183374c4128dd48e670a9c1508b528e631ccc39848bf956a303c55948bd96820aa415187430e7a2cf245cc8b9167522ee1668555092922e6165811e916f3b8c77b409381261e9245acef71e0d22ce71b83131c7122c616588af836a0a42235c0dd087610841a7834908d522b644d8961066e23da455c2c50c19228e21b842085cb1c24172878e913329945358b54912f3d247ac8f68912b229c53b88f688cf119c1d448939f0e15647c448919036161430c87ed0a8a190c2bb488f89e22d4a2f1c2a30bc522361668b5291170d6c1aa846a911310945d88420910b36c46e348838cb6150a440c73d0e0521fe44d83c890fb13c42a384ea90f716d41e4889b12c121e632b854290ef0a445cb82968bdb2cec387866f0bd921d633a854290e7198c42686d2856f0a8415b829690e32cec07482cb0249163e56e858f168d0bbe38182ef0e8521b6483890316a9036e06b80db072d1d063a08825104e21b23a0c821104e20a4412874116a921b648283c890d7279c25f8449021521a6114879090b3161c42c476f8ee61dbc1cd486788ee11d41cb486582fe11ba430c373174e0dda42fc8430eea20fa42ec58f0b0e2ad23c8c0dd0f2121662c78ab088ff0d3406d876c88fb11f423f42bd857a0b545a9485786061f020f5c16503d5214e5a28039103d214618387c0907b0c141cb8161090608b441dc17d08dd20e6246848b072d078e0f18b9503c9) (ReplayFast.packedGroup 6 0x24a448f890f1496109a4ecc0eb1676339438b84c48a7f14fc075ccbb197a27640758b3a961336cc6e38b0896bb2a4474948978be6225a29fc53f02261c5c6734b5b88522e142134b59907218425abc44b0862108a35bc313061e1ada02ec05d00e20dd25a8c057005e0dd221cc42f08712d3e74d87351d392d3628a8ddd1be12d2e74d84ff1d392ce608183a896672ccc5574b379692059427b84b08d6f1adc5a34b3582c212ca04ec3e1013a0fa2579c18102b5145657985148c632bcc318451795e6145a3fdcaf30ff5133657984cc894f2bcc253452795e6149a599cbeb157126be34a89ae96632d2443386dd0c092cbe2228b4688fb11f4596c5290a492cae45488f695b32d043318ad896530b0c14840e781ce016c01845cf8b9e22b2040c07b01021d82593c063098d2c96565890f156517c648a85f091732cec03088b896472c7c48f8aae963b1a4c422883e93ab246c5a048ad93aa2df445647a79b021e9c6c148c191822d02585ce9b12123a72584cddf1b4e1ad20b3c16716812c1e483887a8cbf197c5a34b05800a0f22078c0f10ac5197e32f85b6960713c453b85f4960306dc3344a6f815629ba327c66b0c9d2bfe3dd87bd0735143e278850f14b92bf62ab85f495f724a45574af99492161c55b453b8a762d2257acb3f058606d42fd4af39bfe1ab46fe40d381a635bc6bb4af196821ee4565866302ce211438145659492159455b4aed914218a41cd417182d205c41f34ae78322062c1f347c186321f02517c30506e11a9e454831d11d917d62cd85f488cb28bc23246a38d461a9c1cd4ae5842208345a946598cb2150a571c95717fa25624c4c989028a108256fc9b7136a107c0748b3a95bb004c00788390b3606042734a5f94be2f9452a4adb968a10cc187806c95b32d04565884d0f762a5256bc03500de07fa56acf6914ff3b8c7ac8ef70be628aa3dfc0dd054619c63388294887b1efc21e8b4489130d0c24449cf8d2620fa4c3c9250bcd204e409810a913f16d41e4889f12c11f9e11e87e6887310e45a94489886610a2243c487091228a23f3c46d0fcd22ce30e86da9027011c5a247f98ff2372c6df48118452273a2c7c62911e1095612a8b428adf29fc5a444a59596163c28d84bb169203c425283df014a261a2a4c56f0a9115062b788108a2b14542a04497892e363a069c0d31b2115262a488128abf15247a5455d8aba22cc2af8e8495a715747404a918aba39fa2b5cf090ad528a60768a9089471884251469781d61a5c59d48558b422d0a357c0eb0d5e2cea356c85516810d4607586ad16750906120835092eb09444f3870d06261f12064c02101910aa615182a892e314a44ba477f95961dfa352c90b0cb61a921aac355077225c2505ca49145126ce2cd8a0a92c72d0c2d089f683d707ac59e4921908a258a235cb9f08d521a629485390a762cf43ba8746901f1744434476b8f6e196c3b5476d86a61db23c0c59b0f01119600684648783122c1e0450592421a9227fc8ff0e6a242440744699ec23d8c27f8504836312240d8400993660022221c44308d121864308b44906f08ac23088370521027e2478b33013d19ce3ac8672824b2cec055812495072a0c5a14ad1858a2d0a567c8cf119a0e6a566caef15712b264db89b513522cec0748424958f14d42998b5295832b2c55a4abd8f722ac254ec0e10f492a5e0778420952b1cdc38145f39e0e15aa135c9e90be509a6134826b08412a4e02f8030952303bc1cb4a8f8c420dc2545c0dd020d2a165a182c302fa093a1d1c3a30f292a0e16285aa8e0f2b5c3834a81969211a45a9888f0a66158a53fc4b50ac6059c29d870894fb08a44a244818902120c1cb4a7b88a610aa538c0ed0f49039607080e5072d049e59d812516da049a3f8c7f11021298e7398e7a94b7296c5318b5294d329a43cd8b4694df2cec0928b6f0ca5172677984578b923c0c22b46879b021a1c6c14a6d9b02087c6c1455b967601842ad46d98dae2f2436c47ad9b02360c3cf87ac94d33bac1fd8eec94cf33f467d81330e2e2cea45acee3116a15aa531ce9b07623a7252dce9d1d360ebc5a24a539d362ecc74e46b3967e06d435949af935e29464ca898c949f229c2df4a4b88662d1a524c58f1681291e59d82c50249220e0d281a9072d0d462d68882828b0d445a24141911e05040a286dc948706341d44a419b8e377244bc5850a92225a363c20f03dd1ade56586c68c031adc3008b52819316bc0644a3d89c6061c27543c18782253e1818341129d0ace01b8a3c831300dc1b8412f825e04c415985ae81f703dc07d81890b5d28fe14c8b7d052128f61cb833f006128e630e810a8a0b14145a94a319ba6246c6ea4a15967a0a8c0f34373968a0dd45d283728e8b171450a416782ce1d1459e4a2f819603341cb4a29959628a23d0c1890f420ea2516cef71ed23c1c7ac856b145715247a446b38aa2131a32fc65f07911ac635986b10735048608f8b7b024121960578956836306c44324163968205840b18b3d10861c0a1f1cb4707d22dcc1f14a29968e28a41878b4894532d1c22283e880ab01540914a278f722b2c55d4a1994322cfa512c16302c22cf45a088430f72288e5658702943b2d145a4830f031d286e45287c484932d0c1268b770491080e59f820316da081250cc053142f0b4c2634a1595de)) (q (ReplayFast.packedGroup 6 0x36345e64b7f96fe2d122b7cb8b0add2b4648a8ba293eb1ee4568418983122d123f3c2390fcd090611c824092eb090c4ba40c9803e03224d0c22b13e9120e23881a10a5625fa157c6ad055d00a62418c04804f009c4db80291342192a287c53b0a1d128e0b384a286ab11d41aa406580c60192190c8a9064105ae0b3816a832302d40c84631989618c244bcee3112d30a66148b4893e32cec4de89f080ab2cec096805498b30eec21b8888912b23c444a8063136e047a62bcb51033f0d3c0cf4c55845a08bc4f04bb5926a3b0249ec0411279224e4498630833f067c5da436786ce3d82629cb21118a29525a8c3c716a131463b0808b04992d462dc848118092c266ee871e90df36fc584405d96a2017409145159dae3b7a100c2010a29118e231886e97eb229c5fa4403883a100a627c69b0d3e0e6a626c4370b4622225f0cdd31baa1cbc5f046918cfe1a42390c3430e41312e6d3889295872c345618ab898932bfc5924c478ba2311a5e9c9950d2a2f4a623c22916c909f613e82890ec112462488bcc97a33a9c5e84c45897e30da2c8ca2b0b21310e4f58473186d310641782f4844308840f8c1f116a530fe59f8d6f0426129a61ec433084d30ee6738112983f27844a64bab967a2d1429c82a3183e2eac4f04c23900e3b8c61147a999fa04e467d46438b12160430c87a90ac2190c29b4b8b9692158c5c584b498730b2c14e4b8983362e2209ec0430a7210ec4f0837a827733ec09d813c986f2c6c55e4c358bb617445658ab09867374c3a08dd49863374c6ea89b984b626e2602c19b180930be169811e985b374c6ea8a3104ba096c3c94c2b808e1b4a284c0630a110a7e14f829c985312dc5de84b0970f12043ab4a539d363a745858b86943f287c4c542e385c61b4a23ecb3d054611f2507cbd114a6283a613ce8f0a1511f659e804308f9050e0a18140984b0f6c1d44c239dee1fc42f98a2b114530866fa8516983f2d140218bfa983b01cc5214c1b9b162f320d2c1a515e530660a28bfa8a173a945e8436995961ef455843678a163d8a0f4cb3d1d3627bc1b38369041607a260bc67f1b65305633f86b4982716045bcc7a90c851d965bc87648e931d243188c118ec62d2c3b24c0d9d4a2f4476546418c822aea0fec00503f930266f88514980f19fc6d98dc696d7334459d8ce50e2e15a209ec13d16a518ce3198b448807100c1b846338f2a2dac1bb450d8c6618c2285c50b0a1a0ea23b6c6d71029033602d80cd0ed91a8e351839b0c52042a602c22d1711300e4218b4097ff0e6c3b5c6750ed5289e4ee8b1b15de289a5fec7630ec92fee5a2843b06e117c658c85f08243048459d4abd95962af25fbc4230c9610f25fac70d17892fc66e98b8f1ba92fbe0b382e495a308ac568829097db3a6c4368e9c97d3187c38887de97cb0f3c32a40f381e60dc2583c9b5160d2f8e0578ae29393158c25b8a491391227644e88ff11dd2f864108b54915703a445546d7900e1fc2171c2e30dad10be226842f08452f7e2da895e97b3111c4ca842097af111c4ca842293732e3c1d4470593721c12365c90b0d952f562d0859b15712f4e5678bcb935a26321ecc3d907912ee65658b4097472c6446289ae97432ee436b457d803e13fa027c5930af900ce019804e91e723cc5e588f695bf26a456f4b8791fe0f223f6cb4508722d4c3ca8195085510a63f68642837f2d140df84390f2906fe0df8428939b06fc4e6442988722d4c0ca8428939b10e45a98195084515fe2bf858316a5228e5d188a281d72e1c07589cc8b232e8c2c8476597421d92100c0eb170e0802402cba1100919265d0864888b703ac22d456981d62e1c2b4463b81d618ea319c0eb170e18ca449c0eb170e224a2a7c0eb170e153a262c0eb0989044e07581128cff2e1c33f47f7970e1fda005cb87001636946dd461997461862321cba30c852f465d08eba979f2e1c6d14bcd970e36825e4cba11d792f1e05582468d9723143654bc5936a18a4476404f809e00c21ffc3ff06e12e362d28b8c970310845c084288c1316943044bc388a603a420f4bc184ae091a5dfc663108a2d1434987250db61ebc0238bb9888e0dc25dbc16108dd2ed601c80e69393059c38149c182ce1ce20b9c17308dd1b2e4ca8b210d4227222f6cb210d4220fa293cb3b0d2626d42f686ca894f2e1c5d080eb094e1d945d285268fdf2e8c3f789c0976727ac4bf479191f21e425d8c4f10a9a12b25d7c53b06dd1c7e38f851497572cf40218b3d02c211f629c81e48323064408783a882eb0d2c23e4035806a01bc17a40a5814a01c4521415d82ea05742374ba9968a14e41b74ba594a63a1a5d1cfad10aa3eba5d0ceb117423ac44898eb297432d1c1df8eb28f1b37343c64b9f96761b74508844d08aa223a5cbcb1b13ba2ada5c8c587149221646068ab4971f09745a146098faa1ebc36982e30c11239e30e88e6971b1c0c30487d89713058441d4b879b2e08ac6cc49f39b7e372c4f94b8381ba10ec2104b7f861e1204012837096fb176c2e88ab8912f3bdc44b4b7b94563d620c4c44503112dbe2228b6e96f31d8c5bbc7490c61011e310804716792dd6152844296e70c3c3ca4b6f807e0dea5b6c30f09612da66e9825b1ba92d9e06e819d054627125b2c2c501d221da5b1c5d511592d8622980d108452d7e38688f09497) (ReplayFast.packedGroup 6 0x2b365778acd17d62aba602c50b180a23fc74d4d0d8d5a0a8c17c4d0b88ae317662e8ef49a1323e44564cef96920ea436e8cee85c72d1c3508995108a198c17187ae84130b4c0308208804f018c01388ec9a0f2d141a68ada9a0b1b6c681c0471689340648c8abc99ab182c3964cad834225fa5cdc43d06260dc2310cb4704ca09e42da890f0f85125e21983e88797125c6c080d31406356c6ac8b9b1b050c1e5a389130795012659e8621009105560aa83068c131f5c3044a7b868629ea100c54f04012f4e4858bd299571124656454f8a9e32aa63fc01118fd33062a78cc08b8b090c2e24bf584722fd265cccb9167532ce6598b3e8cbf0a1432f4a27921e289a558cab718022ac21a0c34119a9047e164811e8a03140459d476b92221daa3fdc00f0ff5119e2338eea90a72d1421988528d0708f41288aef0d0533fe00e80190315007e011801f031533e659f819d138d2e361648760925b24b443c4b6d94922b2c28d8b4717762db2335c98b0db5055e29d8c0a82a305440ab84e28b232d247a085908c8313c40ff40bd8a621902016c157005a02f2328c6510cd50b8e1718b8c83c7078c59e4cf78a5201b22d0c543168602bc16185a10ec1050e0a18b4699eb0f6c3d94b39840a335c59c4cf395de25825c9c6ad108e0a5a243c487168913b62768b9309d1021e04c8087048d33c605a808d048d33be1868b8a99db0ca419044679dda29a42334ceb913623bc47f879499d323e414c4ce396761c941e4866f0a5926ae2ea89aa88bb0354193845c890f247c7b8834d121e2d1c4948b490a52275c2438b3e99c32cf44238a8f0e110bae06382ea99bf2d24247809b0bb31b744e44487836a1754243897e82870c0c1f04141967e0b2c2ec413f8282050c09f86dc86b3275c5a241ab88e217541ac81aa99bb2b9c0b884e899b72d1c21b809707c10876107821c99b30b1447c829097eb29dc5fa4307860e054417e4ccb93ba332a66bc2050096131a605cc0b14b12e565ca81fe8563027460e83e881470abc05182b096e72d142948b7299ab0c743f2433793d61d5c5a4433386660cdc4774cd386362bf2667cee5101a1fc440a881b0a6e10a42c28f691eb228ac2f98ccd8a2a3be2665cb1914ee231452f4cc98fbe1b6c36a848f088e0f82663c77d075125ee4b9897b16a9316606e8c58940b05bc5024cc58f363b0a64bcc9707510bfe17f87c099872d241d4830b0bf933066558c08997f21943294cbd9dea115a65dcb4305a6258a65cc2d314dd288e5118b40996f018c4764cb5994e0ea2659c20b02ee081259acb35169130ae5a283e106e2123c6154cb1813a063a064cb8f0191302e6058a56995f1ab415186d298ff27ec549441f8eb22cfc6b78d7718fd0fae18783ea80f701ec03e841e995b1c343514cab8a7e1d646bb8c1b10dd1be62c286f899532cfc1028a3d105d22e659d845301d222e2617c6610fb1224e6df8892926f2cec0568c2e8fdf11542268ae48df32c6c3f7466b8cd6150a0c5cd811b062cfc49b818a823f02bc37c811e994f03040638202940f2d142198a0686e7165c1b94ca59632247c3964ca384562ca45a1421d843a1caa650ca2911f22ca264fc8a7136a23b264ec8670d71326e2e185cb16a532661dd8afa887f0b1447c8876858314c421f413596761b744478053058204d427041ab8a5606aa64bc6dd063613b264ac07303fd324e2238b809797242c5e54c9186fa02e2647c8a90be903c607884b299070b246414c8d95622ae411589628b5316a43b04c8b8c262ac2644c31d0fc5321e3248806828f051c2164a7b887616e453d439d86360e7c1ce488d81b6108215cc2b911192f6e399829c8a0314b45ed8500990b223c27449cf908e273a5ffc1b50baa14920c5c217075105a60c581688b630b4c2d8416982d21392560c7b9158129865328a60952b094c4e5493b9ea213e449d443f887e2d523dac7b5152904362d68bfe818b03140868202990706142634c8196860b4c63c4c7f8fa631f64df8c1a98f7114421146238c460e6a63ccb430b3631de0c1876093ef2d0c2cd89f69483290460447d38ce61f4c5d145c58b8a286a63ac8a912ad29be59d812b14dd1d360bc84f7122d1cc63a6873098e72cec095812498e310ec4f0870a9557377428b419983320ea2553caab154e2952637cea9100920de07482cb106d316e21d8b80886310c422684248ac3168c62d45378ac214da4adc95d17e6256a436c86d168104ee09d8cfc98db36fc100467d8d5619f2635cef30ad5318e0678c6298d328a43344a7b81a229ea61ccad31d251fae77a856a845f08bc3f5486d8cc6211417d41f199fa1a2c67d4197832e07c22bbc00710d915162a285768cff19fc35a876481cb039461c4c67868629ea632c1ad16a5318e151819d18713186089857898bf3aa45e64c5d9dae1d9a62dc4331701312e05687a487bb0f7453849d3833a274a602c50b17a22c2c3b18a3116ed2f267728ef68c873d9432145b3845e16ca5e3c44d16a52d665c78bc716851f464b5895e8b672d0c16985b28cbf09e4132865e8c132d1c3e886088ff708c40098b5888cb004c00a84648abb1fec2ae44cd899a15723fec7fb0ff9186626687fc8ac318642b045458c321512402cbc910092f3e5e48ed0979b2f247674497892e2f3a069c0d3179d145e6fb85169747)))) (q (q (ReplayFast.packedGroup 6 0x2d141878bbd16fe020c03b83e0882725ec776400581da001407788668803162c15843f78e1a3442171c16509610a2e3ba89ce850f13c452f427b96822d1c48a8acb05c507965b487931461001600280e9167500ae3cb86c90f9900165a2800500560514145828704f603b42098401069a278458d81e5163634443ba8b3f167a05fc5db41e586ee0fdc59e8847168606044ff8b410f721ec459f8b47061e12cc1ea89e703ca1952259c86914be13c466b850310aa159404e8cc287ef2edc0bf8b3e800b00140748b3a86ff14a42a5437782be26ea0feca670f3e07f40c543518a5225fa192c8990c79055e5a2830f0f2a2dcc0ab42738a7614a452e404780d60dda002c0471186232400283d50736169c5a04005864a2d1c58d80dd000a011c46488c30c2603cc4da827306a20a2c5a28b3f06fe10cc0778bf9061e168c51488511152050c04e848f06ea21a43ca86e305fa1c3c0f584ff0eea23bc373883e86eb27a425f860b10e903ce1b68b410b4e12fa023c0470f722d02023c351050e0c9406e827b000a2cfc0f280f301de2c6c1ba8b4716360db45a2830f086621a41b880470f2a2b6c41583f70b4632644b187e90116063a1fbc9b5168e10cc1f48cc9013a0634388870f0dce309427f887f11e90dd61ba8b1d16810dfe4228b4086eb0a1c3ba8449167a00043da8a2886db29242c38ab081e70c945a380ef168a10cc4f489e701e6169c5a041e58b4e2d02079cb451956195459e8047103d00965a284450086207a002cb41000a2c6c1928b47051e0a2c143827b06a21ee44228b3f004a2d1418781e501ba10cc1ba877516860dfc1928b47168a10cc145828f167e079418788450f722c6c143827b0cae03cc5c4883b02fa059c38489d119c2011c25f850f093a218405b861706d90dfe68286e30cb221821bac325167e0a1c59e87b501e50db61bf84e883cb14a42a8852481e721bc5a340258a762cfc42287b9000a0c945a3828b050e09ec1a88b45061e03cc371848f0cae1ba40f281670182165c0128a490e862e3c2198371008e1682012c325168e2d1418784330a762cfc143837107be009405a808d150a2d1c2d183e086c72d1c2c583f707bd030606380c1014107965a2853b06a200141928b47061e03cc145828704f609cc1ba853b168a0c3c25986050a362cfc42287b91636043c0f2844706e201b46828191131e24a442e8b9110aa155c28141e5968a0d8c36a859703ca0db21bac351000a211429d8325168e2d1418780f30dc6195c259853b04e60c945a38b3f0f722c6c145828704f61c7c64584bf15f221541ba471f967e1ee4145828704f60d442d046e98f2a111c1b146e39a0a2e822d0cb1b16860dd442a8565146e21ac2ab8183164d0dd65a1818304990db65c7874281e72d1422280f283cb011c3c281e486c72d141ba804701721b52002c28b050e2d0c59f8b210e3e221c59e8a650e261c543ba8b1b050e0c945a3853b140e273c4318b410a6229ac5aa8b3f0dd21b8c5a2830f1686211c14581670e061d0c1b1882910460db439284330b422b6c0028173150a0ea4046895d1252263a590c83b064a1682503c7b91681221e1928b47050e2cfc3da886f86aa28a23dac1610c211c7e38f8325168e0a2c14387b506aa28a23dacbb703022d0a38fc71f0f722d0238fc325168e2d141878b3d16861dd458d828f05160a1c13d8b3f0e3e011c2198a07151e19641bb471f967a211c3ba8b3f16860c9414582870e12059c41d85a08cb3185c1aa8557030628a426389ff06fe12742744617874a0e7c5a38433061e2774605850f118a2bbc57c8c99013a12241d48383018516865a383551451141632b8504864b0a2c143827b04e61684192861716750c962d0828f05160a1c13d832501de2d0c5a088450f722cfc5a88b89009e28a468e8a270b36060c53e887d0b0619644fb8b8f04ae2d146548539060a15540df432596860a3c14385a11682166c63f8acb0f7221b406e8351168a03a40778b410cc62cf44238be90a4e0c9232cc3511642242c693420181d6369c35a853f0fa621bc5a0871f04022fc451880050315149e3da8b40864b1dac32a890d0b6a13241898325110e2efc293883510d1168659f8bb916822d0c0c18b1b050e0d4456587b90cc6196448c8c450b422b0232cc0e916760d441288658977303a459d8bb9167a08e4077823d047619525dccbb916891b1e02086c6977314e457880e916760a2c143835104e6284c51480011772196411d82391956322e30e804703c919664878b1b0c26322c25f86750cb1349e4ca89ad118a2632277c85b09dd140e5a181830c5505ce0af817289fb233c085412f825e13f428189bc9a4b0eac5a24d239cf63016747850b180a3a725b8cbf116e131fe1dd87f296e328c45a1800316d20ea2506c90f141a2d1a06cc0d9006e31fa050cb3f040a2dc410340898112028412343d98f3e0f640c54ad7967e15540c18ad698f70d0c63d4d218eea11845948b3e9a3f1ecc00184669a3b2d0456586630fb1088e08881f304462d4a0bccb3902f20ea2186cb49061a13d44e440a7812a029c3d24cef8d8633ba5ffc34d17fd346e105816503dd2ade5248567156d34664fd86689a2f14ec6058529169134564b189569a27007c4f74d1193ba29dc52a4d0f8686293a4d8c9dd14ee26c25f5c4d5098d) (q (ReplayFast.packedGroup 6 0xec411148fb9236208441488fb16a92c5e1a785b913c2315421d8599167e0b0c2e888a715922bbc57180af18f116665a3830f0b0e336a2c9c5930b32272a579c03f10c12b4e4b7839695832cec67287170c752aee60d89bf02251f463058acc8e3330544df80ea8cdf19bc3e846b3967e0b2c359422d845a1c62548c75913e529764da8ae2948315e460a42bf96860afc5e044b98b4622ba25ac4b9174e12d23fbce73168a317c50689ef1d1e007c5b48e7b182e2902089c113174635bc63046158ce6305c5db8d5883df1fdc0f743038d6a1d643fc89f30605125e24b8b468acf159c30a445b997e116a506ceab1799277e7558bce900b3aac40249cf9d522f3a3ffcad30ffd25fe5698e9492332a443ff45179bbe145a488cddf18110f2e1e58db48fab0f2c6db400b8796002a069c0d31b691d660698db68d6b034c00540eb81d61ad2339c0eb1b6514fe29f86728a9f14fc3ac4113822619ca0c3c1871685022e0458b3e8a37153c28d417982f22cfa0aac15302a918263ea860891832aec5a247cf91062bca3d0c00d14b9159600b856486a311c41a8402780be009a3c1cb6d16911d462a78c6c8c9f277c3e7434796a22d0a0b2c16516c1066e48f8a0c81b30d1c06c415b8336056a28cc1450a310946488864e847b08f412844b3962e12ca397c23b17e9191e13b8ac08c33246461a41419ce60502266cd7718ba306a248c77508c234843388cd9127e0ee4134441f9492247210ecb3f043a1f4a0f7c7f903dd0c0e61084cc83df25fc26641e593d612620a0c1e50ffa05046ad8a0301a6369c6da849113e507960a08d5b1406034c00587f91b4e36d20a0c1411ade0f2a0a0c00b1b4e36d43fc86190ffa37a44f98141163637a20a0cc63168636fc6e58de1167e2d0463f8c5d1836050467081e5047608e411e86551876107a0f2cce1069a17546b78d771406356402189cf0a5e1e445d98b4706062fea0a0cb490eea1ee463f8c5d18362fc45b4843b1ade107c6bb81131406339c6ac828b00860a8c0ce853910c61bac37f8141028a07ba0a0cdd51ba6209c4108bf111821cbc2d38a070e8e297c3c1878b113213c43a881410c8e07920f7c7a1103e2e840f747e791921f9a63fcce50226107a631cc7f0ba22d0c6df82291b962d046f08c5d18c6306a63fcce50226107a631cb3f1ade318c63f8d7699c300dc0d9834f01cd32fe08987588fcf18a43f34c7f9ab2280a62ecbf119fe1e9c0f24c59861602e2625c5391a3530965fa870d180729dc3408a5497cb229c6794ad7833605f4103415b82fe056a511cb410cc6288a512ce871d1e283a45acf4110121fc445a85908a3313c428c8634943702bc42a895a85ab04fc59f8b4305aa060c56b80890db9048659d82d302411f6e59d845317c91f3e4618a1a8b43300c0b38a250b422d043e787da85db0b841764bf989c226dc65f4beb8ba231625f2cb3b00c224da5e8cac701712efe5a3844507c20c3c5a447a394ca1e8a333c0530ccd02a639a836e812b025405483bd044e29c224ac59f09291a964f384bf15fe1a925cacb3b019e0b145374b0396062cfa5a8cb3f058608a40da8b5091a72cfc2ab8183171e0b4c0308b948fa72cfc16988d28b8b2cec6738b65022635643e9425184a2182c2e24bbd808a010c3844bb99d861da462e42e185c223b25dbc213167d283e507850a97672d0456c8d008d5f1abc3508290965f279c3a34507802600342d185068ec7142c5e88ba50ec5050e247865b165e050a5d0caf1168d2e3e59f80610aae21d25c6cb47121e19da5bfc31d15f92dce342800312912d8659e816718061e5a292c34d0b9a1492579c8f915e60e5a5a8cb3f168615340c34b278d5a210c14b4b2199fa33ec533872316952bde1f083e7034e08824c2c145130a109a560c2ab13a91ace59f80610d652aee5a48539168e0c3c59a843310a6168c6584a5d91f2312a528c90f158128c65ca84c689ab13543b04a17816a02641f347199686166c38c4a0793ce12fc4f48be4939f06845d9852b169116a642a85a8937710ec1a18b60931f07d46b78d81070d25fe4f98c2084172cfc0ce820a8c2b292455b8615117d15c642a8571155d21fe4fd8b288c1f111c44442bb815e183a090cb3b10fe32dc090429f85760a7a4aec4490959253e67a8466830f2cfc3c085f5030e022a209c4131dd5239629c87751679200618d84f509d91bee6df8dc68b7f1bdc37d85be8fff1ffc4008ba51d2515e629f8578910f060c30b487f80c2114c0904875967e060c50b486f81be0ea2428c90b14a10e1e6bb8c1a86d7278421d888c86730e1c19c836b16a9210646787e69057243c5ea437788ee0dda411c0970f4917963ba8747168a2d2429d85e4825f2cec09781268f6b08a44e94793840239ea38fc47314f91c3e577890f15751ba667b8b4486ff3b2c4be86e8868b0d141bf43ef87de10b2382cdcb1bc10f663d383d88dd32d2c28546d589a22faa27dc4fb0a5a02bc5c644ef908213ba105c17704160282045cb430306335c4fb8c79011605e232cc005169118f65a1818318f21d8442a8aae8c2f185c59f45ed908e17b2170c2e111ed17b63ba85ec8c2f155c26346138f3623922d0cb410f721d0a2b2c5a3129d15462788a548a97018c27884c68a37369c63644b395ee218c53a870481072da468f4077968e) (ReplayFast.packedGroup 6 0x60c3658b45061e0b2457689eb13ce12fc1568007081a0d2449f8937142213844f089fb006a18442a586dd02ce25c42b1802b0c0e2172003c183168a10cc5a4830f08561154226821d1492162c42e891d0c0e21f40038568843b060c5a4809d196215bc29d86dd0ab20872576c99113322d244228ab1164621a43c1860702ce00aa521c8c516360b2403188eb17ea221c1aa8b3d036a001452f896f13f627a44f383d30caa1f6a3a6c74d192d215e03a863c8387072c0e182f48d5312fc2fb86a8809b0d2442b4049809a0122486cadb148618ca16fc5d105bd194e73d85cc81132cec5a180ab0112194a0e9ce9d17e107160e981c5040d20d66d38db08da7316c369482f8b9a3b2a3b7cdbf1b8e2f3428b4627861e161c04e42df96862d2416f8b470b0e0eec38f45ad9dd60fe47764583969a317411745279b7e1dbc5a142df85be11cc5a442df85be06742c18b3b0dea1bf459e876b0cc6211456586270c5221b429385b515da16b44af4583944e160a2e6ce730b99160e16f8583078e0f144fd4583969221143318b430932166c0c1887d0d962d1416482290cb229f44fb804f0956160c12b8455178d1fde73d8bde8f5f36fc5a18e7316ba1fdc3a4879f045e39ea369cc930da5126656587d885bf0b7c164806305ea2d0c0c1859b169211cc5a285390cc60b244228acb0e06059c24c882f0452314237fca770d51118e1e786ff01ce00dc16e8d050a120c7c23142df85be11cc5a441fd982e07f433942df906a0b7a2e6c5cd180a1e7c60a45cd9ce62d147478c050a16344c60a42df967a2d0c33182c9108a20cc11482df18f22b2c057852704821c3216fc845168a198c59e8b43169220cc114865905be0f141e38a2716861dd45a482c9030e27dc2ac8acb0fba14ec0b1837902ce0d3c028849913710b7e32c8b430eea08a4365866305be2d14164806309561734314876b1806061c278837514a9173632c829d167611542268a270b99183e1a1860f17862e0c3d786e716750436314810c8b9b2d0c0c382f50e3e151c08d857e81b7036c2dd42df8b9a243216cc2df05b21caa486c1b5168a2d241a683508c9f2434327475d982e2c5a29ec3f5031511be3ae876285bb0b745db413799ce1bfc672413596761b7409b813482c7219c1cb853d02c611ba5fac1830aae0b525f8ce87184d2f7e4bf87488edf369c442876e979f36fc6e38b431556145c62e8bcd9b4e30523b7c22f18ba2d3201dc03b00611d6e16f8b3d0ede1d6a5e0ca7314ca29622b4c58d16a500ae18a831700550eae74d8e9d164215a41d588ff07b11be640a8c5f0df12ede16c86da8fc32d1c187858707d1118e23187e0974f2d1c187858707c12e960a28a7714a91e4e67381131b4e36c46e38b411676080458487a91859199e6738e73168a317c3a48b210f25144659d80ab0256194a00ec01d00362cec2d780d10ccd01be4f585110a761d1a025c04b00de048a5d0c0eb16ee39cc5a28bfd1a26129a5b6c52912f2239452b4b6196860b4c63b46fb9b4e36c437d4b4f877610cc6334a3197fa2da45f88a0c8ecb2dc43b24a2d81be28c215dc5b505751be67718a2d0df12c5e6e3822e95e70c3c1bd45b18b622d0a573c5d10d452a9e5a087b914452a862bc8c1516ee3a1c5fe8b21094d28c627b84b48f832ddc62e863086a739f43ae41b986a606e41a8439d8aae0184229839c8a5f0e5c2d187c08a4b14bc2924a0d969e2d124a2cc6f0e36201206bc0d7112123c65a283a90b2e235621d8af28fe70c3c1a781888f0b318460a474998be283438dcba51d1d015659d845300a900be035802f03fd199646a8e9c81972cec05680610b5e032c332439f81b20e5a051c8cf1025027e5a2839f18b1023e04781490146027a2f8c22b045217c45a046bd89e22cfc169818300a60b52354c70d14bd1a961a18b448a7f14fc5d18d6f0af11a8e07482cb052116662e880da895b1af466142d594622cfa117cda7122236fc60a414795ce05c427240db81b62cf44078b3e821f2dc43a440db821e0d2406d834f0b7231546908b1b169211cc4a28b410b061ee40a3822f05aa31544f08b6d167d0b5658e8b3a845f2d0439b810f069a2c5c4f08c550692036c1a785b908760b24117807518f22cfa117c2c9169211cc2cd83d3045e2cec59f8183095a1e040c3862b05aa09c438d44ad96360514278851914aa1e144f386a2828f043c5a087b9108627841a785b91692288c2cc410f9692043c2788b3f05860d2406d85d118aa2c5c0c1834f0b7210ec1a18ac9056e166c4f080930b3211cc027890f160604243c088a906461b7427b8263000631e41268261015e191c5ef410f967e203c6ac8b3d1b4e2d042e8834901b62c041618c5505262c5c0c18d6f069e16e421d8343159237a42cd89e101260d347b88e87028a18d40a0853b16923d04739859908e6013c3cd87f310fa3b0476b8b6d19ca36fc63c824d015e043c59d834d028a2a9c2e88343087612b420686a5154222ec31486a912b61ccc478852d12da0ebc0a3410f9dfe2d8474d8b4f06ca037c0878c2896db02b46404b6189f20f2c7a8811318c227cc6d88c2112322d743248c5f10121fc440a8ee31dee17cc5158f591ed216142c4854516f2160449d8f4508ae3bcc76f8ecb0a163a3c73d8dc7169a244462e8c14962f2c5c5a44b51875e))) (q (q (ReplayFast.packedGroup 6 0x10cc16480630eea0a3c3a3828d14ca081c2a5806b14be104401d40f9967a067459b82070392207c1b784110561012e00382df0592018c02588311686060c58d81c3032d012e59e87750272001c422828f00c60b2416f8b43030603e459d8b4508662d2418788330baa0a341448875040e152c02583bf0822101c08f84e110f2058c4f589e913ce1c344b88795035a052a025c5471686060c146854b0b96170c2ea88450eea0a3c5a2843316362d24187806300d627ac4f481d508160d3c28c89371422138409a804b0a762cc40a789c90f62123c57b41d58b960a244228775051e2d0c0c18b3b168a10cc5a48b1b00c62d6c226814b0a761564167870d0c1621e4057827d0cda16540a78ac6832f211414782d50a8e15542788b3b168a067c5a4853908660c3c14685c30512081c0ad820d041e168c5cf806b13d62e2c4e484b7130607240cb836e8387148c2fd4163967a1dd45a2843316362d241878ab110d229540ea87828297151c2e18b3b168a10cc5a4830f15b60dc40b18b430306052c10d82490946130425b4163973e326c2c5856280d72d145a4830f156221a41b68a5515961e0c0a2806a8273001c422828f1686060c59d8b4508662c6c5a4830f0592018c36588c5081e105c50884e10baa0a342e185cb10ea081c2a581350a8e15640a784790a762bdc24789c881f32d142198b1b16920c3c3968aef13ba289c3418b971252249c434836d08921e0c04e80590bfa1d7c2688ba503fe01ae3ca80c7056101666838ba515b5001e5a18b4505be10cc58d8b49061e0b24031800700b214e40358443168501ae59d86290b4e067407984bf0f562ac456582f50f0605840e4881f06de0d3c23d405996862d1416f843316362d2418782c900c62cf43ba805910c6216c37386fd0dea18a42d380f3097e19645588ac51596060c57a874714ca0bdc1dc83bd13f6152c52f8145007501665a282df1636001c59e87751676070c6b781371ab2318477f800b197e35dc55d87d50ff239cc54887fd1b7e2d0c2198b49061e3e6c164884500c620cc32c8af50e423dc4743805907a6195c4938543015e047c3368455089a01ac5a1818316920d241a7893f13c227ec43387611506184405b82f50b2a13040a5827080d72e041dc89fb006a0b6c6e38bcf12322d740358b3d05b20b7407c86c480d709547618a5110aa0e3c5b0846311f101665a282df08662cec00387211d0e018c58d8b3d0eea070c5a18af51ee235bc09b8d5918c23bfc0058cbf1aee2aec3ea87f91ce62a443fe8dbf1f360b24422821d13d612fc1e782ad0c4a01ac1dc83bd0b4623e44fd86111b4e059c3d88db10f2e3b0c6e38bcf00b224645ae825480d70b7c10e84bf0c4a0ab41e789e90e1a279c5a284331676001c3908e870cb220cc5a18b1b167a1dd40e181831dfe2d247cd82c9108a2e041a4893f00d6198c5288acb0b5227ec0b1406b80c62d0c57a8f71030635bc09b8d5918c22cf40058cbf1aee2aec3ea87f91ce62a443fe8dbf168a10cc5a4830f05923b0c41a8dc7179e24645ae864900d63b0c59d8dbf16863b5c0d789fb097202b43d08cd10cda123c33386db116a04e44a7406b85ea152c4b8806b043d11ee2d182b088870b240c182d50a9a13c40cf8b1b169220c432c819d05ea083c23d83b9088511ee5a4853908662e0439d8349127e29543e7829d13d602542d481c70dba11ea221c3bd0f9d0d5e1a68ba48077236c386860307aa0ce401d85a285ef1cec1f48a5512f6238430142db9b4e36c2138cac713910956324821e80d701cc035836e843f35646308b3d1b7e2d0c76b894f185a22d462f87491d363a7473d8d2511fe2c241ec8da7182908760318b4505be2c6c0038b3d0eea2cec0e18b4315ea19640c1843316920c3c1648845156221a41b68acb0f06059c0ea8a5f09e2152c0ff80b7036609c414180c70b46158422182b1095627842578455089a16c410f821b128d07560b38b3d0eea2c6c4228145059e237446183710d521d6c251850905ee18bc16d8752838710cc39689dd125203a45c0859d1749001e5a182df16362d2416480630d4223144d4891f131a060c4c88a43000e218c42d85050c5212fc558853114e6075459e819d05aa17ec4d1895d06ae22844794007906236fc09b8d6f197e35dc55d8b4505be2d240038539194a369c6d88dc705922d0c031819d0bf63dc417a820f0f56119c10681830a960b54109884514863a1c3658ec3118a002c3ea87f91ce62a443fe8f9b1dae2ec423c86590386356c10e8c2d186218941868657097d08766308c151e822aac48c8b5d0c92201c5848e7b0e923a3c7718ef70a8216442b58ef31dbe3b2c285876316422834286851119a107563ba8a6083872d2429c830f0386074425b8443173d001e59d86a105be2c6c4d4891f118a26344c88999168632940c186cb168a10cc5a4830f059221140318b3d0eea001457a8bc1000e018c57a8b3b03062d142198b49061e0b241dc83bd082a10244fd8a1109c20bd443a854b006a07540a785550ab211e436e853b0ac61e542c5858d18c9001e576821d13d621e4057811f0cda1154206844d000e340c54788610d8a14d4038855904aa21d40ff88550b2a09c40a7885d1501087616f8b1b118a2cf43ba8063194a1a8457a8bc1108a2d240028b3b1352247c4c689911332) (ReplayFast.packedGroup 6 0x2a1448e8135022215b22bdcec316920c3c6738cbf1ab2044c5488b3d0eea36fc0c18b3b05a62c6c3dc84791402217c003847b124e21e432880af0b12026c2bd45899d0e35640898db11b8e32fc35a87590ff22cf47a8836705aa2da45848c151ade31822c0c9eb0cda219c64c88ae8adb0a9c447856c8af7285c2e3891d048d107e5a484eb083e12d21b3c46706cd15d658d8a5118862154295456d958e12ea23ccb4716920c3c1b68869013a17f21bfc471057b153415c422d9ee23b0c48c86491d0e2d2427c8f511e820b6c23c8e7b199e3bac7768a691d1e0dfa058c581144e17445a280dd01620d0c21d8b43169211cc0c1859b122e13cc245887d18f622245ab83c704590a760c1891709e6155c43e83a1074a0af4281422d84520b0c4fd8bda816303742e88b45168616843dc8b43101e02c41e283c70b02244c3ba88430b1226d45a181830b362d242398acb0af615b416189fb0aea27dc14e8c51015e28b41168941016516864078b3c845b000c66189f90a762fba059c5b50c6e0f2448d8c2e8163210c21d8589136a2d0c0c1859b169211cc2c08acb0e521ee425584210b3231541a482c30e3e004c11687fb049a314408c80b102ce168425080b305de20943c08add065213c4454832105c22c122c4cb43101e1622340c8691a2e2324340474d967604b40298bf88b13174459e8b3b01a22d145a188430b021ee43d887fb19c2036a295c5570e990d76295835d195916065a18b4900d62d1a22bcda71b6236fc6e38b4909f23d447398b451d862d1c7a085270f5e39ec77185cd101a3b2c3f88ccd1dbe20542f98a2b1eb23da42c285890a6e2de42c0893b1e8a115c5dc8ef31dda25dc4be83f516e20f6433fcb4b0cfd04ae59d80d1168e04ac04d8127011a276a22dc45b18351d4e3248808871b0e4c1c684268917122c5bf47278a722bca38dc2770a151bf64da88f4810b02b404285aa8df3215463a84ec84cb09944a745b39686060c2d946e78406081c2788cb68db73a1c73986db1689031650c80c507511b6e55086d78f3e2e82354c6dd0ba51a661128477171119b623a886711f216a2333c3431879090634c82408c5f35bc61f86311ba6375417b8bfd104e294a262cb2109891896565886c890715bc3c9435f8baa120c1af879086cf3d043fe891916ba192436b8366894724544d743cb8ee628e21b3cf41169228341b386f885b3142c2518a0e857314a45ff419785722f6a005c00b0ff2369c1e5410d8a9e35dc16c863b032e043230bcc3316ed183e59086308bf72d3431d87a90ade30b22ceca950b2d0b563cf87a705a916464e7871b13bd15be67e872719f515ae2a38cf88ad30aac6188b4c8a870d242a144a399ce128a2b0c05305e9150e0218539060a2fea292c4ff11dd148e49e8b4480d71744035450993723472011c02302ee091c282c9b90fb113be0a2802489c31dd4500847a897326e41bc44a39642143223dc9e9097e1c3451c4479969213e47a08f710ffe0b6c3248c2288c739f47478a0e88870a8c0218c4a88170b0c44342018402146a1fec7b909dd0e3e4758e8685ef37543238dd28557008c0108a0c84ef099413b8a52850b0a141558a5285bf006400d8a0c84031e9c10042dd82a61f8a16dce730fed0b6663e853e85ab2c140c542cf982a299c31d42c9968a010c222830f004a2eb45d441a18a9a12140d042ad832e371a138c9bd17f106860d0852484ab2cf46ac879f0f0909265638434843f209439e873880d711cc035421d95de2c920eac691045d074e3b18eca838735dc55d41ad9b7e1d720cbc673137e305a0b1cb4506860e9446a414f99ca044c59d871713b2052e65f8a91023e084c59e8d590ce62f3a023c073008d04e617783c8826f236447581d2826b0b0c32c829c823f305c3b7410d9b8e160a003c82d000d03e65908c5e81c72cec07187db072d02263bc8cd480d70eec2c38a7c80bb005c00a89e10ac1001e164884500c62d1416f8b1b1692001c5a3866314a22b2c487826b168621545588183188628044f3810d167603e459e805d051e0a34144827d01120bd42a585a9197602bc3ee810310f2059c39e8c450e1a25c430883cf0c4a07944f083970b6e0ea4182844700d9017603182df000e2d1c5138b4316362b2c5588a01167a2bd47b886591ade04dc6ac8c611692243c621800b197e35dc55d87d50ff239cc54887fd03061b2c77f8a5110aa36fc135879b1d823e6c76b82c91676022408f806b167619643ba8b43030621545a281b3035e0a0c2d48b6113f62784057830502a621e42718c9d0e1a13c436e851300ba0ff4036406b85ea185c16d8e8700d5047e03182df000e2d1c5138b4316362b2c5588a01167a2bd47b886591ade04dc6ac8c6113ce002c65f8d7715761f543fc8e7315221ff43658eff1b7e243c528879b0cc63b047cd8b451dae0b243078e87023e2d0c0c18855108a06bc14185a916c227843ee80af0da621e4473411f85ea0b6c03540f9859214e457881e51686060c32c819d01123102035cbcf1b8e24645ae8649116a317c74d8b0b00e6087a025c09d19dd00ee5a28b490a720c3c558836d0f060ac40e48ba8800f2d1416f843316362d2418782c900c62d0c003804b0c52169c07984bf156221a4565818303861e0c07c8b1b0c5212fc55886f50dfa1b9c42d8863168a)) (q (ReplayFast.packedGroup 6 0x1fac2b34219937e0e1a03fcb45167601842ab83a5007e2794096807f06de17fc2ad82190a6a05fc22c844f071632121fdc113137e116a1f2cb4701360fec1f2469d936a248c31c456590321592160c49f0581157e40a88b7079617cc5bd855e8a5f2dec2974673812e1dfa320c8b70b01189e44b83b288f313e423c44439e8a110a2fcc4e30b3e223a2f2ce73123116862c2846715a916262148edf0fe2102c2c0c8150be615ee1e58b7b0a6e14be7b4852e8aeb201c45b856d8fe217cc2b3c81516f615961e5855f9ed21514297c5850765149e4ac85f912ee0efc1f244ef9aee2e8a25ac55f102d11e65158816888728ac7ad44319dca3be2214cee31015102e7718ef887af1ad43fc43cb9f36206a1d9cf9b0851012e0258b46804729bc011431181421b9a015c31100550e762ed856681132f9c0444391801a307a051c69f0145035e00980d684831edc1204085810a2d0a1b3cad7167d0d8e3138b4683fb044c0fe421f843e2d021afc52716810d764438b3e868b1a6c49642c997ea2cfa07ac8d51689023e07a808e85730d0c1ce40e181c21e820cdc0110ac9057e238834481b31a741e5404d87720132060c4b5169102ee00680d88163176c4c4403b8a7e19ca00ecb4901621ee458d801d144e27743968683168e249c224803b13ba2c6c5a2868100b102965a3809d012a232a021c53b177900ee058801d16861ee458d872d124e27743418a27168e2d2401d8183144e2d1c21b8b1b0f7227745a4884300de0b0c0528b4480772cf42778043136100765a4803b02c600ec2ab801d168602c458d8b490586169c05d8a51121e310c62288550fc60f3c281831d11f102ee01d8b49168e0b2401d8b1b16860b0c4b78b470f722d2405d825d061e2d1205dc01d167a1dd458d869300762d0c5a48b4706aa10dc32c815f0816018c161896f11f2169c2ab81830f7220042818855018212fc1e58b45146e02ec4e883a902ce0254308839e81832c6c3dc86a501822d120afc9fb051a0ef444440bb868625bc32c8b4909ee02ec276885d0336292c1468391098d03065a48b4706aa25bc47c836d086e196418780bb0752025404d809d072e0f7c64c808d0fd102ee5a484f7096a057c060828d112100ee00e80b1163602ec01d890f157a1dac5a48af1140e067423e8b44807b08b41d4403b968a02ec01d803d041e2d245a384371686060c18782c3033a081c02b8ba8807700ec5a240438d3211c42ea835f002a0d7201dc0bb16922d1c5a18183003a02c402182c30b4e067434c803b13d627a425f86290e1a2d245a28539136a10cc18786c3103e2ea44f080950e6a2d7c2788cd70d5100ee5a48b47008614e458d82b90f72067423e8a150d3210dc5a48b450a720c3c1b68b37007607241de89e1103d0ae65a38b49086e060c58d87b910860b0c03787e70b4e12fc05240bb803a02c458d8b3d0176243c55e876b140d02ee5a28b47057202ec21b8b43003a2c6c59e82c303062d24187803f0fce169c25f88690bca306403980570c82297a15ccb4908e2153415c8b4481772d1c21b8b43003a02c43dc8b1b167a0b0c4218183169201bc3f385a7097e02945a2406f968e1dd40378b45061e1fcc12e40a5968e2d2418787b906da029405d886910aa1b7466f82e799e20f7a09ec6f909d502ee3dc8ab110d212ea052cafb08f10076058801d13ba1ee458d86830e5a249c2248a27168e10dc5778afb16920db45cb8b450d020c3c5048059013a336c36e84bb096202ec4f0810117f500760528b3b003a2d0c029820f05a6067417a410787662d12052cb4501622c6c0528a5110aa243c55e801d1686060c59d82d301a22d2421d80430a722bc40f2819d0546110c1d485af010e041a052cb450f722c6c5a1801d108a2d1c21b8b3b16920c3c0218539033e09743618cdf04aa1a64151813d0b462a2c05289da84bb2d1c4f5886706da0ef466d401d803a2d242a6847105722d12011cc730a2226dc65b401d96862cec06880b11692007402a8cb904ba2cec3dc8b1b003a0344229855b16861f6c0c182d316922d1c21b835513f6008a12ec90f0ae9008e5a283430e4233841cf839d051216040b985ae803b2cf44218b4303062cec16980d101622c6c3dc8b4900462d1c528890f15962af442a86631402217c00384e107a609040578953003a2d84123827d044a34743d88b4513c2095c12f89b903ca2fdc21780ab88aa2b1a011cb3d10862d0c0c18b3b05a603440588b1b0f722d240558a51121e2b2c55e8c4310aa198c500885f000e138412080af003a091c13e80231a3a1ec412e825704be26e44fe8a3d061a0f5c5a2855508622b1a12ac3bd115d094674e8b4b12d619844e4853b0c6a1c34468825105ce180a116c9e10a5d02ae6738cbf1ab2044c5488b3d1b4e36c40558bcf1ade3182055cb4901621ee458d8b4316760b4c0c18ed7168a33842c08dbf19ce35640898da71b62371c0a08e731d863a1c7b884f91f363bfc7a0891916ba08b432480ab00060b7c62f8ee3101a1fc44518a2b0be63bdc3d982f7161235bc12a40ab9dfe02c47cd8b1b16862cec0c18ed7168a39cc0a0822d169233846d3830f1d8610dc7438f7119ce32fc35a8d5902261d643fc8a911ea20b4c06887b90af60efc1dc83bd0b4627ec47c817306ce31cc04d80ab06c63144203844d08aa) (ReplayFast.packedGroup 6 0xd020bfcb45000a174406e8339062228fc166829305420a9c038855701760d0c21d8b570b76108c246817f072613a44478b488673174406e8071035e06cc2dc888908762d12188c071168a222c11880dd0ba202ec2dd407180e22d1215dc89b0a4d01c60028b43058608a415d800500e206745a183170452173c6658b3c8577174451f4071800a2d0c161822906760ce405989b5000a2d0c11482c318f202bc18b88c50b36060c62889f7036e067459e82bb169201c42e880050452231415d80dd05860a4c59383108677174451f4311959602cc4da890b019a246c18883c9117a2ab45518bb1191e2b8a18bc2c30ba2037418b866902a206cc2dd433996862d1c0358b48862f174416181510b310aee2398b48852f267c31141658a9a0d2c5964151835e08c451f41299326213c38340db9596277457f870e819f2cf424f88490bd61e3a059cb450ba2001405980bb16760b2c0678b3b016602ec1188a7a819f28fc0d78a7a8167174405940cd92ce18da059c0051676033c16580b3036a18345a140b3800a2cec06782cb01b602cc0b28005036606bc59d80cf0596178c59e8ccb15de16e45a2846b18b60a5c06689e081b718345a140cd914e2cec06784ab011e26dc5f18464811f0a9c4538b3b019e12ac62d89b7149e27845718063015e2a740478128816702cc0668b488167001459d80cf059602cc3068b42816706bc0d985b916922cec0678729036e059448782cb168608a40598b430b3611cc5568aa3155229542788b030a0622a43a640b3968a001459d82cb1686166c114818318a2059448785e3167a033c59389f7190202bc2d98d19060a20442398729036606bc0db8acb02a225e406d89a900e210ec2cc80b307b60bf20a8cb43045232042cd818308e6033c394890f059618d415484f11606140c0a888a900060aec62d431192d61984413895b1546126206dc0db168503360028b3b0596033c0da88b1046615342e080cd16890a0e531859082eb298c4a241319676033c22781310ab50336066817482cb05945a442719ce6194a10bc3ed07e62d4a0cbc979196105c67758eed07e20fe439941658ba22d140028b3b059605c40d781b302c905c651f8231167633840b2cb470b0e0f0c38f8b42825b3bac7768a690ece25f41fa818b0cfd03c6172813881a323ec47e891a816b39ec4a285cd100e02362c8801d8fe21902002c0050d96007203fcb490a7212b2039cb3b01a20152038c59b00061b743c086b909e222a4170406f8ab207fa00dc33d0c0d001600e8b47000a2cf45a48b43168a00942a1834f08361e42002c005003a01fa002c7b9003a2c7c5a4806f1692001400d85291689006e2a68bff168900165a181830f72007458f88430586006c4d68b47123e10dc3558b490eea0014462885f07fa26344318b4500e629242c6858b10ba26cc570841f1692060c43e8b47168a0c3c046803f00da0dbc20d840d127e0d241d680711176065c4fd8733012e2a2a046cb4903062d1c5a2830f118a2f0466f808d0ab2264444c408d968e2d1418780f10c561b7449f822519e206242d183e680e72d245a3801d163e1ee400d86ab118a2d0c48f8b45061e26b44c6807310d21b343f3837480e700743dc884305862d1c21b808d007e01b41b784150692015c0398cdb13f60bd2046cb470bfa337c04e83df082a0ee404680b5031223e42d540f189da13ac454885513660ce433c401b803a006c03fc91f168e2c7c5a487b917222d1418784451352332c23885290ac603c41a686e9143a026c1ef894917c9006e5a28b4900361534238852917fd006e59d82cb0f7200745a487751686060c00d89eb08e62c8c33681b300b623145d8887480372d0c59d82cb169200145a38b45061e11143dc801d123e2c7c0968a6f02ca155c400801b00fd059629586dd136612ec299853504e104b65a181830eea2d143dc801d123e2c7c4218b491352231418b8a49123a107c5a28b3b19c22d1c12a8b1f169221740c18005061e111409682cb16922d1418781af050627ec2d189e11976314403682fd01be2cc2096c165025a1be20b2cb4519c22d1c12a818305962d24187844519be0594112861102e6314425083a909ce281420a817082cb23145a48b47168a0c3c22285a3072e27844ed804d17f633c44548155008a2cc4188821702c90c5e00e8b1f0eea23145e089a91686060c59d82cb169200145a38b45088a1ee448f8843062e007446289a91686060c3ba8b3b05962d240028b47168a0c3c222891f163e06cc0d7828304aa168c35489fb13c208b404e853b009a156445486b510aa1b9c281431784aa338427a85390a7621a42ac8b2f14b227a450c8a790a961ac442f898d0b5e0894308850302ce12743c785d3062e0cec29889b284e329bc2ab8b3b00c214ac36e88550b2a167c13884ec883f14ec254849b0ab2107a2d7cb49168e0c3c2d18397045a027465a870089eb2cec5a48b47168a0c3c2b184f501e216bc22286f9168e337c2fe83e1081231ca37cc05300da103409146e7808e1f4a35ac74d12ae0ea438080af01be17ba354cb49168e2d14187844504aa168c065c9e1196101fe065807e8d4b29bc4008b3b00c214ac36e83a910aa1654276821504e322a413845ff9dae16222c0c809179215042c0457b902a15ea22ccbc90ad90e2e21487670a82))))) (q (q (q (ReplayFast.packedGroup 6 0x10c42a08815079614dc1d985851ed22dec63587eb1dda1d9c4be8977021d032e0218ccb118a2d145a3830f123e2c642228a5717622ccc4bc885501962d0c1b6818304560fc431540d59692035459e8b45168e0c3c06e81af0366168c3338453167631342ed8343088a06dc0da838d070a1d5c05c89fb12f20f4c503874683f72d1446f838504e602e20a1c8c311922bfc1ce40d5969203544ee81af03662d1c2d180dd168a11140db81b5061e050c0a280b11186232457f82ea828706cc5a281af168e0c3c06a88a715de29dc4ee85a301ba11140da81b7167a297c3a7874b0a26176c0658ac9170629244f0813704562a944328822826f2d1c04b89db114e29dc5a284450bb62b245898aef01ba2d0c49f809113c602bc1f340d5969206bc0d98b470b4603745a28445036a2e640db8b3d061e03545a18183026e051439488c311921c2c3cc828104de172c2e18aff05d627a425f860b07a627ec116863f1152050c524858b10ba24744b1887d18a20fb40a88b3a82872d145a3830f07a608b42d180dd088a02941f180cb0286064c1f9867512ae07ec68a43f396761ad40fd8cba87db11345a9825704a60de4247871c83f72a240fd837904ae2b1a175cb470e8e0db40cb41079b7e3d044f489e71ab2280c6d380d31d0e3b5c7398b3d0466070c166835f184239ec16d85e516ba25140834155968a0c3c0d781b30b4603742228b9913f631c44f087e50d4e22443cc806d017222a4031862904de172c0ca88f70a222cec1d88155166226f45a980df05d504de02181371e822cf400281b501aa35645018b451b4e034c27c8f511d0e3bfc7618ed7028239cc7b88de91ade08cc27789f3184217943248dbf06be0fb209bcb43030603546ac8a03000a06cc5a281af1b4e034c5a3830f09f23a1c2d180dd1dfe11147618ed7008605040da8f71173206dc59e8de914be295c27889791e8235bc0658a4906da08ac3de87bb1b7e0b3461085e50c920fc42818bd5124a182c0e186fb026e025c12a809313b633946308456826f3b0c5a281410bca19246b78f511d0e3bfc5a384451ce6356459e89e1045a1b146188045169a0b6c73d85891d96173409b8c6102161a3c67343f1968a00fc1b780571929032e5a28b47088a336c06543ed85b60dd673d8107905e162206acb45168e0c3c00281af0366168c06e8445173206dc0da8b3d0bb62c4c5868c0f01622b245c184ab0e96278404b8cdb13b61dfc2c5858d0326041c5528c0101aa28d45a18183127e02444f182b7015e0f9c454837507590f9e170895912f61a1440e88bc875b17e427642378fe20b6c2af40d5800a06dc5cc8b47035e06cc2d18b450bb62e0c06e84ab13c20c3c66d809713b61dfc0838c01154a064c2c68349088a2b2428c8b430306095449f809119ba278c15b80af055208dc2cf80d5111e117c67684ec846f138c27588a909ee2dcc4ac4107832616342c58005168a11142ed8ac901ba02c41878b43030624fc048809313c60adc05783ad12f228d41ba8b45027a1b74447803f046e0dbc271810716550eb65a28519027a13dc36e849b007e0dbc02b8c1d03fd0dd62a385550e650d2e36e813c867b201c00e43399dbe2f2463585410acd0c5e1e58311916e14dc16ec5f30a5d0ace2a0857a852f0ecc29b41c39ab2280c59e81c30caa339a125c22b11f2322445f423b90aa2582119cd59167a318410dc15119cd08666c08d8314da062c10d821681070bdc041406190aa250a02ac1831676015403086a503fd05fe149822b127e23e445f82dd084105462d38a068253175c17740ff96f63da42c288090b921fc47a284b51eaa190a06dcb0f025102ce4cf862909f9027e4f082b280e3086429f404f9ee21612021c5d1000a2d0c11482c302a208cc5a28317121602cc0bf89ad00e202ec06e843b068616e415b829308560a9c2288aef008600042f3887f015e024c3d28b4901fe21842c989cb0b2e09641254043813e01c45a2843b0686001406e80bb16860b0c0a885b90856112c2288229147e067459e8b27056e06dc5a4873d0086024c4fd833909020c141be804f17a1027e059807102fe08cc5a28b43000a08a418b82c3147e067459e8343017605442dc80dd164e0a4c153843b085611440db890b135a036c2f080af0cea0cec11d899712f22d2404f829701261e9447880ff0bde0cf44304297800a2d0c11482c3147e2d244bc8b45087601c41a180dd017605442dc842b13f60ce41828c9081b701c45a2800501ba02ec5a182c302a216e41148a3f033a2cf45938233062e02cc0bf89ad15c622a419c83d3052e08ec58c80da852f08cc0598005168a2d0c18b89ad15c622a4485817f0c9a01c41a180dd033a2cf40db82290b9e02ec56782970bc20f6c5a48163062225e404f83a901262e1c4fd433d84b2167219dcacf052d010e5a2834308760f6c5a4859711e22184021809e867327ec5c38b4886232cf439e8c0b0f1e2c3c58a879d019d08ce119880f16850b366df8a91099a1c12119cb43167a001411485cf00e22d1c5f58ccb02fd08c60da81b7181505fe2e88b49046200140388b4309160b0c0a8833f052631e405789f70b36060c11980b302fe26b42ab84730c5617d4565800311522b8c3018aa312ce16d448d88bc84672d1c5a1806b169108c65a2823100e208cc1cf8b49078a) (q (ReplayFast.packedGroup 6 0x127c3a089010b69041e021800502aa3b040658acb121e22fc00c87bd1686277427c8f51181e3bfc5a28141036a3dc40d98de91ade041a0f6c9b51676168c12a8c7082432f14090417f81ba2d0c36e815118e5008e06e8b45173206bc4fd89e1066e1a9c05c88a90c52231c47b802309fd05560428281003227745cc8155000a010c065801913ba13e47a08f51181e3a1c5a28eff1b7e1e6c76b81411ce606d47b88d5914062cf46f4898f03ea2a446c08d6f184208cc2f28b5d035a39ec0ba88070fe220541e58537076616147b48b7b0be622dc1418da70b9905562818855008600644f380cb1596243c45f8aff035e06cc2d18b45167a06d460781b7178202142e18281168627740c18b990a0616540878155146629e407b41558a260552087c091012a043a07bcb430306243c5658b99036e2cf44fd804d11522584463895712ca24e44988969015e175c2208b55049e17ac10f80a98e56186c43d40858086032c5a1801913ba060c27c8f411ea22d1421d800501ba3bfc3cd890f1dae050473981b51ee206cc0d78d59140637a40bf8ec10b46224456484ab13c224fc04b88af0122025415b829319ca02bc36e82a7022604f41378a9107d630842c585e505f900665a2843b01ba010c065890f173206dc133821d15de29dc45387bd0f761c342898085003200fc3a689b5120e1cbc47984ff15fe25d41b74085835e2d14065826700860874115890f15de2b0c5658b7d159a2c4c06e89e30f761ef43868b9916862cf459381b5036e1d2c0d983e3011e29dc28982a7114e10ec0c1808506160c144ba89fb189201f4397824f0ec2008c0f684cb0b3e0ea41ed810305da26dc21189f106ca091421a408581ba2cf4565890f15de2df45938a77168a10ec5a183e5136e26d42118c731676278436e808500fa12dc44a8a4701be03dc05443e5914e2bbc5a1890f167a177c5f288f705da02bc24f873d049e1d842f584cb0b3e12bc5a88562811f229c53b8aef0876243c59e808f159219e464f8a5d0dea1b84176849f103a17ac3e343e3887603742d18891159227841a5c5df015e0242133cb450876010c0658b43121e2b2c5cc81b7036a2cf40c1826709f23d4474380051dfe010c0658b430f363b5c5a281411ce606d47b88d5914062cf46f485db1b4e034c1a58ec11e8205fc16f88030c92201c3f8856516f617cc45b8c5f16ba30846b782cc84cf09ac1b48b3315622f543a3870d045625e452f84f10fc6140c45483f1060a25d44fd8aff0b521f9c59d417f800a010c0658b431b4e13e47a88e871dfe36fc3cd8ed7168a050473981b51ee235645018de902fe263c5488db11842371c2f28b5d0c92201c3f8856516f617cc45b8c5f0ad20b6a0bfcd591406001406e804301962d0c6d380d309f23d445a2843b1dfe1e6c4878acb1dae050473981b51ee206cc59e8de902fe099c15382a10b3e165452d88030c92201c3f8856516f617cc45b8c5f16ba30846b782cc84cf2d0c0d98b9902fe099c281423b89d213ac454823a869700145cc80dd0086032c5a185db030613e47a88b4508763bfc3cd890f1dae050473981b51ee206cc0d78d59140637a418785a311222b2425589e1127e025c4578091012a278c15b8ce5015e0a9c0898a911842179413783eb0b163d0417e813d09360fc436e42fd9d0e35645018113152230845ae8da71b7e2cf42aa81f514b636046b78c6f18c2201c1af8c150fe239ec6028565050629fa137c0af121e25b40c9860312b6286c45486b90fc603562aa888e81972d2406a80cb008604ac5a28163035e06cc5a385a3123e155c0cd89fb1686038c0c18091012a26b4087412b923e2c644ee8acc821f02bc1a540cb81aa06d459e8b4703662e640d781b70b46032c5a1810f04aa054459d410f800a37a402181b5036e06bc0d980d5167a2e645a385a30196043c5a28da719960c3c48f84451d8605047b889fb13c208b43f288a907f20a04207826f02560f9450b89630cf109be5a287e5115229245a184f91ea226a44628e87123e2c640c5826f05fa2a7c4b088c71696200c3248d6f1b7e2d0c7a08d591406034c7438ed71ce62cf411982cd070e305c0ea8c15184239ec16d85cd08523b2c76f84310a8220541e58537076616147b48b7b18d61fac775876712ee1d9217ec183168a0c3c48f8b19156a26cc4b184eb09e2144c1f182fc87f32d1400281af13c203540da8b3d0086332c0d98b470b4627ec3f288a91bd206dc5cc80cb021e369c27c8f511352247c06e8e87088a3b0c0a08f7107f22a7c4b088c707ca0b545a588030c9235bc1c643f9968e16342c58a491686060c4d488c5168a0c3c48f8b19156a26cc5758ae110fa0fe427885550ab2144c47b87ed14d615dc05c43f989d609bc04d8cf113b50fce73d82db1d1e10a42c483ed8fe23b2c40a850b07960b7c13b8537129e189a1bac7af06e90f8e06f8604871b36fc5a18f411ab2280c0698e871dae39cc59e8233059a0e1c60b81d5182a308473d82db0b9a10a47658edf08620e2c2a08bfd0aca2ddc5bd82f716d2347c635426f8dba126c56d410f9b7e2d0c7a08d5914062d146d380d3168e168c59e8ccb09f23d44743830f163211147618ed7028239cc7b880a507c6336c116818b1ade08cc1668387182e075460a8c211cf60b6c61c85e5128a17342148ecb1dbe) (ReplayFast.packedGroup 6 0x8c00280190bb62ca43388269077e23e40288423136e0b0c15082a7044a060c5248a87031227b4299819500de223c36e859f010901be060806f115205bc4638321064605b41db816b0afa0ed2054c91d031227b404386dd09360212043c195030601bc275816f0642155422e4085810e0b9a037c1830d720eb42cf85951399015e58c891f1665015600880170692224201fcc5f0679008e1878b4880332d24065801900462cf40218acb168604ac58c8b990366155c487824b02c6140c4d987bd1056279c42a8b4506860374400826b035e06dc01f841702aa27ec071809306762c1c1ed88f0807f010c4878b1904d62b2c5a1812b000a2e640d985570496058c28189b30f7a2b3c41589e715fe16542cf8855168a0d0c21d80dd035e06dc15b8293054e272c4308045007e0a9c4d480dd0aae2e640db8a3311c6343402a88c7067621ea01fc51301720c1405980e28047010c59e80cb121e00640958b45087602147a08005163223147438b43030613e47a8879b1dae050473981b51ee206cc5cc81af036e35645018de9004633fc16f88031ade08cc1c381ad152239ec610897f1d1e25142858807050622dc2a08815079614dc1d985851ed22dec6358edf1d963b042d1803f13c222bc5688b3a8047010c59e80cb121e00640958b450876021400281b5163206dc4628bc113523a1c5a181830f362b2c76b81411ce63dc40d98b99035e35645018de90192008c27885470aaa07e44c781f50ab2144c5488d8114d635bc61082330bca2d740d68175100e015c207841702fe01bc0fc8b4501ba2d0c26b875713f62b4449b406f8ec2093435c80af115203344ab82e10c062bac5708a9f0b6a246c4b2890116a9015e7398e7b00863d044f389a9000a2c6448780dd168604ac0c184f91ea209ac6df879b15963b5c5a28de9056e0a4c5938da7054e30542e68283116e15042b28b7b18d63b7c7658ecd1d820c3c2d18057163239cc5a285951366296c3f687bd17fa10344f08b77126e0cec616405798a21d8412686dd015e1ae430288a901be255c30183a9153e24e41864023967a032c00c80c90086243c0958b45087602144f381b5163206dc4628bc113522d0c0c18acb1732140c42a89b315fe008c207817f027a13a411d80af115225ac4b28969024228cc53c80db019e2d542eb873d0bd602a2011c043167a032c487801902562d1421d808513ce2b2c5a18b19000a2e64064850313662bfc2ca859f10aa03744628183036a3dc40d781b71bd20adc1498b271b4e0a9c52d8023168a050474388031352243c06e812b09f23d445a18b3d13c2105408780931d821b74324823b0f5a35bc1c640238046010c5a281411d0e001400c8b190196243c06e8b3d01922d0c15b812b1732140c2ca859f05260a9c52d88031ab2280c6d380d3087602144f38acb13662bfc3de88551e8206d40db88c5178226a40c184f91ea209ac6df879b1dae39cc7b881b3035e37a45198a791ade08cc0e182cd06be308473d8b5d0b9a25141418807116e15042b28b7b18d63b7c7658ec10b46043c07b402380462d0c281859f10aa26a40c18057081201f42d58121115213b41d6813f025e064421683af0b1d015e5a180930dba04f427480af115216ac538812905d9008e28989a900860374462812b03062d145cc89fb060a008c05c840902a613b41d686dd075e163c639403f968a0c3c01f80f50d8a011c02b806e8253123c10f40c98086243c0958b45036a2c640db88c5178226a45a18183159606cc5cc822b127e23e455a89b3060a2bac57081291686021c67884a3109a34740648b3a82531b7427586b909e222a428988f7096e02e44818167025213fa042c8c51686060c58c8acb173206dc0da85f117aa1d1c5d889790a062e645a286b707e1006600c8163168a0d0c21d80050086032c5a1890f159606cc5cc81af167a09444ee8557049602140aa815101c502162ab818301ba0adc042829284a300640b18b45068610ec06e80430196243c5658b99036e06d459e8251043a2bbc5668a77114e08ac3de87bb16fa2c4c4dd8b2708462cec1c28a5d0cf22184022870d020d094600280dd00862d0c4878acb03662e640c185570496140c42a882b16fa278c15b808482ab27745a1831d068213b4203817e820f243c59e874f0e96144c05c849f12ea17ac62487970c52042c3e586df0dde1f1a042c42316ae0a9c1c983ac80332d140028eff0086032c3cd8ed7028239cc0da8f711bd23a1c00c84f9010a33fc16f88031ade3d044ee8f51181e35645018b3d04660e1c0d68c17152239ec5e7897f128a3a3c403850b0fe20a0c32040858086032c5a1801913ba060c4f489e7181e243c5658e73168a00140d98b99035e06dc0da8b3d1bd20214140810713ba13e47a08f5113d2303c74380dd1dfe2d0c3cd890f15963b5c0a08f711ab2280c59e89b7136a2fcc0bf8ce718e6044c5488c210bca2d740f68ec10c92201c3f88815079614dc1d985851ed22dec2f988b718be3a745a58663109a235c310865f0626199435d82510f7a11ea083c10711921c3457f83d30cb62ad448e89fb12c6314436e86b9063212e2083cb3d036a006460781b71782021414080cb168627740c1890f15962e64083885515d62a7c4b1876118a2140c05786dd09e2156406686b914d622a430188f705c2))) (q (q (ReplayFast.packedGroup 6 0x1cc5ca88b90262082429583a90b3e165411f82150e660a6a01bc00d09f22d1415e8f71006e00fc6b780430f363a1c0028de91b4e356450180d3002627cc6108e7316ba07bc2f28f4113ba3d446078ed7167a08cc0338eff1352231434d8850807f2d1401b800d057a3dc427c8d6f007d019e6df8e731b4e0d7c05a403f808627a438684bf1b7e1e6c74380051bd2369c6ac8a0301a6004c4f98c211ce62d740f785e51e8227747a88c0f1dae2cf4119835f1cf605d42e68807050622dc2a08815079614dc1d985851ed22dec2f98eff13521a7c428401f9dae007c3cf89ef1a3e00fa01bced71ab2280c0028b431b4e034c6f48043001a004c0f789f318421794761864900ce0b6c2148e731cf62d1c4ee8b45057a3dc474384f91e823d446078b3d1ade08cc01b40179d862d1c76b801680cf0014006801300ce35bc1194067967a37a41af40379b7e005e00b85cd05ee2da47658d1f1dbe2f2463582b280633a1c76b83f2804f027c1cb40179ce62d1476b85cd1d963b7c2188541102a0f2c29b83b30b0a3da45bd8c6b025a1faa009cd59167a086c089400d800a037400c8b3d0086005c0068013002a0f4c0138b4508762d0c161822719420a6c5b185cb054200c40958acd121e24a44928b4708da025c01188af06ae1dfc5df89db16761e64558858b03261eec1108ac707463092018c043168600141138b6305860f4c0c1803100862d1421d8b430306001416180dd044e0a6c15080150026003465085c30b962d8c04b809500461dfc55887bb006e058c1a1852b0b2a2f544e58a4b0172112c5634037877a22bc59d8095012e0f4c00a800d136a1c3452f84f1098e335c032810f0dba019c48784ed064e33741904031968e2b2c487882b04d63234628809a804f005c00a8013001a001400c85db19422d0a00bc0dd167a010c00b812b15de0294021801715de04ac00280dd00322cf42ed8ca3043a2d1c21b8b43165219c400e86ad168a015449f88f9073e0dac21183cf006e33841df89b70d8a00c459d8a77114e18b45f28063004e231c33a8333118629343868997010d0296599890f1252249c4928b4708da10dc5a380a507aa1eec5a2802313c2275c17540a586b20fda043c731079101be06e8055127e23e401b80270061005e00c8b3d0086001400b8acb121e2d0c1618183014a2d1402180171596243c5a1800501ba00642ed8b29010a007421d8b19127e1084037867105420a9c651891d164a021c00881530fc632742aa84f3139a041443040878876037421184210306010c1838397079a33844f68329032a021c06a8108814b20ac5588c8d06d209ac1158b6318a2026e3868a5f09e228f459c4085808602ec2ab824a80df2d1421b80050032010c00b8b4301ba176c33882a1054e2b2c4878ca3123a2c9400e8b2916322cf402a893f073e0e5c211803719c200c459d806313da065404384f7111e15543f1866315b222042d388a90e1a177437e4017802e2d1200ec2251651005e5a3843700322cf4021800500462d0c1618183002e2c6448f8b3310aa00741128b63013500765a384370182026a00bc00501ba00645a182c31b4e060c0218b3d168e008c0a084371bd201bc054806f1dfe2d0c0c182c3168e037400c8b3d10aa21f400e80010022005c1a4819b0772015417f879913ae172c2e1808504561ef43dd8c5112c611b43868551167102167b88e871b7e356450180051b4e034c0218b3d168e008c0a084371d8613e47a88ed71bd22ac41b682eb1e82282c052846d0432064c6b78601070e0b346d88c211b8e17945a6864905b61624765846316ee305463085a719cd00765a1818310aa21f4021806f1dfe001406e801905862d1c01181411d8637a405983d5044a05cc5098c51147e0a6c5b18a0d0b96170c0b8801d03060d0c48b829d0a5612745b7401d9ee235645018da701a613e47a88ed71d0e200c3248807016e007442a8b3d010a297c2d3870c803b339408989f31842007205bcf711ab2280c06984f91ea23b5c673811313e6308400e40b3808601bc77f8d59140600146d380d302823b0c27c8b3d1bd20e5c1cf8ce11d0e339408989f31842179432480b30baa3dc46b78c6106be0b6c76b84291ea23d043f88815079614dc1d985851ed22dec2f988b71dd629a422b40b3808605040028de91b4e356450180d3022627cc61085e50c9236fc6d88dc71d0e13e47a88ed700322cf40b28f711e8235bc7398c6106be0dd2054cb33077e121c493892513ae02a41128173107628fc14d85cb0b860a8400783d5167a3bfc6ac8a0301a63b0c5a384f91ea23b5c3868a5f1ade3d0473984f10386335c05b820513e6119c61089190c92201c3f88815079614dc1d985851ed22dec2f988b701662d1c74d840114b502ce62f8b5d01663a1a054c04316662494493846d01ba2d1c1df89d7004610dc4f08a4b170626dc11a85c30152066c3a382eb12f2065c4e287950b16050c150819514be1ccc44784f10a960ec42e9409b918a026c52f40c18baa059204dcb4709e213ac66b86dd0a0633c404d822b06da0f7a059c3990ccd02a61cb80370d8a1d1a00ece7316ba317c7a0801c810b060c2788a190a0501be00280dd00322d0c1618183168e008c21b85db165219c46518055127e089415382a104d223e4211839f077e014467080a9168e) (ReplayFast.packedGroup 6 0x3bfc7a8800d028210ec4dd80bb068631ec4448ce516ae3b5c0ac879b1a1223e47b889e310fe0adc15380d708d23b040028de91b4e356450180d3022627cc6108b3d008635bc6308f4106be1ffc32488070fe215945bd85f3116e39cc3fb4051807e001458c80dd0bb62d1c21b888907720ef44fd8b43003a0e7c5a2403f968a00146f480430bb635640068b4908ea014401f806504562d0c16180dd08e22cf40348c21194606cc43f8b271ee213e47a08e7302822a6c1158b43121e1e6c76b8acb1d0e2c6477f8b0d1626176c7a88d59167a37a42f28b5d00ce2a6c3dd87bd16862cf412a83bd01222cec0578a5d11421952033cec10c92201c3f8856516f617cc45b82db18be3a7413b828518662d3437d81130b8a33945838663015a019a034cb431ab2280c59e8d6f0599019e10f8a8280cb2d140218141000a37a401f8d591406003458c8b4913d62c945a180a519ca044c5488c210bca36fc2ed8da71b62371c3cd8ed708e23dc427c8f411d0e3bfc7a880b3187201946ac8b3d19ca3a1c6b78c6104e101960ba82830ae900fe5a2800516860b0c0218b1901ba176c0c1800d13d600fc4948729169211c459e8927124a11b43a58ed7168e10dc21289b708ea11dc4468a99151a2a947618d5900a23dc427c8bbb1e823a1c77f8b0d16263d446f48141004624fc1b5834f00ce278c4118b27056e095404b858d0b1602bc59d8ce513b6044c4f98c210bca192403282bb168d01960328a351ce60f9c5ae88a912963bb440387f10aca2dec2f988b718be296c2aa859f09c901964938b3d124a11b45468aa5055203c439b865480a3280c6d380d2807f2c645a38437001a2d2423a8477000a03742ed8b3d007e1ef43dd8a9b19462d0c0d989fb0b4609540488425167602bc4db89571142195201fcd59140600147a88f41169213e400684711ee200fc5a18043163203742ed8da701a627ac5598ec3168e11d423b8eff167a37a476b8051008600344f5803f15662b8476b8d59140600147a88f41169213e42388f7116860b0c58c80dd0bb6369c069818310aa2d1c5dd847508ee3bfc5868b13167a37a44bc8a65147628d45a28e730fe6050401180a5194223e443385a303da2cec672803712c62c9c41182b7012e044c2c6858b015e276c4f98c210bca019439e80b505fa1394454895f05c21a12032cf5105de1d0c32388210eaa104c45482fd09c901460288461149a29146908d6f19422d141668ce1028201bc6108ce512a217940898c611dda19241af808480a32d14021803f1b7e00344f58ab315c23b5c6ac8a03000a3d447a08b4909f211c47b88b43163203742ed8da701a63b0c77f8b0d16262cf46f48141014a339408989f31b6230846e385e50c9202a45ee806503660d3c02880b305b610a42b68b3d116e3bac776894f12e61a2430f872a80cb2cf4054873d001a010c58c8b4913d600fc55984711686029459d89b5168e008c00282c301ba176c0c18855086e2eec23a8477161a2c4c65088f910ce168c448803712c6208c04982b7012e1ca428c858b015e276c0a3874b09ca22a4190895f06460cac342897b04c601a4001882104c2019408181fe816b3bb43d9895105c102ce6ac8b3d0b0635bc63040a99d86010c0a080051bd235647a88f41169213e400684711ee200fc5a182c3163203742ed8da71406034c4f58ab3014a339408989f3184217943248dbf1b62371c59d89b51dae3bfc05481b3069e0a5402886ad05520b943d98c2d100e2d3411b40a9858603742ed8b47001a11d423b8b3d11f2219c2d189e3164e208c04b82a905de0b9405789db07921a1431b40a583060b0c670866c807f027c0068b4908ea11dc5a1803f000a176c58c8b3d08c2328406e8d21148a29345a38b4500de33844508b3b0b4e11b201fcb45001a2d245a38043167a2c6401f87d71baa1cf476b8d59140600142ed8da701a6292476184711ee213e423a84771e823a1c77f8f511bd20504011803719423384672811313e636c461085e50c9236fc6e38b4d05b610a43f8856516f617cc45b840b0f663b7c13b8ecb0a16298c747409f85862d0a042c807046d00fe5a28ed71ab2280c0028043163203742ed8da701a600345a48b47007e292476184711ee213e423a84771e823bfc7a88de90282008c01b8a3f052a328449f86ad19c201441728ce5185a253c08989f31b6230842f28649100e1fc42b28b7b0be622dc16d8b4d1b8e36fa039c8091d961162033ccdb06d500fe23b8979168a1fcc3398866806f2d1c0d989fb0b46336a006c00d169100661d28b6e802717542ed8a5e801b2d140068b43006e01cc4878acb000a00644ee803f136a155c0c182c3167a0214009865b0f7a19d41bc891d019a093428180031235004e0028b430586006406e8043001a277401b8073121e2b2c042829b05422ca42e185cb057a3dc41a1843b1b4e004c6d88dbf1b8e1e6c6f48d591406034c4f98c2103de00fc2ab880109f23d047a889e913ce303c76b8b3d097e11b438680670c523b047398163123230c42818649169a165440387f7139622dc4308541008a205408583cb133e14dc77f82dc80e72d145a38067800a0b0c00c80dd13ba0d5405d88f905360a8459485c30b9610dc2ab818302c60d741ca8389073213a41d686dd027e0fba01fc5571002060c16180dd1676)) (q (ReplayFast.packedGroup 6 0x23e2075ccd11676339438b80ea826735bc59f8b3b0e2e034a098c213148104be4038338807f10a401f856d0f3622da060c12901820802096ced7139e009201bced70852334401f856d006e146a094cce71b7e33442bc8da7182a2d0c2418750824b27ec5c7412185560a141ec4113813621d402d866c821f33442fd81d4821300ec6e341079d8639ec3fb8e8f01ba0fb42ff403f96ba3b0c73d87f7007d00b67a88f41005a1e6c2c0410586aa1f3a081c45b182e37a41178cc11ab203de10980f68203172466280f4807f3a3c01f40fd866a0cbc33c40fb859627ec14840f79b4e1a4200ec19d003903d63b48d0a81e3145421840dd9dae10a206dc05b10e9035e1e283c713f62b9a06ac77514d62c443a340c98e4a288406440618c06018433c40d399a233940498718819f0e0443040cb8d26211c5f440c9943e1c92060ca6705a902e605c8b3a817f0d5456940bb8f92249c55740b99172114c03d40b7833a0d0c02f80ef129902263bd8088807f02c438d803e816b114c333403780aa22da00bcecd1dbe10c401b879b002d02ce07484530c9502c62c88025885215b40128613116d02a637985e70d1d029659d81330249027e0748b4e812f1fdc76b857481273344560409198de25141d389c2811f3a1c6108b5d05b6317c5a6808785ee27ba042c4631d9501f66818caa802f3d0400b406f964218ea02ac7a90ade253a022ce73094d00b67a08b491ea213e401640379e823b0c7a880368087172465e8a6918221d9a01fc4291d8600942b68ecb116e142c16f894e806f3b5c1c54017901215046358016805b3b0c01840259dae10a476f84310ad900363ea89f2800b2d240028b4305860034151819d037a089c5b38025168a2eac23e830f02ce2d1c5c686cf144500960028b4305860034151819d037a089c5b387bf168a150c49f87cf004a0f3c6708b4715b22cec0a88618803b083c00cc2cb0ac1005e7a88b491e8213e42b3400d808600645658017001a27ac0028aef043a243c5a1822b0f7a1eec5be82c301ba22b451f801d005a00741a18b44805b1c345a48b45025626ec4f5821d0876108c59d8b43167a08ac6908b27136e2d1421d890f159a2c4c10e8aef14ee229c1c2862d17ca21840228106804f134c26a401d800a010c0068017003204ac5a189eb15962bbc4878b7d043a08ac1618a3f035e06cc00e80dd159a2c4c59e8d21164e22b44f18ac30f761ef453b88a70e1a2d24289874b168a023c0ac89fb00fa00b44538a77121e2bbc565872f136a1a7433c82ed0c9e24cc24f873d004d00b659d802d136e101447682ed00c60f6c07d8bf8805b03f44384027903a1ce200ec0dd086e22442d1802d15920d2a00ccb49003205140138b470086005c21b8b3d01ba00344f5801d159a2d140118929130a0cb4493846d03f500760138b47086e001406e8019001a176c0588b4302b20ef44fd801d073e2d12013cb470086005c21b8aef0032051400689eb167a230c4648b4515fe00dc00c88c30086232457f8b45002e229c53b8b47025610dc00280dd15de051400689eb167a176c0588a4d0a0e01543fa83bf013e27ec4638a3f017e2d24013889100c6016c4f688ef113a2cec48480870d3900de64c87d1006e2ac43b8874714120404362401980322d1c00b800d13d62cf4021800514ee297c28e851f168622b4115803782562bbc57d89aa80332d1c00680050bb62c6406e8437003222240ac83bd13f62d0c43f8671003a23e41ad8105152500665a1801714ee001458c80dd0bb62d1c5a2805500322cec64f8063006e11fc6844037967a005c5a380050bb62c6453b8b43168a2d2406e805500322cec64f80630e5e26d40118aef05862c3400689eb08ee1b540db81b313f600dc3a588910b4602445248137015e261c57f401981ba095467088f910fd005e5a48b45008600fc00689eb0032005c5a1890f16660b0c0c180bb0cda2cec23a8477073e2eec2ab8acb105613941b48ab104561d846288c8d067e10ec021807d0636243c1358b430586155c033834311e2040c12c825317a60d0c5c184270b86112c1be824916a501a662881790499019e22885cb092900665a38017007e003400c88c311922d1457f80bb0046097200ccb45168e003423b8b430586005c59e8471007e27ac52f896f0b46219c04b89db11d2238c04880af0c060fd404a847511f2060c21b8bbb0aae0d0c0118a09177e124c00c83a900ce247c5ea8d1509ca040c1ca81fe80cf11dc23a833f0cce0e1405c40179692005c5a240658c9200c200bc043028200342388f7109f22eec00b8acb168627ac01f882b030600141618e871ea235645018b3d1bd23b5c3cd890f15622ccc135836904560294386876118a239cc59d8ce514be02bc4da811309e22a442728d6f184222a463085e516ba19bc4af8b4b06be31bc73d88071d1e142c14188b700ca3bfc7a08541102a0f2c29b83b30b0a3da45bd8c6b1dbe3b2c760868d126a2f2c3e2899e80cb010c2f98549102a0f2c29b83b30b0a3da45bd8f40802f005c5a24051987205d200bcb49000a00345a18b4700a233946ac8b3d08e200fc6b78c6100863b0c0a08de91406044c5488c210bca19247a08dbf1dae3dc427c8e871ea2369c1af82db085239cc73d801680a309546708866807f2d140028b43163203742ed8051007e) (ReplayFast.packedGroup 6 0x1bc7438d6f01262cfc109810318720c0c2f280511b7e2d0c6d3813316922d141bf8f710b4e243c1358bd31dfe1c3427c8acb156208ac7398e7b180a16440168ecd0c5e356c143816481330264541408f932a26a44628c4f131901be01a890f16922d145a18acb167e0b0c2ab82c919f201bc4f58211041a0b0c2ab8067033a060c5a283431596243c1c483950fc6138c55a8595134210e40e6886080df2ac41a18b4317aa08ac59f82c30306155c0ce8c8d00ce082c6288cf913422ce408885970422073c0e68169063607dc21c837a80db2cfc0c186b280af049459f405581d22cfc5c787db13f5014e4c88898808f0294371403596862d2427c8b411e82015c7618b471bd23d445a28cd10a9e2cfc6b7837f00e23dc46df8a91060630840478047011e37a459f8cd10a9e35bc0388a9118420c0c5a48b4506fe3dc45a1818300ae0b1427c8b411e823b0c5a38f5100de35642bc803513d62ccc336816b0366016c2f284c70c9213c452f88c51dfe39cc0bc40359ade33440378d590af237a459f854f00e22a4461083031b7e2d245a2837f1ee22d0c27c8b411e82015c7618b4700da038c0a885e519ce19240fe8dc70b060b6c06e8ed71b4e00d2023cb3d1ab614e400e88d3042615e46d38e870bca06b460a864905b63b5c06e803d13d61b0c23388b70a8220541e58537076616147b48b7b18d63b7c7658e731a4500f65a48b3f0d322d1c0cf85a3003a14e40c182c5061e10cc599866d0d8605c45248859191a08ac50b85a9007900d67438cd10af23b0c5a38f511ce639ec2e68ecb01e23b7c2a08815079614dc1d985851ed22dec63587eb1dd63bb402a876707ea25dc5b886da80332cfc16280e900a600d400c8123081a011a036cd6f19a201bc6ac8579011e37a459f854f00e22a4461083031686060c5a48b4506fe015c1628b47061e2d047a084331d863d44599885502d6179432480db013621641af81af036e08ac3de87bb0e8e05cc2d4870d0a763bfc4f08bb100da18aa06dcec31bd233442a78b3f1ade01c41818a9118422d1c02b8b4916822d0c0478b3302d61794324806f1ab215e45a2837f1ee213e47a08f5102fe2d040478b3310aa2d0c59f818316922d141bf8b47061e015c0748433118a297c27884eb147a06241dc83bd082e27ec06d8cd8831313dc59f8183058a027436e80c5005e1f4c4d382b1175d05fe77f8e7302f105ae59f8183058a05ac5c783550b5227ea037c08f1bd22cfc668854f1ade01c45488c21060636fc5a48b4506fe3dc402b8b43058a13e45a08f411d862d1c7a88539003a234c109819d02c6369c74385e50d8605c46d886491dae119c6e3880701360544673810f05b622dc2a08815079614dc1d985851ed22dec6358edf1d9639cc73d8e8f0b9a01bc285409b9492060c42c8bd5191a08ac3de87bb18a2026a047cde9167e33442a78d6f00e22a4461083031b7e2d245a2837f1ee22d0c27c8f4100ae03a47618b471ea224a448f80b51dfe3a1c2f2864902fe3b0c6f48cd10a9e2cfc6b7807106062a446108b45168e015c074891f125202d42f286491dfe2d241bf8f71168613e45a08f411ea2023c73981631ab215e40bc408f9d8637a4668854f167e35bc0388303152230845a28b4700ae03a448f8929016a17943248eff16920dfc7a08f51011e35642bc835f02e505fe59e8d5b003a084c2bc8da7035a305416d8ed701ba17fc3f88ecb102a118c1e58b770a6e2da42d083b282f33a1c5ae8031003e06b20b1c47513d62cfc0c1819f02c61f3c47c84cf0b6105ce7b884f91d8639cc018408f923e3bfc5a380e9125202d46df8b49167e0dfc7b884f91e823b0c6f48539003a1b0c6d384671b623b5c6e388070fe2205473983cb011e0c42071c2c512de2cfc5c788d306aa06bc59e815101c505c659f8b4716920c3c2198539003a067c34c85a3009505be028810682db0b0c1a18433033a02dc40f88f903be06f20b5c1371691059659f82c3033a33e40e881bc80af2d046688b3b0e2e339402b8d5b0076276459e8de902a6153c5488c21060636fc76b8ec31ea22d1459f813d01ee39f43ff8da712fe25145ef80dd16923d0427c837f1ee239cc7618b4708de3b2c0788edf0a8220541e58537076616147b48b7b18d61fac7758eed0ece0fd44bb8b71187d015e02b8eff167605446f48cd119ca1c5c0a9854f152230841818dbf16863b0c7a88b45167e35bc08687ff0c922d247a084f906fe3dc40b281631ab2369c09987c11cfa2f7c2ff8ecb1ce611ba05fcb3f058602fa0b2cf711ea2155c739803080af231459d89b5123e1a544c6899902a2015c5758ae113221a1c7618de919a2153c672871702a60c0c5488c211ce624643248dbf16863b5c7a88b45167e35bc0868e7b0fee03745a48f4109f20dfc7b88a5f09e229cc4c581631ab218c42378ecb01e23b7c2a08815079614dc1d985851ed22dec63587eb1dd63bb4534876712fa254c5a58bfd071e14b20b1cb3f033a14e467c81d1039626843c18ab082b3079466341558c3a21ca0a9c3fb167d051e053873482872d2429c86c281ef084c6f480f680a33a1c0284103967e35bc0814141967e00740cc40f781ee08ba09fcb49167e14e400e85d882632cfc6b78130827b2cf459f82131ade2cec38b8ce51ab637a46688da7112504de1aa8b9d12de)))) (q (q (ReplayFast.packedGroup 6 0x35bc2bc84f90a7e2cf40128e871bd23d442a78dbf15220c0c61085e51b4e0d7c0288c391ce639ec2e685911dae00fa01dcb3f033a00ec165801d0042176c5a28c0f163203a4351819f052a24844fa806d144634745928b4302ce215421f8183127e10bc5ac8b490a7219b418286dd195212f443e86b90aaa088c18c814080db2cfc01d80210bb603a45a2819f16322d1c02e843f1685011674386311462011201dcde919a2153c6728b3b0e2e054c3ac806d1ab600ec3c68c21004a0f5c2ae85e513b22cf401085db167e03dc028813d1cfa3a1c61c846316323bfc7a880831ee22d2427c8ed701623d02041cb4506fe2d22039c349069e3282036cde919a2153c6728b3b0e2e054c3ac8da713e630840128e87168239cc5ae81ef0bca2d0c01085db1ea22d1458c8eff1b7e2d247a08b3f1ade04cc08684f906fe014473d8f71180a164476b803e80ab1b5c02240259686009402a80210bb62d145a48b19068600940598b4716822b2c3908bc31252198c21e87ad088e16943cd8ec11686369c77f84f91e8236fc6f48f5119a2153c59f8d6f00da234c15c8071001a3dc46ac8b71060630842bc835f182a1ffc5bb8e730c9239f43fb807280ab234c59e40259b4e00845a48b191dfe13e47a08dbf0bb637a47a88cd10a9e2cec672871702a62a441818db11842371c012879b00aa3b040418b3d1ab606ac0758f7112221ffc3248ed7100e15b445b8e730fed020e5a48cd11bd200842ed8b431b7e3d045a08b191dfe0154760854f19ca2cec38b815306062a4461080251ce62464324879b011a3dc404740559bd233442a78ce516761c5c0a98a9118420c0c5a08da7168a00845a48b1906863bfc27c8f411b7e2d0c1d385db1ea200d40078355167a356402a89d901d63dc4739835f123239ec4bf8c6f025a11bc6b787c0804b37a4668854f19ca2cec38b8153152230841818da7168a00845a48b1906863bfc27c8f411b7e2d0c2ed8f51168e3b0c01a800f06aa2cf46ac80551dae27640758f7106be1ffc3248e731cf61fdc06e80250ada11bc45b808316ed023e27c8f51167e35bc0868096811b2d145a4837f167d01ce237807280c3077c0f0837080ab06ec0af4039816e3282007c343006a10cc082800f035203bc01c83910c960e0c393403581da141a010cb41167e01846f48cd10a9e00d40108d590a7e0c0c5488c2100aa179459e8dbf1686243c1358b4909f23d04565879b1ea22d141bf8f710122339c76b810f0486023c77f8e731ade0232087ced7167a35645a48f411ce600d4487826b0e1a2b2c0488ce71ee22d0c0c182c51bd233442a7853f06062a4461085e51b7e13e43cd8f511ade023477f808f0002279c5998bd50be2323452f8c510b6213c44fd8112811b3a1c5a28cd10af207f46e3858300a230e44038e7b1d1e1fc40468815079614dc1d985851ed22dec2f988b70b220eac28540919686060c2d381510fce1c345588bd514be0e6c1158b6109e200042d8811713f621d2030cde919a2153c01a80211ab214fc1818a91184201542f28e87167a36fc5a1890f04d62d2427c8f4115963d445a28b3b19ca27642d38bd3136a05443f381fd0e1a3bfc7398ab117aa0e6c6e38b5d045622842c181750f8a2cfc161818306fe1d847b880af00622ed44af4055806a00846ac8b3d121e09ac0308e7301223b040918b43006a243c02a810f0002023c77f4123806a00846ac8e7301223b0459e890f04d6169c5e98eff021f37a4668854f0a7e0c0c5488c21123219245a484f91e8200d43cd8f51168a2cfc6b785791dae201c3f8881502060d7c3fb409196920d545a1806100aa2d1403080351686114c0748b4906aa243c13585a717a6199c1de805680c32d146f4803519a2153c0108d590a7e2a446108303167a36fc5a1890f04d62d2427c8f410f363d4459d8ce513b21c5c2d38bd30c2a3bfc7398dc71232160c73d897f0122043c01a8021167a2cec2d38b3f140e2b2c558822b0b4e243c1358b430586060c4da87e70e1a2bfc45087c5126a0182087cec10fee20243f88815167e040e5a484f91e823d441bf8f711dae0c5a03fcb9b0f8501962f2806480df0d3c429402d861e10cc0748539103e0dbc49f814713c1008601a890f04d601bc08189e7011e3bfc4f5802d1d0e36fc5a484f91e821e6c6f48f51168a33442a78b3f1ade0dfc038800d1b4e3dc476b8303184236c42f28dc70042339c0a88d5b02622444739808c804336fc59f8cd10a9e35bc0388b431b4e36c46e38de90606003461085e5168a2d240cf8ed706fe3dc434c8213003a3a1c27c8f41006a1e6c7a8810f00a230e440387f1102a0f2c29b83b30b0a3da45bd85f3116e0b6c1418ec108c60c3c0a185a302460084116807f015a089c1ee408d96ba05d473d8807180a0232091cdbf168630c41d482cf16ed040e01680351686243c5658b4516662ac45ea822b0135036e5a18183033e16c43e7409b96860b145a48539167e00740c1819f0b62314433687cf0dba0c1435c86bf06320ea2016cde919a2153c01a8b3b0e2e33940a9830300de2a4461085e50b4e243c1358bd31dfe3a1c6df8b4909f23d043cd8f51168a2cfc6b7821306fe024c6d381031ee2014461c802d02a2356c09e8e7d144a16442c08ecd1ce618ba016cde9006a33442a78b3b0e2e33940a98a911842) (q (ReplayFast.packedGroup 6 0x153c59f8d6f00e21d6401f8ce7003a356459e857903fa1e340108b4900762d1400b8eff08660dfc3908bcf003228045a180171dfe00845a48b45167e0dfc58d803b08661c8400e8b3d007e339c6ac8cd11ade15e40fe854f00e21d643c68bcf00320f5c2ae8183108a1ee43ba82cb0cb213e47a8885f000e11ec493865710f219440578037007a3b0c56587b11a3a247401581e516b205ec5b083a9127e2b6a01ecf711e822c6c7398064806f36fc6738cd1018100ae0c1891d06f22d8412382bf127e097c21780ab0c950066668854f167e35bc0388759007e339c00e8d59167a15e40fe878d07ae15742f28e871ee200845a484f91e822c6c01d87b91ea22d145588acb1ce63b0c5ae80650c92007c28d80f9006d005e59f80210f72007459e85ed000e1a8448f8b43168a2d24187884500762c6c3ba82cb0cb200fc219837f0d9623144d48ed7003627ac23d80e307a6195c1a28651002e14ec51989c911da13dc4548955009a21744fd80191986027420a8409008d005e74380210d963b0c668854f167e35bc0388759007e339c00e8d59167a15e40fe878d07ae2f3c2ae8e73123219244d486a1123e2c6c462898d133226443ba8bc11ee236fc3dc85ed169213e431a8a7917c2369c01e8abf0a6207c4343802b0a36143439e82db1cf611bc5298bfd002d00f645f8379062a181a00dc9a900421a8448f8b1b118a26344cc899116922d141bf87b9167a17b43ba8ab110d2006c3c18167005500760108b4900761ee45a28539007a2d1c4878acb15e230dc5a1891d03ca2cfc5a1818305a621143dc801d1a3a2d644dc8140807b2d142198b3f0076067c0108b49061e14e458d88450f7219640ce82cb003a2dd401e805d1686060c34c87cf11f2168c04a80e1053e04d42d484ab0dba123c5288455139227ac1b68b3707d212c41d481c70ad6085a01eccd10a9e2cfc6b780710eb200845a28da713e60f5c10980531ab615e408f855d16920dfc7b8803b003a14e401f84f91e822c6c7a8891f1ce624645a18dbf0252234c76b80511cf63a1c365897f1d1e3b0c01e874913d61b0c233812f1d96142c04382d880a72cfc0ce8b450076067c0108b490a722c6c3dc80530d42280402e8ab10f0605840ed83970efe01e4072405380421dd401d8b3f003a06745a2819f16920c3c29c8b1b0f72217c003805300ba2d0c3e788f907a6025409a847b0dba076c1b684b080a72cfc01087b91636217c003877516922d141bf830f0a7200ec422891f1686058c34c88c513521b2c5e080d9131a05c401e89911332217425f860707a6195c18f89e10dc500fe0108b1b007621143dc86930b4e014c59e828b0dd6023c01087b91636014c59e828b10c600ec42d8d6f19a235642bc8775167e153c0388a910eb20f5c5a484f91e823d445a2837f08663dc40a88e7301aa2ac43a387fd15962afc5328ec317da104c76b80911636247c01f40919dfe1c8474388030c92201c2b688b718be2d745e78da71b61023e5a3890f0fbe1874622405380422d0c2d38693167e2d2458d803b0f722d1429c819d011e008401d8b43168a10cc59f819f033a0b4c5a486590d322dd42d1873b012200845a18b3f168a067c5a486990b460c3c219818305a6169c3498b1b108a1ee448f86cb00a600f441f89eb097e001c0b888131492207c4d9893f0b622782048c05d095623e42268455167e2d0c08c811d16c20bd42ca8ae4811f2d1c4878acb15e209ac5288c45123a1c343bd86290216026c1368c8a81072d0c5a48699010500ee01d8b3b00422d1c48785a7163609ac61b8c4513ce0f3c04780210f7200ec13d8b4516922cfc58d8b3b168e243c2d38c4506fe3dc427c83cf186e279c7a0826b1d82334438b8ce502a6153c548875907ae36fc6d38db11b8e04cc28b855d1ce624643248eff0f3635bc7a882131dae201c2b688b70fee146c32a8d5a811f195459e403b80763bfc6688b3b0e2e33940a9854f15221d641eb8dbf1b4e36c46e381330a2e15746b7808f00422d245a2803b167e0dfc7b8865908663bfc27c8b3b16862c6c7a08cd10e2e33940a9854f15221d641eb8dbf1b4e36c46e381330a2e15746b787b91ea2084c0ce8699001e3a1c2f280831ab6146c0288c391ce601bc73d85a31d1e3b5c21081070162189457881e90a15023e59e8d59040239cc046ce7b12fe1ffc4a280210f722c6c145886310b61dd45a48b45167e0dfc27c8f411ea205443f380d50e8e2ecc5328ec308260b6c76b876d0205020e0108b4916361a4c42287b9168a0a2c3ba815110c62ac406a874700de2afc3bf8a650f16123c335403b96922cfc5a2803b1676008458d891f16922cfc2d387b90516001c42d8863108212fc5918ae1007e0dfc5a2403b967a067401d806d967e008442287b916761a4c58d85a716922d0c1618b45061e26b448f84330d3201bc2d18053107e001c1fe819d0a72060c462867d1322266400d89eb097e21ac05186c10d92207c280830d139224fc4f080af09f602542d584c11671006e5918c5300361d1a029c91f16362d0c3bc877b08922f4c25f80f300020f8447c8857072d00fe3ba88c50e8e014c33e403b869a0d42010c021168100966688d590a7e153c5488c211ce62d7459e8b4518be13143d740219e8200845a28b490bb62cfc58c8eff06fe3dc401d8d5919a2) (ReplayFast.packedGroup 6 0x5c62b85b302b62784239819f072e0bfc0c1859b05a6314429c83050d7e0ea40208003168e198c48787b9159618942da807e8037005c5a18b3f0b66122c02b4017802e2d0200cce8700a9005e00c8b3d167e005c2ed80210f721dd400f802100322cf43ba8d6f19a235642bc8b3f169213e47a0854f00e21d641eb80170bb621143dc8f51168a006c0a285211ee2106c1a18eff1d0e00744f58a0113d2054442f8ce7000e0a240fe80d908f61e3430583d30ca22f3c4f0855d0bca3b5c3088e73006e1ec40b7401d80322cf4668854f167e35bc0388759168a008400b801d0866006c2088b49061e1ee42ed8ab10b8e05145b687831b4e27cc6ac85791b622f3c5a185211ce60f5c3fe848f06da2b2c1f4809d1d86297c278841b1dfe0d0c7b884f91e8221147a8828d0b86172c4e38ca70432019460e812906de1a4c14586eb1a09007e5a3890f14a230dc5a188551402060c42f800704fa02bc120847a803b005c00d8b3f00322cf46b78cd11ab215e42a780710eb20f5c59d8ce50e2e052c6df8a91083615747398eff0402023200dcb45167e2d241878021002e1ee44228019167a1dd41478d6f19a235642bc8f410a9e01c43ac83d70bb600741658433003627ac500885f000e0a245a18dbf1522060c23d81510472249c32b887919ce02bc0fe87610b562f3c42a85950aba29441ce8e73003e3b0c010828d171e339c59f8b4506fe3dc42e585c309f235bc2ed8f5119a214cc09d802b0a66103c20b8497024e05340d38b5280573bfc1008064803f32c40c786e3080e029200dc0210f72005c2ed8ab115963b0c59f8b4906da006459e801d168a0c3c6b78cd11ab215e42a780710eb20f5c2198b431522006c01080170bb62d244348b44803739cc56d87fd00360a345c7401b9d0e006c01080190f72005c2ed8ab1168a1e0c3ca8b3d151e2cfc5a1818315962114165869305160a2437586e31992123c4948afb07be15c44b18cf1031a21ba00dcce703fa2f3c2f28649004200647398b3d167e33442a78d6f00e22a446ac857919ce07f45e78b5d0f72005c2ed8ab115963b0c5a484f91e823d445a2837f00363b5c7b88eff020e007c094401d80322cf459d815100421ee400b85db15622afc5628b3f16920db459d8b430306006459e828b10c6216c00382890d262d141878775108a10cc00e8021002e176c5a28869169100763c18a8f02ce1e5c38483611132262c4d28cc909f6215457d4019967e2d2400b85db00422d1429c8019003a2d1c487826b14a22bc461b885503ca279c1a4834f00562cec14480da8057169c32a8046803b00745a28b49061e006400b8021108a1ee401589eb168610642088349069e0a243e780a701c2123c09f402b802e0064290801d167e2d145a4830f028a14e42ed80210f722ac41b68acb0f062cdc0b08b4303060b0c2198411069e27843bf809d07d20f4c03c80ad0c7a24942248a5509e21af41d4818d175207040e48202803b33442a78b3f1ade01c43ac8b451b4e27cc00c814504262d2429c84f91e820f5c00b85db00423d4459d8ce501261c5c34985a7069a3dc420d8343023e3bfc743855d010617946ad875100a200744f384bf089239cc314881304ea078c76b8af1020d007659f821319a2153c6b780710eb22d146d389f30126047c00c802116760d0c1eb855d0bca1c5c672834d002e1ee40418d5b0ea2014420d8eff1ee22d2427c8f410bb63d445588acb1d8639cc0184019967e2d145a48539002e176c0108019009a2cfc00b8021108a1ee45a182c300322d245a28539005600ec4f58143003a243c3318acb051a00f200ecb3f169200ec4f48021140227ac5a1802b002e176c42287b9058600645a28539007e0a3c41f828d051209d42e18171000e29242c5801d124e292c305870d0fde204c0f3404d968e243c5288af1186e0794023c8450f722d0c1618b45033a1df4144850912c500fe5a289eb028627a44f38b3f1686067c2198b49061e060c29c88450f721dec0d184490c160f4c32b830d139200f45248b350b460e5c04e804d0986031201ecb430306247438187d902ce2d640ac403b967e00ac5a28b490042067c219830f002e176c3dc853915620db45658783166e05842d1809d121a0fa2015c0211676169c5a28b49061e14e4219802b13ce27a403e837080572cfc5a48b4500421ee400b85db16760dfc0368eff1ee214e40ce801904ea07ac6688ce50426369c6ad8d6f0e2e1d442a780710eb215e460b878d07ae1dbc2ae8b43058613e47a08f5115620db456587831d8600ac739806480570584219830f167e060c1ae805f0142168c0e482b10e4d006659f8b49168a14e400b85db004221143dc8b43058600ac59f8b49168600843ba8b450a72005c2ed88450f720c3c01d801901062cfa01dcb3b0866067c01d89eb1402217c00382890d3211ec2d189270cae21e409f80af003a02642e3403b8f722ac43c181dd06e100ae5a3890f186e294457881e5051a0a2413a89630d8e26e468e401d96862ad448e809a80332cfc5a2837f1691005e0108b4909f23d0458d87b91ea22d14668854f167e35bc038875907ae00fc673801d167a35642bc81fd0f1a005c5a38ec10f36243c7398c37179e1ff448c8a010c92217c003827b1dfe0dfc7b88ed7100e15b445b87f709c2194401b401799a2))) (q (q (ReplayFast.packedGroup 6 0xa60018b43058627742f8819d132a198c5a28b290d5e274c6578d0300fa100a006cb47121e2b2c00189dd15de2df45a2800d068601ec4268b3f0cc62d0c0178b4300062bbc5a3890f15962774006807b109a198c2d38b49005200ac10e806515861eec02b8031114a3124236868f0c3a05543ef884b13360324392873d05f21e5c5328301058100c67608b470f3637a46688d6f00ba153c1818a91184201ec73989191dae321c00189dd005608743dd822b001a2d0c59f8b49005235642bc85a70e2e36fc4878acb15de2df45a28343074e213477f86630cf21eb40d687f71e8222dc3f885f300a6172476f8c0d06a618c46728a770fce297438686a3106e312437886e50a2625d4371402f967602e4074845317862fdc2ad8bd712d200bc10e8065158608ac41b80fb0002312430e81550da20b4426e868a805f08a406b402b968e2cfc0018aef114e2974057802a8053169c59f82c3121e2b2c0018aef16fa2d141a1819d15b200a410e822b134221dc0e88697014205f401c8001060a31240368060805306745a28029006219a401c84470d2e0004017400d80f62d1c3cd8eff19a2153c6b7805d0eb20f5c59f8ec11bd2000c4ee8acb121e2bbc5be80791ab215e403f8b491e822d0c6df8a911842003401f8ce71dae321c73987f100de04340d68cfd19f6299c39182d480df3a1c16d892b116e17cc02985c91dbe3034090806e807f000c4ee821d0f761ef4386890f15de229c53b86630e5e327c624823d14ba19e401f86e1125e1b6203fc07f16762d14074890f1596000c4ee8aef16fa2d0c11480d7095626dc2ef80af005501fe00188a715de2974057802a80f72d1459f8b3d00f602dc1a1819d168e000c4ee8acb121e2bbc5be807f043a2d0c11589a1165203b45a485390aae1f3c67c8341060a07341ff407f968e000c5778b3f167a2d0c6238b3b000600ac05788a714b901f629c8b4880f72cfc59e807996860b0c001819d168e2774565890f15de2df4038821d04561a8c43b8b3b01da03bc3978c4900021f3c5a44071921e2b2c00189dd15de2df45a182c3033a198c5a28c470c1a1ed459d869701da03bc356872f136a2d2429c883d005231a403986e30e2200040388aff05f501c6174889e80df2d1466880550c1e3032036c44702a901567438084809f0154027829680873a1c0214053888611e402a854500a60eca032c9dd16262ba455c405389f2013a018c5390452274c0ce802903be31a40398a2e802f2b2c00189dd0b4e2c6438787bb17a5000e0018017090a0d1a017c155073500ae5a18229058631e2004c343168621dc0768a29110606044ff815d037a31440ec81d706e5000e00b85d1167e000c59d871719ca33446b78093168200c4015884500de2d2403c8693168e01947398b430586005c48787b91a3a2a9c3048447005e3a1c5ae854f02a61d644f983d70aba24644cd899d0012169c3cd8ec109f23d0477f81830b363d44114824d1dae20844138829190e2d5452987f114e6317c40a88b70be62dec02780531eca24142e48edf181a24ac0368a07064901b659e8d5b0426146a017c01708e62d0c59f81830b362d142ab834315fa08a4281802f019d00ae59f80171686166c5a48473030621f40378b4504520b0c126807d000636fc6b78b3b0e2e2cfc0378b49168201e45a38da700563344672809300da37a44888017168608a47398b4508e601fc5a18229167e0b0c63c834315fa01ec038407f9d0e24ac7a884f91dfe3d042a781530eb227cc1eb80310aba1ffc3cd8ec10fee1d4c3f888150586169c3f38ad90736000403f8d5910ee2e24514407f9ce613e47a887c103a62f242f98b7b009e014c7b289050b923b5c76f407d967a21dc4e9819d171214e404080ef02220a940c380730eee16e441e855503e606fa03dc39300f501e600b806b168501c65a18b3f058608a42ab848b19a627ec045406f80062cec00b8b4316922b440358b468013218c004406d82a60ab202bcb4712ce03f4264405380a6015c2a240679dae0142032cb410f72189202fc553058e019a02ec54f00e22cfa027cf69009d015e7b88c1280ab3dc41e540539ee21912028c805085101363248428808f1d8c4ef40418ec63b3201fc6ed015100f6184822c80772394340403182a6052a015c0d3167d00862e8809e803f01bc5a2401d844a0692008c01100b9005600a80e08037176c55b400d8aba1792005cc2103de1792001c0171686000c0358b4880072d0400b85d1168e243c5658b49167e005c2398b4300160b1411480e916ca2cf45c988ab168e198c5a285b3190227ec06b89f7035e278405782ff0fca087c56f8bd9115216dc571800315461412005cb411686005c11480170ba22d1c5a18b3f05a6005c63c80af048200744228acb0cc61ee43ee87370e1a2c6c32c8d6f16923d0436585b300162c6c3ba8017168a06840ad8c570f0e1e2452b89e114021b4a005cd591ce62cfc668854f00e2003400587fd0af2005c5a182d313ee21145a38acb0cc61ee43ee8167121e060c2cd847310fa13e477f8c79015e3b5c628801b1d0e1e6c7608f51168a347412d882704ae283416a811f16ba179462f8c6f116e17cc00f81291cf63a3c2858ecb1dbe03fc7b881b9069a0b5c0d88777085e15fa00fc9b5019603344ea401d968a2cf459f8b491686) (ReplayFast.packedGroup 6 0x2d0c59f82c3001a2d1405b80ed0011003e001800b1996000c005812b0ba22cf45a48b450a72000c005812b001a161c5a18b3f033a19a40388433083a01dc460400b801a000c5a28433009e27745a4830f00160d0c00780130bb62e145668925124e292c2368003168a29dc1c282730f29004e5a2800b0686003401a8b3f002a0ee44fd8b431692003c0b6800308660c3c16185570306017c05f813712de271c66b847706ee06f408d80130742165c628859509962b1c4e5858d0ac5004e0098b44802b00345a2800b16862cfc5a482c30686122401a835513f60e641ae401390c21e540248535056a0aba007c00d168a002c1a18b49061e000c02789dd08662cf4319800f0bb62e1456683851495003e5a2800b169200345a1800f1679002e0068b4516920c3c001804f15de27742198eff1ce62cfc6df8b431bd233442a78e8714ee002c2ed85cb0b862b3448783bf124a249c7618015002611b437f8145119209cc02c8f410f761e541ce8d6f1dae02741f4805d043200440c68a91060635646188c210af224646d3835f180e30543d7802f16ee1fc402a80f11dbe17cc0128044802b013c00189dd0016176c566800d077e2e145a48b43167e0b0c5a28b3d033a006400d8145127e0d240de8b3b003e06740018a7716860b0c5a2801d0f9e036c00a807509b222546598cf9039a00b200dc04f0006277400585db159a00345a18b3f167a0b0c5a4801916762d1429c801f033a0efc1878433103e2d6c56d89dd0bb62b344878aef1686009c11582270036219c0254027968606f40e682f519f2045412240258b9209940214019968a14e400189dd0bb62b3449283bf121e229c53b830f15de10cc5a1872f0c162bfc1ea839d07c202741f48011028a24fc4f088f300ea148c0138cee80232b6c48686dd05c5002e00188a71d0e2d240278aef13ba00345a284331dfe39cc5a18b3f058636fc6f48cd10a9e002c0158d590a7e2a441818c211232006459d8ce701d2004476b8029077e0ef44fd887f19b227d4338893f1b4e00cc02d821d15661fd42178423110a2fe476188c708aa05240128f41009a1fc46b7803700de119c77585ad01860f4456384d1094900a65a28b3f168600640068b3b002203a45a4800b109a000c4538a77061e277421982c300522b2439d849111f2336452f88f705c21d3c07d8513162602b400a848f00062d145b085ab004e132c06884bb138212da00cc00d16862cfc0278b49001600ac4268003114e29dc4ee8b450b4e26d400c80e9002200f41df83bd0b7a2b344fd85bf0dee33644fa8c9f01ce1c3451d8d0305e617a201ecb45001a03a421989b500061cbc42688a714ee2bbc4ee8b4300522e0439d84910b7e23cc52f82e10c5a18e41988aa5151a1cdc39881388033013c0058d6f167e2d2401f8ec3136a000c38b8de919a2153c0068b430056356429f8a911842229c7438aef1dfe39cc6df8ce513b204243d78019077e3b5c463800313ba2b345868b131bd233442a7853f06062a4461089191d0e2d746df8ce502122d0c4ec85831256019c5a28da701d63d043e080570fe203c476f80468033013c59f800b169200fc761800d1bd233442a78b430056356429f83031ce62a4461089191d0e2d7438b8dbf19ca04244ec87af0b0624ac0338d6f136a000c4538a7713ba3bfc5a28f410fe200640a28a5f05c22c4c5868ed71b4e03ac3e0805701e23b7c2f980530b92010c13c87b28033013c59f800b169200fc761800d1bd233442a78b430056356429f83031ce62a4461089191d0e2d7438b8dbf19ca04244ec87af0b0624ac0338eff1e821fc45a28433005235bc00182c3006a10840c188670082089447c827f1b4e00f43f280eb09b61f0466b8055186203c400c85f300a1010676b8b3f007e3b0c0068de919a2153c29f83031522308448c8e8716ba1c5c6df8ce502122d0c4ec85831256019c3f88d6f136a169c001872f109a2d1418789dd08660b0c0c18867008206dc0d789fb007a00043f28aff0736137c17587370bd2314439f8b13161a062c3168b6b0c622a3402b87dd01e23b7c32e80468083219c5a181830586000c5a2804107aa328401e87e509b6137c66b806880a303d402940478be6010c0294041936a1cbc53b870d0c72327c0578063048a131a015cb4508660b0c0ce801f00c22cec01589b500c900ae40f802b03be0ee4674402b968a007c0308b3b136a169c001872f0a7206744538a77061e277421982c30c66207c21081df0d2e0a644d088f9000211b41cd85f70e6206140e2806311de33ac015400b9692013c0068b451dfe39cc5a18b3d003e01847a08ed71d0e37a46688d5b0a7e36fc59f8b3d1b4e221407589111256053c5ae8b3b0e2e33942a787591522002c1098041027a18bc76f80470816040402885f30a82014a032c19d0586000c5a2893f1a1e01cc0de806303a20d9a030c0e9002210fa027c00d168601ac5a440098ba22d0c114859b078220e40044045888611e427c804e80833a1c6688d6f00ba37a46ad8579035a24ac6df8b431676339409e8717008a010202bcc0d00aa3a741428616807305144c083bb185500c642685a70d1e22cc1cd402f809a321c3fb8eeb1dda29a429e81ac805724246714029869e2a5a006c00d0006332c59f8b3d168e00344ca89150cee00a400185d10255)) (q (ReplayFast.packedGroup 4 0x21842fb83831905001e004800100162c6c00187b90112277457780bb167a2d145138b4708662d2457c8c99061e0fa4422865906ae109c4db8ab11412123c210809d14ee229c01d83f715b61e542fb87370dba06345a18b3f030a12c41d482c301be031c3e680070d262cec1468289040e04541274007908a2d1441f86e3000e0bc42924009801600040018a27168e2d144ee8aef0f722c6c64c843316922be4187809d07d202ec341853916922c6c00489b08017002c5a1806b1691002e0008003144e2d1a004c14500210006001800b025617440078003001604ac0068b450042002c0018009001e04ac0068b49163227745a18b3f1676004c006800b1676005c59f8009168a003c0018023123e26b42d38b4915de000409540138cd22c043d18b19168a10cc001812b002e06bc0d983c3174e123c1b1858700462d0c11482c30686004c58c8695168a247c21980170b4e000c09585870046277442688cf119a00e44c08aff04e61b643a28a750e2a1c4c56280bc802708c40ab81970b2e15cc240817700ea1d82000cb19168a10cc2c3800313ba2d0c11482c307760d0c46280ed01de1f841b18a5f090213c40cb8c0b046211b400085e70cf631a405783f502fa2ce45424009967e000c005812b167a2d0c161822910ee002c001800f0256) (ReplayFast.packedGroup 2 0x5a08001000a2cfa000cb4500022cfc1bf8b4880032d04003800116862d24001812b0d9601ac5a34007800221140018b450016289c58d87b913ba2bbc5a48b470d0632640448ab1061e10cc32c8357158a2afc5048421084e123c0048b3d0f46001c05a8b3b09661a4c58e898b051a1b8c68280310a1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8081000809000004040002000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8081000809000004040002000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8081000809000004040002000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 174, 182, 204, 207, 215, 228, 235, 243] 0x8081000809000004040002000000000000080084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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

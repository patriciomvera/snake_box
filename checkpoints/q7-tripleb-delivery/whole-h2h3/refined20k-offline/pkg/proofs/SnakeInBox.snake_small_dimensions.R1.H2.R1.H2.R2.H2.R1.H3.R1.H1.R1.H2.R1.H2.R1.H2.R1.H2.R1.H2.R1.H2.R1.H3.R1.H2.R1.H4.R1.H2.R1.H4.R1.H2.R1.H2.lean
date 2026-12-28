import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14f8ee)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15687c)) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4c821) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b8d3)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2c45782f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17e27c4781f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11d80a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629c51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438841) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744a88d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x720dc1a833)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x173ee02a0)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1b1) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x103175) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e2e45b837) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x15a29416825)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1548f8)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xda1341680d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e470881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2744a88d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x150870)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5a034)) (.fork (leaf 0x1822e45b839) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1822844e899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be3646b897)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021f43a86d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1538f6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c234467891)) (.fork (leaf 0x18622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744681d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x176ee65ca)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1622a453889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644b889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b9)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc31833) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2cc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(prev h 56 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1558fa)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4780f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc5783f) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16fed829e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e63ac71863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c6784f)) (.fork (leaf 0x102a03) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c678af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 54 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17aeee2a4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35469855)) (.fork (leaf 0x13e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c6384f)) (.fork (leaf 0x106a0b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394668ad)) (.fork (leaf 0x1722c454889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x17a2844e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1518f2)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b5)) (leaf 0x1d232462889)) (.fork (leaf 0xf61d439833) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844e821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722dc4b837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d44e83d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x181efc2a8)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x16a2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc5789f) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x172ede2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c456831) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x73066)) (.fork (leaf 0x1722dc54839) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1b232463889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x14227c1081f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10815f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e234467851)) (.fork (leaf 0x18624c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xde19c27847)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e75cc)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d22a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422644a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bd)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61dc39833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a625449883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ee2dc59837) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043c871) (leaf 0x121812))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5d89f) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1857032aa)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f899) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d452825) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2744a815) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0x123896))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c457831) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2744681d) (leaf 0x106605262))) (.fork (.fork (leaf 0x102169) (leaf 0x20238440861)) (.fork (leaf 0x2023045f8b1) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16f6d729e)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622b454831) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d439835) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a839) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1de2c45788f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a6ed2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4781f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c6388f)) (.fork (leaf 0x104177) (leaf 0x11d88a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d22a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1722844c889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39833) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16626c49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x151872)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f88f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b3)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227448821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1816fb2a8)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23bc678af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2544681d) (leaf 0x131832))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1508f0)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea394718c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c22844e899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d88d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17def42a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x10616d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10615f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c234467851)) (.fork (leaf 0x14624c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xba15426845)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1776e72a2)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bb)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61d439833) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043f871) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x184f022aa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233448851)) (.fork (leaf 0x19226444809) (leaf 0x123816))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc48831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x17a2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1706d929e)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5702e)) (.fork (leaf 0x1822e45b899) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x1ce35c63847)) (.fork (leaf 0xde19c2782f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c48821) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x104a07) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x153876)) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c177) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1322240c809)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x14622c41803) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x176ee62a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0x15a2744888d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15229c52889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b7)) (leaf 0x1b234464889)) (.fork (leaf 0xea1cc31853) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2e45b837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d88d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15587a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722d452895) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023c460881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xba16c2a853)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1736df2a0)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1d232463889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be35c698c7)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x120810))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1de2fc5788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d45689d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x154878)) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62dc59893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a839) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17627c4e89b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a2340e80d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18628c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5783f) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x152874)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622a452889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1722644a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2bf)) (leaf 0x19e334658c3)) (.fork (leaf 0xee1cc31853) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x16629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2dc53897) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438861) (leaf 0x121892))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x185703604)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10d18f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45d89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439835) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10a169) (leaf 0xde1ac33863)) (.fork (leaf 0x2023045e8b1) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101616c840488cb10e421d86d688c7257411f896288b705841ee44598f2a115646f88d9050d114e28d88df112911461dc844f893611ba226c9c5139a2e6a20bc96b082d112e4d3899f1735110e1c4836f08630cc4199827e849b093449c841792de0a1a208cb8714c61b6a202c2d304fd022604480850e7d0f6e24d849d0ee50f6608e811f05090cb647f89030505093649a824d12710ca6194832504fd0c66197832d04fd0c4e189831905090f568289060868f0d1c74743d3868e3a321e5c3471d150f261a38e8887770d1c74342f385e6369a1dac2f31b490ece1798da287630bcc6d043ad85e6367a182c3051b310eae1828d9687530c146ca4397860a364a1cac3051b210c361868d7a87230c346bc4383861a35da1b5c30d1ae90d9e1868d7286c303fc6b5435f868a34521aec3451a250d6e1a28d1086b30d146874357862a33ca195c32b19c50d561958ce086730ce466a43498672334a184ccc506920c2465b4353869232ca159cb7f05650a5e5bd829682972dec0a54351970e1b8460b86de869b190c3228b9a868f3a0c1578e84835706ac5c3433b9402280c141431b970a1adc60686b4862f33ac676857e861b35bc1538d70860b36346c781638d262e1c0b18b8c860335f45e88d7e85e7366c15e8d9c85d7356c6ac8bcb1a5d03d66a180f51a8903fe07f8d551a86351417680ff067e0d146aa82eb1a0a345469380ff068a0c546aa82eb1aae34ec69e8d2f1a46344c1a68d0285db34645e48d1a85d735146a18cfb177e33f207fc35101fe0d1468b833f1a120cec67c832b19d20c041798305061a0c5c17682eb20be417463c42eb85d6321a176c2ed19290c5e18b8c9e861b0c346564305860a32f2179c2f319990c0618d8cda81ff0d1419f831506560ce46958d2d1a32346c68a8d051a0e33ec67e8cf519c6335407f8309060232d465b8cb1194a040465140ff998a32fc66080ff068d0d461a2833f062a34fc6a08d2f0696349c68a8d07069b33cc6758bb919d90d2e6978d19178a346a1a4c34919420a4c6514349860232921a3c61917050d1668582bb1a190cfe18a833b19ed0c5619f8345062a0c241808cc71992330465a8cb71962329407d8ca2868b0ce466b433f8656339219dc33b06720c6c66c433b8656339a19ccccf05723342195ccdd0542337a18dc2f3062a332a179c30505e632ea182c30d060a32aa186c317061a327218bc3170636417482d8c7686370bac642431785da324a18ac2f3061232e2179c30505e632a2182c30d060a326a186c30d062a416c82c8c74862b0bac641430d85da3242184c2f30602329a179c30505e63262182c3050612416482b8c7286130bac640430585da323a180c2f3192e0c04182905520a631ba182c2eb18f90c061768c8a85e70bcc180905720aa31c2180c2eb18fd0bce64682ed96fe3222175cb7b18f50ba60048c0b00150b1e0048c0900150b160048c0700150b0e0048c0500150b060048bfd00150afe0048be9001500160028bab000d0af60028ba9000d0aee0028ba7000d0ae60028ba5000d0abe0008ba300050a9e0008ba100050a860008b9f00050a4e0008b9d00050a1e5c08b7d172d0a165bf8b7b17290a0e5be8b81172509fe5bd8b7f172109f60058b79001109ee0058b73001109de0058b6d001109ce5b3800a84e32d7c005426b965e002a133cacd0015099642d800684bb2164003425b90ae001a127c855000d09364298006848f21440034243909e001a11fc84d000d08f64258006847721240034237901e000a118c80d000508b640380028453200c00542279002002a112c7ff0015088e3548006843f1a9c003421b8d4a001a10cc6a3000d085e350800684231a7c003420d8d3a001a105c69b000d07d634c800683e71a5c00341eb8cc6000a0eac6610005074632f80028393197400141c38cb6000a0d3c659000506962d38006831b169400341798b46001a0bbc5a1000d05d62cf800682e7167400341718b32001a0b7c597000d05b62ca800682d7159c00141698ac6000a0b3c55f000505962ad8002829b1564001413f8aa6001a09ec551000d04ee2a780068273153400341378a96001a099c549000d04c62a3800682531514003410d8a86001a082c541000d0406280800281f713fc00140ef800e13f400240ed800e13ec00240e1800e13e400240d9800e13dc00240d3800e13d400240d1800e13cc00240bd800613bc00040bb800613b400040b9800613ac00040b7800613a400040b58006139c00040b38006139400040b189a20022057c4cd001102b626580088157132400440a9895e0022053c4a900110296229800881470ec400440a1858e001204dc2c5000902661618004812f0afc0024091857a0012047c2bb0009020e15c800481030a1c000407f8506000203dc27f000101e613d800080ef09dc004407582f20012038c175000901be0b9800480db05bc0024067827e0002026c13d000100de05e8004806b02e40024033816e0012018c0b3000900be0578004805b02b4002402b80f60002014c0710009009e01b8000804b00d4000402380660002010c0310001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2ba45c742e985d22da23a8cae1171d1cfe39f8b888e5f2bac5c7462f95ce2e3a314cae3171d04460888b82821f043c5c1447188e22e3a313c62b170515a615085688c4b18bc5c145238c4a2e0a26cc62d17050fc63138b8287d718a45c1438385d213621adc3eb07e22e6219ccaa509122872028c0510a462e12063c383018e358c1758d591ab6359431d8d451a9234cc19c82ed9a3216f468d40c78e5e0d6c6a28d4305da0d6c6a1872f018e0ce469a8d1d06b2198c18b835506921a8c1a98caf175e32c2176cd2f1a660bb419c40c79a32031c68d454b8f92152a3a7c19517090b7616e82e304fd1d3606780cd04fd1d161c789a506e11cf638584168e772e0c131805f021d1bb66ee86ed1bbd045608a8b828a130a4c43285350a111ce64c1898717351a8e3518cc286b70d6c6a646978d2e409239bc69720451cbe1ad8d4e862f0c5c67746638cc633fa37ec1c10dfa2e1a396c82b137a24d2388cb890af21c3a36cc6d9170d1c3e5c4877f0e851c361c7882b12791c1e71687831c5d1c067a189711e891bfe71687891c5d1bde5c387eb0a561b8237ac6fb03ae0a1c00282848dab39a41378e668da738ec7168be71c5d1b3e77988e11de91b261b68bc306ed1b163f587ac8d87170c3d6443b88762e3229cc16107c901ae035853917051b0654a86588cb7115432d8286836706cc5c346b384de1f8c3f28b871706111c03481aa8d630574353c7e3170d183e1b98bef06d9127e4b689691735113e480890507c3113c5c743a18882060420c436190e21454448426f86c209bc3f78b8686c31fcc5c1435d873e0e845c183578b1e18921a5c49f171d0d161f08b8c867f0a4c2844149829219ec5c2432390c60c565498898861b2e243a38c310e850c16338873e81ff3bcc1918ef481eb1a9c35482f3060a03ce1958d8b061a0d741ab80ff062a0cfc1a28d6b1ab235b468c834b01e6346c6ad85c919d903ce6798d0701ea346c68c8d5b1ab233ec67e80f30c1e2e0a07acd151a06344c6948d3b01ea35421abc3571a460d841758d3686bb0d84175835d1a76354c07f8d6c8d5336a46d946a79b8e371435383019b6a0c046db46a78656361c1d586a5876a0e466d48db086570e44352835b1aa60cac1ae8d3c8d4b35a41ad8d4d1a8635146b38d5b179a35621adc32b1a7234dc1a583398612347a195c30906ae3492184c35b0d4a1a9c19583390d460c22353c31719e11a963318d008d471a8c5c18cbf0a723302351ccbf00d63302350ce75057e39da34fceaf000a3ac234ecebd10ce3afa34dc69b17063df41d28f7e8d373df44ed8f7e8d333fdc5538ff48d2f4084244901e8d274104163904286bf4124174904a86bb0d5c694835f0cc60cfc682435786ba1a4c18b83568d27198c68146739d42211475146678cf21cfa125ce2d049638ba331ccfb0b2633f2330cd591ab6194c32682868cbf20a449e465d8a2e1ae232dc825113119665428c5514fd195e3a28b888c872a5454146218b5a1444284461d90522894121825d119918664318a931505184e5c185830c4e05e43b943ef9fa60fbc7ea4611970e1b6c2f3813f050d17e65108c49144517d62f18797095917be39e8b888bcf2e1c2ac81f50db5178e3cc879d08a917865c387f50bb71a2c2ac447588ea2e3a2e9cb830b8616e63f586248b6b27b44f782828b4f1acc5c245a5970e07cc10886d889132c3457d8b8909122e3a2d1cb830c5215942d0c635050d167e0ec81db04fd167607887c9009e2e12025c3d9050a012c078459983b601f22cbc87310ee0a0a29dc0c5170501ae29d806b170d16561e383c504fd164620e8421173115f64ed8b828ad723d447d82868acf24e4624893a8acb2e0c314816f0c49158e11a82848abf26144c482868abb2a4c4358a7e8ab72e241018bb7040d156636b8b868aa70f9c5ea83e08aa3195432b8b9a8a9f15c4301454d8e0e1c345cd454b8e621eba2a4c4db0f69151e3c385458f1e2e6a2a1c455112515066f18df8847338b411c8e2e8a7f30543174117822e2e0a29ec16503860a0a283c96718462592282c4ad1125140e33786648a034024161900a89ff05b40b9863089fb19bc14141199706098c08c44fb82322e0a27cc287104a24f2089cb83177a044a27bcae518862baa27ac37117ee0db2279cf171e5513c67c582c11f1913be5608a8889d340ac27444ed97f211da235c46b050513ae486891706d9137626e903489d31374819449f88f22f8c2374041970a1f2401fcb850d660844358403d8b5615a201dc03b007a00fc0208b8505262a6c4dd8b850f9215c45c2849f0939139e242847489cb2a0c6368a8089c71b9c3758b9a89c3235460b88d289bf2244628888e89bb40bc162903089a7134c5c144d1970614dc26844db8e661cc414144d79706176c2f5862a89ab1ec462187b689a71894612862689a32e0c3f585af0c49133641d82828997070c0d387768993130454044b18d160a0a257c179042e0a1a256c8db11ba2e6a255c603184a1802254c18d050d129e4668c51119500ee01e8b85007e00ec02082930f9226ec30185b3094e00f424344a7985e127e337828310be2084448449d8d622e12246c8631501122e3948b8e890f2e143e482ce88db11cc5c7446b90be207c44842cf970a147454d86b085930b3c164827e88d30a1c22a883511a5)) (q (ReplayFast.packedGroup 6 0x163c29b852293e7287410c8a2493e3143c19f49e18d0a1df43ba49dd9526276e41589d1912204e444c44f9849a105c2bc84f89363105c1438825127526be5c186330b0a189a4d5c48508e1269e4158b0b1269268e28e8aa51121267e31a84ae93331cfc0ba8656932f0324065827e932b0324065891493272af4174498f887610dc465478588aa1e2c3c2498d83c2077c484498b8b0618cc31849898a260cfa4c3c18304fd261646588cf047a18424c1c515067d167e13f859f12f50f0e5028b8f07862e324c0c14512ff05743cc497b828a05f43cc497782e205e431348f3905623ca4bac5770c66181a4b9ca251446209c4acc677050d093e511824f1439255e33b8740929309fc2cf8140928b2a54544494385aa032c0224941851e0a22497c043019605fc3ca492b971e12140f08474924707940f1827e922b0f041df827e8327064c5ec874e922706e40de82848aa7154c5c64911970a094c0a2874e808b01140c48794921b16fc2b4490985ca0b9c13f48fb93e227cc1414785895a1e1422a48f590761e7a479c9a5126923c67d68fc28fe73e7c7b987f291db3d247ae48eb9e3e3ce240acf1f1e65204e77c8f0e872f0e5c771480f9d9e3b8a350cecf1dd11a76350869c901b38cc723480b9c663932281c5031c3920267048e1c900f382471144a5894a37e2164c2c91ba919ce6dd8dd487970b246e743bb9b76373a1cbc673072e0f2c1dd8e988ce719cc7684397900e0e5c40a8e5e900f200c4098e4890071bd44078e348deb140c4068e1e8a07140c4058e0a8a0712944048dfa894b0e544038de4872b0b244018dd085931a5c1ca8dbc8073003c006829300c20b2401c43af8de6073c37a4275854e27cc3988502829f09d40a742a3875e0a8a14fc4a5053d128e26384a28853131421443fd898a0ff2425c30910950d561848d4906aa200634c8d608d2f0c2440086938d26352a280c5010d2d1fee3fd869691d33f447f248e79f9e3f92466cfcf1fc5230e7d38fba917b3e9c7dc48b59ed21a8a459cf3f1ead227e7a08f54911b3cfc7aa488b9e2e3cb2441ceef1e0921e67788f0490b73bc478348598d3e3b6a1a3ce53068d215e72a834690ab38ac71f48539c5238fa428ce2b1c81213e7008e1481eb03d46f8484d81ea37ba425cd4910010c2642583091a41212e68e8d3486bf40e41af4849a06e0d7a419d0392079207681b903c87570eac6ec48178756375a07ac3ab01ea376a1b5c36b1b7d0eae40b8391076a0eac40cc0c70656362240bc36b1b851ff61b58dc086bf40ec1af44dda05a137234bd01b0d2d1cde80b87368a033fcc28047fb9fe214023fccfef0ff91b567f687fc8d473dec3fd469b9ef21fe2278cf7709e21a6c7c244f189e23e4a34fce9f0d45198e74e866287a73a6c1e9469d9d2e0f2a339c3bb0d3a1a7c74a86731d491a7e34f8eb28d3b1a7476043479cca0d1a1e4ce6307910ea673083a88d4339741cb43bb902a0eec3508e5b0daa39aa350c6a11cf1205672288139c62203e70d880d9c0e202e6fb88099bc2201e6e68803872a36e2400cd5f06a90e5634c87ff075a0e541b3cd811aba0d9a3ffcda91b551a666a386939a3a34c218bccb1062d0f56657831686bf0f541af8693208d0d7e1af904e87ab0f5434c869320891a661af904c8a03140480386991ff9140628090108ffb1ff480286991ff51ff6280900e8ff71fec34d8f888ff713c47cb47f98ff21a6c7c347f989e23e523f9c7f30d363e0a3f9c4f11f211a8e35187f30ce63ab23f9c69f1d751a8e34e8ec88cc7198c35186731d551a8e34f8eb88cc71a7476343d387a6198c3398ea88cc71a7c75b43d38d3a3b121e5c3cb07a619cc75343d38d3e3ad21e5c69d1d850d1e1a383cb0daa39ca1e5c6a11d010f261e983c90daa39c21e4c6a11cfd0ea61e583a90daa39ba1d4c6a11cf90e5e1e483970daa39b21cbc6a11cf50dae1ac83b3018e36141d443599b5236ba1aac34907620e5c1a9c36b1b050d266d48dac862f0d64331831706aa0d241a986a28cfb19f40a48b8884771154143889704762342310c597050614cc31045998542027c2cc4141854e061c0ad81408e1b0e14386457d8542021403e448d953612321d2c7f3074a15f23f9c98b06e519765c286e90cb91ade15080c1013e01f233dcb85152a19ec35b47ef852618823f4c2a70a05153e160898313c1133e4e589d713aa14ec1ba406380be2e1c0318ac10dad13262d9854e807b0a8401e44b7897e1322228c451171d11de3028c1b0c15107e1c382c7083e12dc2674473971e11dc5fd84728227044c08b40bf857602fa3f0c6db170d1f4e3708b868f8f11dc5c7446f88de2e3a23cc479171d0f761ee8b8c8e871d0c5c447418e822e223a3c74717111b7636e8b868f671b7c5c346b98d722e123cfc2af102d0b0e1618ace8f3b001442e479b858e133a2d4c2bb0b510a2615782888aab0ae42aa420384062e223ccc2a7028108061008b88876f0b041db4797854201f23cac293007106c60d88b8687bf0f7c5c643e787ce2e321f2c3e517190f8e1f18b8c835b06b45c3419d833a2e123c4c197170901ce15c80728327064c5c2477983322e123b3c19b17091d96153866484f30afc13c41ff83fe2e22104c209171108161028b888d6b1ad45c247638d6e2e123adc2c716b11d5e5728b8e8eab) (ReplayFast.packedGroup 6 0x7400c856315e5049e6ad8d59024e2ef45c14c878b4218c2642c7e51705320e582875a99031ec463fcc3f0f5d31f64628ede98f716d4411879e97eb3bcc5fa8ef496cb23b45b24c798fc61ed25d8cb85033a2ec43b34c778f5a309c3da4c758cf22a5450e4c739c321c1c638ce211c6d2bce1ec8af28ac708cc2b14c6f864e121423d43dd87ba02441f24c6d8cea2872635cb870dca1a143d94c69955e2afc24f4c67971e126c0ee847292172dd410584a88dff242c487828286b71ac435941239c5a38bc37f879317350486090812306b60f62369ce3d0da638647104c618a6a316e288833e98ab2d14586828698a33d947e5869b18932f4c7da4c17970a060c60b4c458aee0a1a621cb8d08720f7261ecb8d08720f925e0c3f717192e2e2e385c5050513865c584e08223043c5e0811092ff061c4bf4c398cfa286a619c729185f2c6c5764c2d8fca1db2612c7c30af6180a60bcb850846305a60fcb9505720a1250fca1f185e289260bc04f0e9d06ce5c381b1176606ca608cb89028a094c100484190820f72190c3211731302e528879c83af22644e881d6981320ac549889913ba075e12d8286839f37746ef81cf03ae0a122d0c6330b41301e5c183eb183e1362037c20100de0812602c12102462e620aac14302aa1e625fecb850cf22a5424e492b971e2ff41e3892b0b292ff65c784850f8e11e40ef831892570c6449549838b8214cc4c14bb989821ed25b8c5bd0f6d299655988dd15e123a65b8893687ab0f547e688e9177229925fcc5af0f6d0dae5358dcb170e2e146db81c106d62fde6e98de697470f5453248b5974622d25b2cb650fe72e8c3f944f1974613c23feca6b0ff91a76574869c87a72ba41e9480394d60c5c4018e4c8cc72ba4331485995d2216240bca6b102d2fc6535836a85930c5c53582c8875729ac1d54397862e29ac57483968a0729ac18b85028deb29ac18b86f487970c5c53583ca97df0c5c53588031c8d1296535831709490e56535831707291a5e53583170d2d0d56535831706a92fb607a884e8ff70f543fd4beb87aa14025f4c3d50ff11b561ea86d497c32d944614bdb96ca22f234dcba30d351a8e5d18f6b0d452f5e5b28fa297a72d947d24bd18b6616dc1414a8b8b6616dc19d415f82be1e6232eca8b15222e6a2d3cb850cba145c37485a6979b2e24389877f061924e649b8c4512711ae65c286b90b4f30bc2d34bcb9c5a09247174bc985a20b5c13f4bc5971e1ca458d8750977f161c4b04bbd9ab618ec6ac4bbb8cfa19e41044bb99fc23efc7e34bb79fa62e547ea4bb5862e29ac1ca8541094a2ebe3768dca9757272c4ce40958126025449a42359712023411a8208975313043d64ba790be21941414ba189822a1e5a38b8e87f30fe45c6484d95262a1a07aca6b109a2e9c6e48ba5174203d25d3c81701e92e960e08db496cb3e641e18f9a94d735f433e8d7e87ab2e348008a6b16c90c5e18b852107a92e8e7b789c31ed92e861b583aa973f10dc20c4b9d8dda36da5cbc43707b9015e02b803b0f292e5652f8a5d050d053646885e708a904060a6810105052e4e0308b8097232c6c59484789717096c11e89669703010c3ca4b7d825204ec1f84b79820203ec2914b758c4e04342914a0b8486282a5b9cb8f16362b9a417c82f0af624d25b8cc1b1279255e5b18c1912ad168e5c182870a5a168a5b7cb87158214dc4c24b6d970618cc2c1862680ab00ec02a879496d72e2406980e10cee25cc111865696d310e420c4b67912e22642908aa70e9d00f62c4803c96cb2b045c3495797121df44ab4b6397121df433b865696c32b0429b88ca848f224c123889096bf1cfc10b874296bb0ab4144463f808e1e52269cb830b1e134a31ec63f0c7a2e6a5adcb870dca1a141a84b5588aa0a1c413889896a32b9444c443b8876233a18ec31d05092d3e0b8817907e12d2e3728286969305cc0b683f0839737740e58dde968b38b43c68e2e90971bb46e583ba86ab212c1758354967b3b4c77347039bba1c0c6ef4b3b9fa6297c7ea41c19bba07046ef4a0d91be283259acb870a6e27544c28b3392de16144b14b2f9f623f1a595cddd0df6377a593ce051c192c7e5c386850f66086c3bb4b19970e1a143ba821b0f65153e0bc8787095a153c5cd4b0d9c5a1e44717455f9e86157c7a2420b8ee6082c3b64b07927a05dc49a4b0193d62bee4158a9313e511262248b8695eb0b8416d827e95e7027405f4af1919e312c4684aef8a5a233a575cddd0de6377a574ce91105a3a4a0d2c58712c606943b94ae78c5e31b43ab4ad98ef62b62572cc11112d2b8e415832295c3086432b4adb8b6a186256cc78117352b5679d8f5095a30e7c5c14acf80ca24ba566c133020a0fc2561cac31593105c4b14ac788aa0a1c41a88d49587308c2c389fe95430e141b74a9f893a04dc3b14a99954a114a542cfcb1fbd29b61cf86c894d73ffc224900094cb1fec36a84dd0e6e20742748848945304c409e83f0943320ec41089ed0f3d285e3bf8286942b0dcc5f8836e942738347104a0d941a312c5094a118a362842509c52f15822342508ca9b141f224c6228894941b14bc56088ce941709944b244a99706163c4b184630952189a503c455050e209c1914a0588660f92501c77f0b0e1dca4fecb8313aa27f24ffc417050e20d44b349fd9706))) (q (q (ReplayFast.packedGroup 6 0x2e8e6a58ba29027351c409480385da34ec401488b9a8e222a279cd4709e50b2617682c8872f0bb469d83968a070bb469d85028deb0bb469d86f487970bb41e54bef85da34ec5f7439585da0e521aac2ed06a9366e69d854097db34ec5f640f59a7603d46c5ce011c2d13766a584dc89d3352c2744d899a8e3c4a6c1cd3b1bfd360669d8dfc9aff351c78a4d7d968e339c4f58d7b95262a226bcc5130a1135de5498b4713d6218c2774d75968e1cc439985971511269e4dd89a69acf21d46b34d7394f61ee229fc53f0c4d35c622a8af08beb1a2c03144598bea1164256405380a61e525f2cb8f08f22f942384d6f97060e7c1b64d6d89121cfa50bc36f178e0dda023c77d142d00e602380cf007135ae0238d0496c327545b04d698e9a0db26b3c9a9169a16ec5d54d65969a16ec3dc49af970616bc4ea89af0b45358e11c8e1883d7340415d8b948387070c0f58a1c9ac32e1c29586fb1a0d357671c8e051011355e2fd88909aab09045cc480b90160ea26a9c67d12fd35465538a7e9a9f2a4c4f58a7e9a9b20ac6894bf597ea3b7a6a5d027165240a26a3cf09120a3c2a369ce270da535063038c0f0c152b862de85af15a213d2124c22315c109161248245050934fe26087ae9a7b1cfc25787429a7737cc3958df49a7302d429a8d269a6f0e246944d358e9a2e0a699cc491f95112e225893c930f06144c34d31901a1a72696c2ed0dda2e140e78127094934ae1cf80c506e134a61cf80c506e931764b08c5d12bd349e2cb8af09a4b0cd41b64d23935a270c1bb46978d2e0bb260fce0f1c42307a690c7d51dd5347e4dd857b1265347660281129a3721ac43882829a332a4c5124d178e361c7414146978d2e0d5468acbbd1a89344e4d2893c926f15fc0498936929b105c4a3894d16e9344633e8a1c9a1f061c0c484309a1b0e641bf83709a1706140c184309a132e3c1dc8c6698830df46204cc5875238dc7254ae98e1e33121d4cae907511a76574869c87932ba41e4485795d2215a1a3cae9068d0e5e57483969a0f1fac3f0443b886e10ea2a5cb470a953416067805f0f290fa60b083e899532e1c6544d0393de326a593ce3b0da61c1c5934d0197820fe41424cff954e17e258fcb1f18462c6267ec7e319160a0c34587768e1737743858dde99f720d44b5850699132e1c29b87eb0bcd23be77988ef1de9307e71b8e390472380c40449fd9f523ec2498c3f9183d1d8e54f8c890ec524b64fe87f517051e6e241879a863b24c44968a1a81ff3bcc77a80ff063926c606c80ed136127fe59989fe8dd71ef43e58b9a889b1b9c375844c99f314441414cf7800a0a1a60fcbc1183d33d604680f080db2e345cb843700da0f9a679c58b0a453116622824c95e702345794cb992d632e25cbcb97171933c65c68161188533be0b18c4299db2a345578a888ad73bcc2b58ef499d72e34223845a95d3396412b8e5687572ba41d58ce997be374a1d5c3ab1bd52f7e6ee8ddf1b962f7c6e44ce788922e32672c5b71311338e25f8647864e2a82320c13b050d08063208647050d01de100807704050ef60ec83bd02bd33865a38c7699bf2e140288253033933762c7890a99b7163c5ba4cd985520a225fecb850f822ff222dcb8d0936116a66bc86f13e1255e0c2895699ab16fc2e0828299a706fc0dd8b9899a315c42b44ccf97361e045818742817f257462c895e8063275c4e58376805b00c4019802d017d333679d8fcb1ea21a6c6244ccb9b6e32dc664cb851bce37a40e08cc79b920eea662cb5f050d330e3f285af0c4d33065c286e50cea1d8a65fc9cf197b275c1b84cbb8126080265cc82911d1329e2cb8c6098830e1c5cc4be79042268a269cb8313aa134a5f0ce2d048a38ba3c7caf70f1d21563f287ac90a321544288e2d1c5e38945f38e1897a718140b9860289ab13543d884c1171d2b2e2448af71616319c5c4478f971e18a4620872e8a9f1e3c2a743d38d462b2a1d4c3a907a5205e40b8dea95d30eac6f64acb97a62f8234fcbd31f6d198e3318ae90d3e3b723ebc6631db11f563318ed688932b2c22442578fae095c3ea8b888faf1f5c5c24ca58b6a329a649c0151949315e62b8c92993302ec63d4bf999322e225c9c7eb17f1255e0618b92862b255c5c44291851e0a4418a4a1990d628624c0c17d1301011616c80448a732e3424d8538891f12242474c9180be32424bfc3bd12fd2b4e260848915a611d214bc82d052d0a564168b7b052932de3fe8672813b2e0c04e811490fb21f443d8282996b20ac549889099672c6c3174cb1971e16542384caf8a32225a656caf7171d32ae1dc8b8c8d373d9434d4ca98a6e1562653c2830d161c5464d4ca5922a2d72651cb870fc62612650c9011636258a38cc9010e31327e4808b8e993b2e142888bfc993719c43b24ae795ce2e3a38cc33b0e313266334877d0e8d1c6657e8719185d325e285833e86f30e7c1bc4c958a3e12725d9c82b1345045e5c181151766045a5edc8b517b5324e3f1887d14a93246061817f170112961ca84a5005f15040e08dc8805b00b40178204991f3d345ebcbd709e33d842784c8d8f92320252acc8b0f59153652a8fd4806f37742a68dde806b37740e68dde806700cc01b8204806300c401a820496971ba45a5473d9bba377c381873c99171c9c39282829913087c1434af3803e) (ReplayFast.packedGroup 6 0x29e39380a680ef2e145c78a951982169c20b85670afe15ec2bb8287140e33ec65c89d7138e274c2448aff160a1f1c238849307a20cc4250879900ee1242250c4e30cf512463a68c4106e1123e2cb8c61050505a64e189d713aa00c43588b83019e10c20b2c4890f8d028e6e48b9d170d014e0298b4713d6339c6d1405380a62e3c0518169081a103c2db85af0b662e0c2da8863171a119421c82a7170e10c43f1868b00c62a4c0b2441f8af60c16585830486830a9c24841699b562e1c05181690b6e16cc2da84a10816103402980a3171a36ac5c387e302d210241a583cf051231dc205840d0b762e3c204834b1652339c5c387e3083e2c7c1b689d70b6616dc2da8b8d068229ec2478a6714f616bc5c187e3081a103c0b2806b00c6263c345883b17a1123e23282a70d1609fc3b6855903c2164c2c3852f08e226ac3cb8417050e1224414848e89432e2405684918b2e1192247c57f126511962db846517a1107e5f28489171e16dc2d98c270b6a107c1a58b890af61cfc3388bd10b2e1196196861c883f126c5c64341938626a41b740ad8d16340a051cb8f01460c9c19a8465171a014c5c781690146378c3f1892d066a029c0568335081a103c0ef8c77086229ec5338a77052618741a040ad866a014c206840f091e102420782a7083e02b2247c43105262a4c4318a19068111960e88b88883f165c37e434182ca06962fa8282815b0a9c6d2828302c614d423240a78b1a3342051c16901462e243e18de301ad028e5c68053081610346f180a7171e05a40ee87e318ee2d341b789c306da275c6d081df03c22f8c204834b1b4e339c21c849316520f3c58c8289034a09fc0518293083e0cb4571868b1ade1152053c05302d2369c204840d081611c42378489014e36b40568dad0812102c238846f014e014c0b48da7171e120c05140ad97120c542bd87c30e1e1cfc3388de30fc635946b9836d06de0d04056848f0922128c4eb87e30162339c59484a10872069465185350659028e5c680b1165210342058d6706da275c1b780a31bc61f8c6d08401081e339c21c842d163e2e640d2873713de1a2c3d9855903a614d419687e91a961d9239bc903065a165c39b41a58872339c56181a50a5e218c4c24dad881611445c64da7881a102c1878d6706d9368612b87b69adf161c3b64b9d87962e72696c4170aee159a0b5c5af0b7635ba0b4c16b02d2339c2db87ab185f16d46d149a782d216dc38d85b51a2e165c30e499f8b6e256e392832d11e905ae6d08ce7171e05ac20784091b560cd45c3872b187e23d414985350ab2369c21848f58e4a1c9c2cb8c8b0b6a1872358c9c313520dc20b5cdab0d6205ac5c387250b2e0cb4398c53519c91ac66d580530816102439589ab0812102c39584710912103467387250e4e359c65c859706de270c37e87270e4a165c61f8b87191614d439886b08dfb208c4f688f48d63179c622461d904623d20e8c57b134d059631f87950a42057e4dd80d590562242029c1651b5a014c4f58af7122e2d1c617405382ca16f46d58b8701aa014c5c18dab170e36b45c780cf08620cd4193833102ca16f42048401081e102c67381df028a36940b18b8d03a2057c3588473163e31dc3db84650f6612245a08b3704ae1f243df852f197231143b38287082e306c4da85eb0dfa161c2a285a881ab2e246dd405382ca16f4029840908021034207840b1a5a36cc5c340539b5a0594200840f171e0c9c19a805317122c2c65c87c317122c2c2bd85bd061a1cfc4cf867d0cf203546a040539b5a2e3c19a833102ca16f46d58b870fd61b1453d8a6714ee2e3421b80531b9e2cd2029cb870fd616f4204840f19ce10dc0e8805308e614dc4ea8c8916c2122430e85a112b618c26e7c1df0e9936b66d681651b9e378e2048401081a103c2058dd5970e34b26e7cb890b7a36ee3e180d78fc61eda06ac0d701a936b6205840f081a10242de8b8d08722e1c6bb8dac9b672d1c3624dad971e0d2c6d683cf03be0a243a6892c9b472a4c4318a88973b366c5ce84a49acf23f46b3474f9376115457145a396da168a06ac0d50e9d00f62b8803c9afb20ac49a4c9799723112398c527192d05960b287310e66165c6be46f38de61bec14343bd828a0ef20b2c40f081216f43958b8f0816059424487c716162e242388331171a074621c83d1170e24b46d2874c82cb102c207840d081216f45c78165066a07445c64c1581da03842d08625182a2db20e8c72b08722e1c6d68da082cb368c2bd8b8902ca15dc6d581d1171936c671682451c5d36be43e89cf133907465c38b8f0e5616f4204840d081e102c67384371b5a0cc40e88b830e9a05143cc81630d6228642328535191507465c385370fd627542ac898503a2165a6d6c46f125a0f441e780cd019e0a246d2827e9b57102c2048401081a103c6964da98a52325e64b82829b4f058c6d2c1450f31368e3958409081626ec4158935135636863898b88821b043409d87e082bf2e3c228815f086126ae5c783271355367e50785190cb5367615d8286966b2e1c29b89d50aca2dba029c43708722cd201dc03b00a50e5e1cb88129a9719f43b349898a6626226a3c77f0efa2b6447282868e6f14d44c444e98e6e13a2696cb69171927f669d8d2c87ab352c34f89fd07a9129669d82ed09492ed669d82ed1769)) (q (ReplayFast.packedGroup 6 0xf3c1a5431b89260c6a340cb890e360c12335c9ef0e4a19ac34087649cd72e0c29b87f509a50f567738e4f18923cec1ea4e6588163992734ce051c1a2e244038dac9ccf3cf47a841d39bba074c6ef4bef9c0a1bd45c48d311ac62fba732c4c11cc7339c730c8631a95264e59089929cbf12146334c1d983a24ea72ec96f12c9396e249847f08e5396620b85669caf1d2c3a440a78b66029a6aace2d1c5e092c6aa4e559b6e2e146988bef161a31e663c8ddc92633f4c4988fd48de737743798dde9ca70e7c6d4c4310c1d35fe29587e096bb0cc45ae4a8b850e105c2d444af895e17e24c4c5b7016636a242ac5bd0e56215242cca8b1705215e43285ad1311198e42b8662868f0d1c3314833868e216226ec4dd1065207626e881c911735fc4454e519afe3ca2727cd7f1e4d205e40b8d8287570eac6c143c99ca20f226f4cde91b0105ae2de816a8b3b095c2ce461d91fe1872200c401171d124605a849095c316ec5704d39816634e24d8c0ef136135d62118aa7198720ac26f4c9999862e0a649c0b71931307e0088c92884b10946ba40ad8e2a02b24c1c8651305052e33e814a85672114159479b983e1e6a726cd6b1c972f242214e49934a2eaa722c0850d6d390633e8dae990b031464287b6985b163c6164d6b85ae35aa182c305171138fe0f181e5179138f62948af09c671f945ba4c8397061f944d749bf937e320a718c17f02fa09fa5f7cbef0d3934de16583891a6e38ae5fd8d2a9ad705fc6b54e299c8619b2711ce371015206e7978f369007206c49d43a990060ea270ec7131be536be549882b143910b64e7842c975b25bc49d49a99b36201a3bcc9a90b6236ba3b3c767175a1de21b5c36b1b01332e6658d809c2f3b4c6d94e158e0e38da6d3cb870fea369a704cd5b02563562700c7dd0f6d37fe3898df49bfb1f0c5e88d3e9beb335442a412f904a236444b412d9ab204b40974df38f861eda668ccd10505333e6678b889bcf0af407f480d901a1a726f1cd2f1b6e2e145c18d43177a12926eac6610949373e5a688751a951b0e3f286c2994f1a7c7e5480d96b620324fecd2f1b6e329c6cd800513f936ee6db8b85170e372c0e08c269b673b9c6244dad8f3608e471b4dab8b7a1eb2426cb4719ce27ac431884c9b4f1a2c65443d59ea23c8c34d8f3707a6323c1ea4d9f9c9e0f226c4c915069535f67e98d011fa935d625a838704a935be6458d6d8fca31da62bc91518cd266e3f18c8b18ed21ee43d899b18ad35766f38d809a972a046328a7c99af2cac62a4ca79a5e36dc5c28d9b094a325e57586608f1f2e3c4f5878e98f30ebc6ef4c499dfa3622613c3bb1b3530560ef81e104fd2efe028804f1121199e4dd8666807b1c9c01e4bb18e5233825d1c9131761080e1018bcf04092e766cd8e0e96b7366c4044b198f3638dc6cd8bcb039d2a2e2c18c14950b3b547734a799e6e29a677e8d891e45286657b8d7c93ff20ac68c49a79b62001462a479b9c1e1e6a4cfc72b131f1f8c63b4813800a1982407c3a91c1e392c3cdce1918e638846ae47399e6e323a35ecaf715d919b672583a8825f04bc5cc425584aa1e6a112c8cd18922a145d1418d8aee159c0c68739044a181a333c4551b3d17d628c88928bc72e1c2ebc7e316b507ae7e981eb1fa9011602f80c30089152666a82830a660cfa088c82b15260442293cc91086111662f18458894302c440a44958a4e335a216c9a510da2672207c43106d910364158a9316162872200c495063711fc3e341118cee289a058c80f102501de0888b8280a7014c5c287c900ee02c43958b890af605a65c48b0b0ccd02c6205816906362e3c2db8077171215ec0298b850f921024058833511fe0cb42388d170cda35b2058c16900a62e143e48077171215ec5858679134e1cfa03bc16900a62e142db85b300ee0cb45c68439170e1a2c4cf85b50fd101de2008409081a103c2058dd500a62e140b487c90bae1524244840b081a05a42de831b0b7616bc5c18053170a103c3e4840913561f1c0588b29171a10b42fa85a71586128403b454982d2014c5c287c90a92175e3958c7914f629dc4c74549881605a418d85b300a62e142db87c9081226ac54a85b50bea169c2a48c9714f6175c35e8464931f1194399c68b0fd11af6337849c8a93014c5c28ce702d216dc2d985b5152a2a243e485a70bea325c2eb849d0cde165a18dc16919ce014c5c28b47171a10e45c38a8b0b661f242db8a95128a21cc4c785970a921fa433786bd0635152e5c189d50b1e189a0b4c053170a05a45c687c9168e1ebc399854b19ce10e45c3859709220cec4a2498f99ce29e45348d748e6f145c31a84768c430a0c14986208beb2e1454a8cc089c727544ff44a393ae273c364416980a62e143e481688943275c35844918166329a0b4c1691712014c5c28679059d05a62048401081a103c20581690e561edc3f18dd4891f168423b416982d22e3221ac96f177d05a620584091ace26ac5c78053170a103421c8b87125a2a5466085a702d20cd42388489086a247c24889ef0d16128221aca171386105c1e8c82b126505a60298439170e2e1420584090b4e2a546608417125a10d42168d6713562e3c206840f00ee147424e867d0cde05a424488e91046029c24741698f8e2ca41e88ac30f3205a2250c1c30fd112464818ca70659) (ReplayFast.packedGroup 6 0x19bc1218cd516ea1ee2730c3390cde340e4c1832c8f7325dc143453d954a20b41b887450e5a340c1b0886b14f614f466a87b8805b0234016442d91fa10b272bc20d04461dba1a1c343066e11c271ec927082e19d450d4c719c1a31c4336484b88460e821abccb71aba212c6f440978fca0d5a041c083012e0c426b4c39f1ad1373e4748c6d082d35e60c3827e9aaf147454d8d1b1121351e032894291c301a41cf88e10621340e416833d05fa3a52620c901168e2bdc619c9eb186530967018e0d18822e225bccb83023a02725b9c7c30b761eba4a9ce370791226e3c68cf70489014e43180528f1f2c2c3388e571a05102e4dd8d5680a71e3c02984c119ce102c6a5478f993e014c732878e8f37069c50e47118faa39ba1eace0d1c1e38146dd83cf8fc638720a6c2170bf1014e0a68b7910c6339c029871116e623fc48189531dbe3cbc47e8f5912021c046128b85029a07046db8d2f0d2e32dc6ae8e1917e20eac7098e25164e03d44288add1fce20ac54989bb0d9e186456d851318f2226c5c689ef05261cc44c48e0511b20f3c6dd8c551012390c3cd880b1a62367c3eb8ed50cc621e41ea4d1f81a619dc6054c258e222dcc5c4841f11fe0cb45e88c24999f29446674c798b6e3092388c14d0e222de62238b8c96c716bc70e4a7d93de2b7c2da471199ce2e140298b731b9e218c47f890315ba29f40a68b8d0c322b6c4f78adf0e221c4c5c48d7912a51c46673805316e6218c481895319ce014c5b98dcf170a218c47f890315b618644f78adf018a053456e8b8d14fa0cd46bc860f1712275c3e18b8916161c445b184551c7a2b1a56fcb830fca2de238ccb470e31168e5c187e50b452b765c789010f1f2e3c5a3878e94fb2b7c56e8a7c97ff316468f488b9e02222a5afcd310e0e2fba4f0c3551b75140e5f785030e0e34c20a6c14d1719253e1dd8b188ad72a9c21180d4889320ac44d40b19dbe1b3c058414d8ad605342608449097e39820a6cb87029a1c9c3928b73065a2e9c39848e3961a2f2c63c443791c6351a0a6cb73170e11240a684371206151e549886315061cc42da414d96e615ac19a8b870fc611244a7814d120624041a58b1f10c6014c6a58adb16822cdc2a349558712285a0a6cb870fc611245b98b8911fe240c431814c92a720ac4dd8a931506224428985b492a32f4470e494f88922ffc753454790c614d469c8a6511b611542c3854707b5053658f814d12aa308c4a88e63094e1dfc5af414d970e2784501894f12a605343b685350d160cb2753c3c30c313a961bf839b06e515ae5b98c9e81ff03fc15d856a9d4726ec28984de9d4338346394e9790c6199a5b0c83b16c12c667028b891c3237a45098b189acb163c4b14c459d2e31125b9cb73076e2e3a5b9c3b715ee1ca45b94cd78aee2a2a5aec32919ad1be620b86f9093d27363f18d648fef273459087f705d10b6e16d8b5c9d2f209447449e193c23a5a095cb831a8a04aa26ecc55057236c21afc4dd06bd3a7e4b18c4b12c135963e18d64885b2d342e1842c99fb1f0c2dd80d696bf14d467e402596be2e22010c021004a044a74ec7e30e2627822f0cb87170614dc49685e119a93a6e33b8a1a9d33162429143b780a60eda637c1dd18dd04b60968d5a9d2f280c7314e95960e075c49e4e9392de15b449c4e91818a24b2747cb450cc13a3606283789d131f5c7754de79bce15aa739c1e50d6d2d7e2bd87c316bd2786342877d13c1398e22a8ac70a5e2bc2729cc230eed2eb62bb8bac8407080c5c4412b9c3238145c48dc91b6e34bc34b83bb02562e1a2a8cd5b0aa2356270ac57712de24fa1dec183077904ae4fe8809025531064038e1498171c4c02387489093122457b8470903b207442440398e9a00e472940d78e26035a426c10d050d0ede5498ce710c62a0c4f689ef1d1a2e147328b8d152620ac7318b41109a2cdc5a6886319ce2a0c1e189ed13de0edc74487131882302c7394e8d9706163c3f28cd513aa148c29980a70b6927863bb8c2313c13a2e10f8a1a9d132e147328b8d152620ac7318b41109a2cdc5a6886319ce2a0c1e189ed13de0edc5c48c411ce714246bccd6b079e39ca620cb87014e19565e88d79050514264dd80a71122144c14143b79376029c5e88283052630942898ce51712226c4488425079e396c42b85091152238446e88a317062e1c2838433088a25c424f82bf0f7e31045cc8477073619541db4e878dde1bc45cd4b799706163c4ea8b790a9130964dd851318493a1662584349d0714c42da4e818af2161c2d443d5a02a0f5478c8e7f935630042734e55980211c2095cd31168a2f2c72a8d5b1ab2198409580051b61107e5c4871b0f86107a73ec9ed0c3939ee1aa8e799a8a39de3e18b929ceb0d541dd4e739ce60f044c04e739ad6094c0628389009e149c2188373179239c6042857d01ee03c2737ceeb1cdb3c0472743cf83c224540f081df179209fc21883ce9817029c5c48b0b0af61f0c6054dad864e335e1c08a16990f10c41f043af9bba377c57581cf1a8a0ebc002853713aa16142d787eb190d139e19384e698172d8c34087430b2e1dec37e828313122ba420b8835105224fc4da8ccf1a8e302a58ccdad163238dc6cd800519ad385e70b8f228bb72e1c2cb88b90bb50f567758f01111622341ea4527818a149c1b743cf8512)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c24744d9991630b2247c82318e9059616f8d0f014e163c3f28a950b5e1f2442589d50526123c33a866f082e0a0c4b18823165205946e7448f893a17e428f82a31a0a2db21c5c5af0f9200fc247429f853e2e243e084ab1a6e0b7c5d0884b152a19e453b849d17122c2c2fc8a1d049e208c3b18585133215e43d387ab1a2e17bc07d81790c490a7e2558d4709b20cc41998a77053e252433e8daf15962e3214fc4d91a1e12ac6a38431066230542208ba105be29dc5338a7b083234dc4258243053e2e846a3833114ce305421887a50f4620ac4ea838a854b17e433e897f17190a7e1c48617105627542c787e516ea2e34152897f02ba0a7c5994617854e16f466a83711926275c4228b8d12fe057433e884107c633fc54f8b2916662e521c5c58f0fca2dd4485838b171913662558d3709b112ae41589bb14f6268a1c5c97f02ba0a7e5948bfc80cb0a9c337843100ca24bc64a879484e32e242bd87c102d2327468b424384862e2433c8b0b152a20ac53b8a1c848729dc2c787e505be2e8414f884b066a0d2c59488ff152a090c69b839f142e34941c587c90b5e2dc40aa8c8b1092144423b803f0956185c247891f15ce02fa121c7e505be2e8414f884b066a0d2c594890311fe2a5426c87c90b5e055442482431052247c48c860712ea168433a8a78848716bc3e4858f143e2874636866f0506144423b86b9091e18dc31c82670486295c05f8271166e2e6a573c243143d29e63b18a2289b3163c5d0834b16520b7c1c486c906de275c2de8eae853f240c14f448f8f92123a14fc7e5105616bc14f402d8ac600b414243f189b230a41f84a6d971e1ca46594a0b971a058461e498197a21eba0e2c1c5050925365eb8a791e99249e4cb8374923726ec6ab407180e207fa01ec03d171e240458d803d11eb2e3c3948af715cd13e627c8417183900f601e86ad97121f042bd871302d106260c48d78807b0b7c25f8d671236184c5c686ad1a1e2a543e4833500f600f417dcb8307722e7c42582fb06e21d340ef83ff06b623d45b8491b807a2b4218dc3b90635184e55286128ee3077c4c046ad897e1ab23aec6eb0fb21ed2356c6ad195504ee28b847702761ae2356c2df007a14f65c1853d152a184e41685539376153628e84de8a7b359c0348441142e0e7c17d82f506da0c4420c80cf019a01e46bc442b8ede30fc3b8441b8a9a3f4a12cc1e10af901b616f8a6c807b2e3412c833500da00f43f284bf152a0b7c2d787c90e6e310441683b902aa0a7c42583ff0b6a27542c7834305490ffe14985110862354c24e434392de262c4608506854b0a8c50f85f9091219d423982871652118a151ca0b050e19d43b1429f8f9226ec4d18d570e4a35ca14acb4d10fa267212cccab171a310425f834b152a01b42d787c90e6e20b424d8b290fca163c0aa834310923aac20b88e911fe27542c780bf0fca16bc3e4882d0f6e1ec4645851108ee16841218a77143d055639587b682970e741b8406d93aa11045c683b9085a12fc16f86131a1e106419a8331064e2a542c787e5188220b40368d471a6e212c20d843103be05744bf81551cb619f44938bfd1652126c05f8963108a105c1f18e5701320fec14b82a307fd01b65c683b90c260cc419a8327152a163c3f28c41105a0a5414f842b00da052c036842d097e2e341dc82df0c260cd41938441152a163c3f28c41105a0e7c062874506c211844228507017e25bc59487c704b227bc53b891a84b312243a2882d067231b4337853d08aa1ab4447414b8296342467588450a0e02fc12c875d13de29dc4f68df4829712fc5c683b9066a2a542c787e502962ca45908b130f8e12242418553108a141c4b4825913de27b466a894d0cea286c529821f044608343758777054a1aea2a9c441171a0ee425f82df1a1e1064621855302ba02942188acf084d2ff63e38c43187a12244228c390a0e25bc5ca4927959a2df435a491b93da1ee66458df488c3238457142a58a2a322a12cc489067231b43378417129a28a4508886b19a9052e5c683b90b1e02fc4b1814b0b1e1f9439287271d52105c33a82588297052c48d42599cae17e471e814f86c216d20a5c58f12c602fc3f283db1216082c2df85c1082e16d428d8a291d52223c05e89270f7101b63098331064e0a5414f842b054a053c2208b8d077212fc16f8d0f08322a542c787e5105a1cac5f181df03ba1184218899700ca015c49787950a3e2ff4036830b19dd01b60368c430aa6052c0b18099014a1ddc1228285084e023412c81fe99df1d1426f491b817e30b44228cee8c272e341dc842d05be12fc2c78c4106961b2459489d7073e02fc3098389142a16f47564613885a0b7c25f8c41171a0ee41a58b290b1e1b244eb80bf073e126c54a87e5105a3a9c21684bf05be1b241cf8c41171a0ee41a58b290b1e275c05f88450936110454a87e5105a39843958c2d02c60f8c681866f03aa288450e891b0c26146c7374613972a23043094e61885a0b7c25f88ff18822e341dc834b16521b244eb839f093620b42388e611d62170466a8c8b03aa30b2758c58f1d5f02fc756c8c1012d3a9e4b18ea70e561c944248ea9082e3aae33a8e5714353aa628d8a2916ea283c1188cd49d4f258c485820b0b7a105c50a851b14520e3c4474e6f9452223a732cb7512ee2e523dcca1d143e) (ReplayFast.packedGroup 6 0x321c5c74d5182b625ea3b1c6750ec5100e1e184031aa136ae1028209091239024e4cb85152a144424e4639970618e44e486268eab1d545c74d9d904a15c21f9c51319690fb65c189d70b1e3262166c3b90599048609083ed07e63012426cc891099311e62388929af314b41a683f09ae72e0c4ea809694ab1f8c52a4d71982a0f141a54d65808e105c74082869aaf2e0c2c789cf0fca170c3134d538e0636740e246c3969a1b0a6a3c3a3180934d65c48e031d41347e34587e3008e255a3aac9eb0ea9340e41a80be93032d1c4c042cd88460b345cf4cff85ce00ea3aacaf90ea913f616a84fc99f30b9c648479b83aa1e6a202c423080a3112677c335064e07423d3cb890aea2f32291c7a70f56148a577c8df15dd093e33c8a95049d14a6294833e99b300f466bcc6d1709330e25f82df0ea132ee2c3896f163624047428ca099672c6c35e4caf90e639f264ecb8f1caa11d235ec90113d61af264ac9bb0a3a2a942244c658022003c03585371a6a18fa320c47717a619023a8c3270ea12b9e5738898988b06045b440a38d2e028a5dacbb5094a2e12306c5af0aee26ec319851d0f9218325eec0ed01a2038466b4817902e37741d58bf11b6e36d45ee8dde884f2a9c2134a7d93da29f23c7c7150f1d00b60168b8896cf26ec6224b5199960f523bcc8fd0ef115c65a88b66831306242b8414f98ca053a642c0ef1a3d176e45b85da98eb16f46424111961604424c4c0b7131115ae13b856a81170784045448f91fa123a18dc31b171d025e04b8b8298db0b344254c5f9cfe2e3a4e6c7131399310e72d8b8e959f397c5c744ed971e13b42374755971e1d5462f862889ef13dc5c749579ca61dd21f8c3f117050b861708ace91371e4444d41db83b63912171c2e312ad0b6e1df82da987f2e846d54c279206029a1d2c9c307490d5e1ab8cca983b12fc16a8dac981f006c00c81c495bf2b7c1414b4f8aca2d3c3d287ab0e852bfe54986588327064c5c24ad78e56122456b84708a9b15345c7491995fe2c145cd40a3814624625fecb8f182a26aa5ecc90919c501065c28a9b0a3a01022dccb830a6217042dc40338066012a387c70f17112dd62b5854496db2b046b84b2788aa218c2fa8a06851b0a3466c4ae7981e2252387c5750e1d2b264e388d494db21c467241ad97b206b24ccc3851a51169e5c287c90b4d25d62448af917c924666e48b87170a36d43768c2692172ca458d846e9083140c7478d3085170a2c66c48319712094c65d42dd82c2098c117424b85ba092a225c49f0895202e1298563005a051c2ad42499332092414344a989522e3a3d1ce0d1c4e2c9a3c3c5bd06d91d9e2cb85488ec7147455286ba8ea30e1474647379712092474d472f9376385237ecba70c391b8e63c82828d67237c657467b8ece2e1230bc3a30736334a2b8c27f121234122b5c7870f0902c676580b08117003418c808b0f2d072e4e78d64838b37746ef81cf170a1bb45c381cb03891536394875087531a5c3fe8dd31aba0eec6cd8e691c0a2e2437a83a91ac6202a282c51b0d7113f64c38423083112ae1058ac8807b0b7c01e44a9893611b2247c8611c9111964e18a1687ff12fc036438f90c614121c5c9cf063d0d065c78b1b0e5d00f61a08b8f15ee00f41adc90114d90d0e279888c86830a9425f83410f9200f463f83410f9200f43d84341888216f42d785bb170605ac1cf8d0f06660cc41b88cab064316bc5c185b70b6610642da83031a0a0d0413f426d84da0e0a18fcb7509510a964dd8aa510561532125c95704fd09067168e2f049636c4120831f06410a7e4cb836e84e32114283426791fa2bfc4b68d4c831b2d2c3714107820e15f20aac6e90d6900f65438b4d168e05545c1839f05be2e8401e8039878a0f1c3a68d691a4a0dc46878431152a0a4c682851f06861f2435884c9198600e453d86fd09fa127201ec03d031a2e340aa803d170634dc16f8ba11a560a7c121ca7b14ce1f2416f8b83073e03143a284411a1e0cd4415846106c22244422851f19263414218835b0c2d06365c681551706063416f8ba114ee29ec2208d0f083205545c1839f0b7a0dc43588bb30606341421882a708c9063613889bb0f920b7c5d08b4114ee2cdc53d8a6704862ecc42583310e9a0a9c3e48d0f064e0cd4053835b16e21cac4bf83ff054a19ec141821f04ce208c3cf8831031a0a1a138c2df174205545c1839f06e21ac43e482df17420cc453b8a7b0882343c20c8327066a299c1218bb310960c0c68284310dfa0a9c1388c1512fe0ffc152867b0506087c2b88e588687147c5c18d37071e330a151c9bb17650a7e5d082df17060e7c062874514f6299c3d487ab0f4a03146878331064e0cd416f84411056118403283611122211428f8c931a0a0a0c08081670e5a159c0b4848912de302460a84731652082c6848b8c807b00f45c642438276145c1d08a7b0ad500f60aa8b8317421f2416f839f06da03342de803d02cb0b6c6b4818914ee299c153815d0d6638743db8b890e561c9c4bd847112fe122433e8a1d093a208c67c4155968e32ac14f82df174212ac425824314ee123c16f8a950f9216bc39b884b0fca05544d5838b02ca10c415289d50b1e1f942d787c906860a8a1c5c5af0f921f940aa89ab0e6e21246e78cb910460e2c288861799161eda247cb8904e2)) (q (ReplayFast.packedGroup 6 0x351439585af1c7617b43f28d618a6e33be2c78c8593aa18c25d1cd6103392dd64318a930a85273603f8355100735143c9c72b0f861e162d78e3a81371f0c2bd8b0b190901fe1398db7170a332c4078dbb00fe37241dd8d9b181e2cac74087851a8a27f45ba80638526018c5958c0f1d021f8c04d8e1d0f25018e5328b2b15d627340618b8105261f8c323857b082e387403185cf0bbe1a2c6b28bd1065a200a5bacccb1c52203c6dd8db700fe2dce6e483bb1b362cac6078b731d01299639584c1131d1e16665880f1b7636dc03f856b9b920eec6cd8b2b181e3a043958e768a8b237446d856b0a8a1e12252cb45161a17d204dc2e505ce38a203fcccb101e36ec03f87e31c3209cc7428b850e5633bc04d802b0b7a2dc40678e431c3a2d4412b8e7f0cda2e247108017066238dc7168bcb03ce12942b8cbc905162e8a252cdbb0fc616f470e8b891c322d447108e371c5a079c5868b451c5e1cac61f83310056031400b898f168234bc5b887cd04ae0aac57a8d9c8557348c43187850ae220b460f8a0d140d026e6778ccb101e36ec03f8e1904e63a146db8b850e56390c3368d3503be07842b78d2f16ea10c4193833514ca017c2238af500ae26ec6ea8e051d02383406980d91c42198471b84a51b623514155809a96eb2e146658dbb1a6a07842b78d2f0f0e1cac4c78ba103be0db4431890915ea2dd4737c7310b1a2b6a04dc22b01360c426eacdb7170a39dc2bd8e9d1a8a26c46ea4b75999634d46dd872b131e2d0459b8ba10fc62ec41ed8a65999634d40ef8b85086235ac6ce43db90c61cac5f1834b17220f6c105876d0d9a29945788b6d11b62dd26cec8631b761cac4c78b41166e38646658db7170a347c4dd8e371c4238345a88e031c0a16bc0f881ed1d3a35142528c739b3a19822b7c72b131e2d0459b8ba10fc61e1c70c8e4d0f86387463985cf0bbe383470181df03e207b4207856f1d3a218c5068d651b3b23646ce4e4d971238140ef8e0d1c4238dc2078e4d1a3f2c345a284e51d2e271c5468122881f2bd4170840e99df332c4078dbb00fe38641398a7193ae0e7c721866d19de1f8c3958e1d1d3a29c2677ce051c1a38845fcce37168a2c342724a7190c6398c3bf8a710d9a255a538c863141a2984253883b1a3e2f422b7cd6b0add298641a886311951e1e5a6899e8adf1cac5e48bb9088513964318e62868b16dc2d98ca48157218c563407f9996203c5c281c11b3636ec1398e851b6e1cac0ee849b02c2098c5c482210f8639dc6a283e70f0e1cac66581dd1712203c6dd83e71cee1f0c110826303c62e140e08d9b04e63a140628a7114c210e40d481a309f603a407380e50156067433e834500fe149c3f18bb8868b248c1498c9106c60d9456d89750add02ae07280e70746058421c81a30f1233bc553849b068a048425a80ab10c613945f24a6184c60774110872b171239dc03b80c513ae116c422811904c6058424d811d14c1046608c806b094d29c639581dd17120f9c73b81e31b6e045473780e9124610c4538807f06e929c639581dd171239dc08781a908b51e1e6978bb51ab63564093864d0ca61f8c70e8bb90b9617342e48b710f0e224e0ee8b890f861cac3f18b711cee088413181a9021e07745c48a71106a224c4918b73855e02b2538c72b03ba2e246ad8d590ca61f8c70e85c90f862ee45d881e30cc234f45fc848912a22f9441d889308611e1e3c38a6181f206dc48983dc8f0f07745c48e1d04c6078c395810f1cde08ee0358069124610c415787870c1e25444338bf9047502b63f180ad12a1224e3958b8913ae111c21c87c30526129c36887b70f2716cc56d43e7969a2dca03bc069073e01da139ce9915820dac4078dbb06aa351434b82478b5e1f946978e29002e00543958e431c3a38ec3368b891c0a1f343df85ff0bda17ec0ee8e0d1c32388471b8e2d1c5e2d14586879318ee1b0c5d08a6114e203142c78e4b048e224c14388f711f204c45cd82730c6108ae1f383e3165208aa74ccac1170a0dac4078dbb06aa1a5c5aacd451d3234ba2fac4550bea2d5274cc58f170e3244433800f001a275475488ad17922a4c7504e85970a0f0c0338e85001a3a645c3836b101e36ec1aa86971d3735146a18d2f1922219c74d890913aa1864753858f1d5316bc39587e50c6217b43db4ea7952622b4750cae710553a6e5c28b87192200345e44e99971a0ee41e18e5a9d1f0d54008800d1b6e2e1472c8d6b198e27f26f1c74d132e378a72dc8631cb5311e35988df0a32311a742ce7f077e2e32740cb891c0a07747068e431c32388433689a71c6d39fe3958c151c522e24734cccb1cf60daa714ce691c5139be6a2873b06aa331a734cc15124634d2730cdd31ab9397e5c18cd51d320a0a72dca9315822a0a72ccbc907120a7a612ce431b3d203e61281dd1c86203a612cc251c513956169828893332bd44cc4e539706048408b454d971e2d1c2a64e3b8fca1eda712c5b50c8529667128e3a94a7294c52c8b9a9c9338244d34e459dbe36ce3678db296032bdc5804ca9958232a26a9c70b1aa51cfe09985488adf15bc39f4e418aee20ac4dd8bad12662414424422b82c608ac61649bf966e1f344df438b97061f942c7838a98672d1c6194e3d8f861e9a713c7e50b1e082a18ac7130629353e5a38d4e9b9f2e3c24d84ec990f) (ReplayFast.packedGroup 6 0x3ab61658eac87db0e7c1f64989816a262229fc53f170516a62c385a89d7f1624393890c9aa307646a84cff819e33fa5f0c8650e61273e4e786ff13392eae4308baa868f21445f083469bab33d42f48dd48fdf21dc3f74ca999522e1a75ec3550ff93aee2da86c09d732d1c4f586c08fdf14cc3f74c458772311275bce190e0e296275ac35d06e13ace40b8e0501ea38444284eb199ce10e42ac46f58dea2d7a045c01301153a861c482d506e135b65c48093090a30465c481df182120c616a844287b32e244188253028e0a141ec8d6c8cf7337c6ba867a9d2b0b8413f443f887e0e0a719cb8319aa38ca27bcb8f12022c6c27b4151828605441e3879882970b7c25e814a9cfb0144027849c98571ed461587b689ff13fc49945a98af21dfc4b785a89aa714745e946fb9fa63f5452e8bc11bba377c6078d5303d62e1437d8e4183822e1a39ac9f31d29142639a82d51056104c17382e514ce29ec2618b47171e3054720884908620cd473e82a70a11390616a8a6714f63a844158a7714ce27cc22a84c305ce1cd41728413168e2ff45c78c1511be105c72047358e6a1f0c5c4473597121c4c39a472f865a1cba39ac73517122c2c3a18eb316822cdc22c473597122c2c53b85790e6a2d0459b8eb308b2115432b821902211cd65c4873514ee3ac2759ca7b05aa299c7504eb197121032757cb8719a606040d94917922e2e3a23dc485097e0ee423d4ead87123a32754cd3119d7303c38589a697172e341568cea94ab02ec05980b917162952753c0850f2e076c2c983f09d1f26ec3594af995f23272742cc8b0d8539fe16a84bf083139ee43f8885119d142e28585289cd316ec6464e4d99ce10e46a54de3835a06aa2eec3b914fd0d5e1ab87c91b6d0d5e1ab86971a5e1f241b585dd0bda33d26eac7670b2e2d826d0c11f1adb01240784cf58a6e1fd46774c858a6e3212665c11d19e92fe65c38dc90dda39825f0c7a31b3d2e8e10f820d0db92c664e18a148147028c40446b9970a144435c477187821dc243cc385053d216e42d887917ea3baa03fc07f1a860d5466589fd901e36ec5c185af1259262e60f8b8c83d31a2c26c40af873e0314207407f971a01fc6db8b8503d234bc34b8ccb101e36ec3f1898b03d234bc34b8ccb0e5601fc4078dbb0fc631dc5d08e430cda36dc65b80af009a3a144f0cb851cee2e4c5c487cd03ba2c641dd8dc902fe2ec45608b410862163c1ed498b9a8a27f45da83458776356c6ac8e091b92194c0bf8e811c52387415783448bef1a5c1dd41e980fe2e1405785f700fe2e140268db70e5627840bf8023004e2e1c6e481e91cee299473d83bb0f8635143238ccb01ae203c2e785df0bb217546cd8aeb1656262c6b249e193c20d545bacd4516a31f945b149e19996203c73f8985855e02b46dd45f79c8607a433685f702fe39fc4c285f7018a2e240ee8e1903c238145c28ac11baa267c665899997422cdc5a08e0d1c9a38844eb8bf8930b0dac4078dbb06aa26146a245f7970e37242fb498b9316093619a8b0b0499262e1aa8dbb1d1e04be431812e930b1a5c2d78d2f1c8619b4008807f009a1cac0628793171238140ee8ea70de7383470c8e210fca38ec71b8ba90bfe17ec5a28b0d08862dd22fbcdb717e2374c5c28b8903ba37544a74273970e14dc3fa898b130902be39580af171239a40578e430cda01fc5c28d350f2202bc2fb8b8904e6119e39583e684e703140578b890e5601fc73d8e430cda34d411081e5101e17dc0268e85023736dc5c2839f15ea09cc1cf81e5093601340bf8069088e098c2078923023612d425d82ad02420fa2139cdc90776366c5758b2b0de6266423383350e8a09ca4ccca650d911e465c38069088e058413181ac8de70c9c4cc45f79712390c3368db70e5634bc3e186971996203c69a8dbb044239dc6a289fd03170eec6e4806904c61f8c5b8839f021d02be721866d00fe01347428db7170a1cac0ee81e11c3207a41cf8af5015e078403f804d03d22bd41cf8be31b6e2fc45c2872b04a603144f08ccb06d60d5473d80eb931e35145d08b931a561d4420789bb1a4a17b42fb80eb1b9226c42c78dd31aba37745758b2b0de6062c545879103fd278603f8b8503d203141cf81e11c8619b4026872b101e27845c280c503c2013457a839f03ba36dc5f8872b131e2e843a8840f137634946e48dd309f237541dd49e1970e36ec2078355048313046b68d44815f34bc34b8ccb196e203c6dd87e319c2263c5d089e1004616f46f1843116a200a670e8da1055a0b6c50b834b1c422c6424b8e37077638b47178dc903ce01a422383110106090412280af0052064a4f0cd2f0d2e36ec6db8cb7139b07840268af5073e07745c284f506e234941b689c3086205fc6e483bb09f3366c58c8aeb165609ce41584f883d31cac5a6898f0d860dac6a289e1101d01fe03f89cd1712381475389cd1712390c336807f06aa35140ee87e50d2e16bc70c8e051a5e09cc742872b1c7617fc2f685fb1d5200ee0628b8504a607840ef8e2d168a2c345f08bcb03ce07a47568c910076010c5d189a69d5b031413f843116ea0e24145804a9d5338dc7108e0d06d63582753ce430cda0d546a286970b5e077470c8d2f03c2077c3958bc91c7617fc2fd8dd506d63a667068e211c6e2d145868b749bab1a5c69783551b3b))) (q (q (ReplayFast.packedGroup 6 0x15a237cc9690df12d3e25d826c928316dc62d4325864a25020a8c1df02a1201e5a78806931321dc4c44b4f81ba2d3a4cec863133a0a1a5aec7e50b5e36ca4e2c2d716b9267622a8a1085930b246ae47a19c5634a23c7c9c5133909266248713049213043c742498f861c4c63a8c490492219c0e8886d0c8d09265c68c4903a20c9c4dd8a930f861c4c63a809b184e09246578d670b522a8416b82d10f2e1e8420f84550506144c22447698ed61da474f4e0189e6227a5c5cb8d077e2e2a6a7cecb1a9d2bbe5778ac69bff0b846f14667827a2b3450745a98cce057c2f485a89bc72e3448a8b8b04fd36ce296863519dd35e617a83108f1f1f0c2bd8caf0f5e31dc3c78bd094b7106c32b834d14b51c467658edf0d9e1c426a7ced31c89199e04d866697cf270c1c0885f17cd32ce47089bd15c51c0e381870b196534f61c384b506ed15764f6855c8aa3356c3298d588a0715442814cf78836195c5cd4b5d96ba1e5a1cbcedf072d23ee76f83139d1223ea02ec31300ba0a1266dc7e51cbd330676a8db2872f1b3c1cb48fb8d9e39b227bc8fb09ed31265c7871f189132ce67b81c4993304c4082888e94b73f4c7ea841b176e296c31e42258d36405411244058772101244ec89d115a352a03ac07517051de621c83b90c870604321429f969a1de2044c089053d315e40f8bd08d9b35ac2184433970a36d43818432836301ac0b186cd036126866e989a098932d1c3aa4c05971e0ee425f8c8697ff16dc2d985b4905f26ec4168bff105d2fe64318d4e96bb005c00a8bc916b92b265648b9a97eb31247284bd7952616d453f494185a22502232c95508c92eae0b5846484db125c1d1826c8c071c0c33043659da60d92232c4650c052e766138282839b37746ef81cd02592a3e5ce89a8894312845b243659d820d92540caad151e2a022a1c03f0a85015606580549693315c5c741fb83f62e3237bcb870dd21bda135cbd71f6108e6135823919892be65c48e051db114165c28aa519822d2c28282869433346c65a4073824e071202ec1bd00ba01ca4d6ceb71c0a1e8a45bc48919391efe7698e388f4338f45c44797971e305462f45439aa6150a3c1c9ad17551a8676a86a087bf2e341ef8c0107c51d0625f829e80eb1f9466d407180ea01c239fc48915f11ade4dd8a188d2f0b544aa46579fa6296c7ea4643884639fa291c5af0f7e3802268c0dd09532fe46db44339cea2d6a201cdc91d850d967368e4f17ea3b9a0fdcce715822e1c131816100b207ea0edc8b7115e226208bc16d02ea10aa06ec6971aba37a45ef85f681b7163c76340a985aa0b4416b8e3f10ce2f24218899701122e8425d84b506ca076c5c484d10152036c4f789ed1bfd036e16a808917422bfa054cb89171a126c5c186b7013e0b742bf81171ca61c4c3c180dd01b602a41e186c116161d0433e8403032502a65c6849b05ba14e42198c05015232cc25444d190ce0b540448ba1170e0c365608d4a83b70b541868b8517920b5c21881db01122e84150886714fa1b02186cbc905ae10c40ed8b8313aa38fc16889970afa164c0428b8d0712013c12980f11db6134431d826f170e3a9c0b0806b03f6219c0448ba117920b5c21881db170638fc4ea82d1132e15f42c984d1170e39345c641fb9bc62e1a044c2d1132e0b5c2188bc91c7e0e240448b85009e07ec2be808503b6094c2c982f197061f9476d426b84d62e220fdc0890a4638fc16b843117921adc2bf809f05aa2e3424d81fb168e11bc1e18ad317122e14027864305ba1c4c3c1830d0e82095c17846439cb62e1a178c67d05e2064a291c2cb05ae10c45c6849b1c7e07ec5a3838905a2265c5a6837313ae11bc1e18ad317920a844338b831712148c5c18caf171214cc14186711b5d148e2c7852307e2195c5c480d101da2d242bc86428caf195c33b8dae8caf32bc6d784690ce21cfa321c7a11a7909ae3838cc483f72e3424d8e3f05ae10c416a81fb171209264808afd186507ee23783c315fd022616a8eb91c7e2e3424d8bc905ae10c4150847508de0f0c77082d708620e24168899705aa2e3424d8e3f08de0f0c3608b4d06e6275c59b88670c862a545568abd08ea12245e487c10cf2093c73e80890afa02140ed81fb0b262e0c078863b19310226244867914461f0412487130cae02241358e730f2e2e0c2c98d7884931c4c1244ee19712076c6578ee10cde12246d74ee197061d9c76ec51505053b6e5c180f10b5e18ec29f464388de0f0c3214ed9935233147098ed784723b125ebcbd70e023d32768cb831a862ef41e549a19aba2e941aa499d93422672767cb5b174a202272ec5851cb93b363e487b68df325b474386f898bb105c62e4ec98936077423d4ec793aa02fa21bc437008d3b1670c8b5a8dfb1bf4141435586aa35746f48bdf1ce93b0e75e8dd31bd22fe46db8e749c832d3c5ce8db70dda39046da41d190562c2c5ff81d0868f2fb41a342c99d7a0b22727cf031c9d39467818e5090b73c0472847d78fae216a760c7d71dd91f563ea885a9c731f5477643c99c720f22709ce390cd9205e40b8e109c1f205c70940f5902e03d21d5c3ab1c2132de1d58e12976b0eac07a4807976a201a404cbb510112d3e5da8e0e8d2f1a5c65b47fd8d2e1ff21aac355196d2d265a48b4e98cb0b5c6324d719ae22e3a0a8c18702a1) (ReplayFast.packedGroup 6 0x2e1c21c83b9097e2e2418a898d03c2077c39587c913462f9c4168543030231140c8818f031234140d9828902c609d61eb8d7104ea26022a1c8631526150c65aca0917a1320e5c185af0be92dae5c6870f17120c5427acb87088212fc4c681e103be0a945c28c4515263a2c4dd8c27105635d45718ea30a42236437e866b19062384156818885230e7c27a8d2305b60ab447082908beb218c5498b8310b21f942c789d51c76389c26b85f494132e1433784868e7f28243ce471992620344775470f90561c3c5c78c2709ed1c3e5498ea2862b0c5456e43a99c0a35146e583a9170d1af66bf8416862b1af40e883270e1e1c64260873f168e11c44d5848906291cfe1e186bd03a20c9c38787c30e3213045a38a93171a317c39f871316d51c3e5c686bd0f861c6426081d1064e2d1c389873f18be1c3c3a7473795262c2c4dd882b196a276c20689ff15ce144c12e8ee68e331cdc35e8c79184e1c6239bc6bd0e6e12fc3898aff13de27b46fe4ef193de29fa771cc791da11cde35e81d116163b8c54988630f8626ec6578c791056277420f872f1a2e1cdc32d4ee790562c2c33886770e5e0a1a771cc5f17193b666478ca711ce1fec1af84e90daa3ea47284ed190c6309c5eb4ecf83b6186235eca930d7a3a9e26084bf0cb31964745ce8b01663aa2745c5b5184d2eb661386fc8d6f206c6d945f19e5e22ca26dcb470d6e136c2e885f10f5d1af65c686bd116f2a4c4158ea310c626ec6138caf050619ac2fa8bad101a0cd448088b69c131d3c7518cdb8cd61bf235ecb89171a317c35e8bf88e53336c5c146bd97122e3423dcc5f168e1ca4193847b16521af26aac2111d1520364b78ea683a738145c48b991aaa074c40646b792021ada409cd45170638145c48d2f1c123b644098cc48ec71b943b14ea9937627b44f7828307e7346c1f94ea78aee24ca404ce051b6a38644048b8517123aa45f74e2385be2e7a366c7710d99254e6978d4319ee3b3a301c28b04fd10ce6978395024e38146978db501ba38345c28b891db2180c076870287530ea40768b0d1c4636d469784331dcd180e7028d2f1b6a03747068b8517120e543018ed890b316bc3f288589027204c1e54807864e0cf450b470b8ffa38141d58db501ba1e8c7068b851352254c3818127100d0ea66da8d2f0bee381406e8e0d1c422e146a28b890752303c3858703134e007c7538e22875334bc2fb8e0501ba383471083a88a872e1428e854290272d144094e498fca2ec21cace051b6a03747068b85100e0e5462acb89198a2f2c7028b891db23314586870287532d6c1d449a99c0a2e244d48e488aa3315466243a99a8a2e0c5c48d2f1c4615441d44d2d875634a227ac39f0e9a13d2616c72b03ba30b262bc7c9175a315c6a94cf79a5e3b4237ace051a5e17dc5ad86f491c7115464a46559a5a0a1a051cb67171e2e1c05185a5974212fc16740a381462d9c5c48b870fc6309c2a38273170e2e34250cb8f077239ac1528b85105626ec0ee8451077a113c6e78acb1a160cc41998c0512121d3449e8a931582137c29085190f2a105c03586850db2169474542cf90c60c32139cc270fc626ec5f08ac1195e2b8c6178c8b0caa2cdc5a0868b1dc5028e5c380a3044f309c6578b850f920b3c33786548257323c7288fb11d6e3f1c47886cf0941028e5c48b671b4e3bc45c38e6b184e09cc6a280a31c86238a051ce43170e309c65780a317c219542da8c8b0e65028e3808b8916ce2e1c7358b8f1b4e12fc6b38f2f183a3c647788e19184e09cc6a280a311f62b5469787fd1c0a0eac26887a31a52198c71584f3111a3d6434d83d3158232bc7df87e31dbe04ac6608f231e6e323c65388e717c226ec4318a0d185e19546458b3716821a2c1a88957044e33dc7ef8eb71fb639fa67bc41b176e33dc4e3854e9de32e1c5c681a5971e0ee425f81dd07c20ef47358c270fc632bc16a8d0b066210c43a68293034a18fa76bc30d10ee266a471ce051a5e13447068e191c422e246e488e3170d369e5c383c9984e151a051ce051a5e13447068e210ffa0eac3d18b8912a60f242a880a28a8f2b042a34273970e2b042d789d51b4e09ca724c9531dae0f2227bcaf709ed36b66608f2296cf35dc5c348e391c60f2c66285518aa23922420c41716cd1bd642080d90de927165c789c51b593bb62d787eb1dd93bbe1f7812c9ddb16143198c849dd7381437d8bb716b62c3469842738b2e09ca774c8e71f7d3b9e33088089dcb14d44a04e099db233141e58e091b611bd67028b891a62392437a4ee38a8a255a471ce191c4233144718ed889a31ff42684aef93aa2bba729ce891ca538f67f38e3c9dc3393c06e4ed39fce1b52761c38914293ade5f48e7c9d4f2d6c0398ece9cff3ea45974e7d97d638fa72fcf2f06262b5434d83d31e4638e242dc6cf10b5394e367888a9c733ea47978fbf1e6e36cc34d8d3311ce38e4728cfbf1fc209ae7e3826a93271f9c4c94e4f974a3982722c4e906bd38e63fd8e389c7f13a440e48ef9e6e23bc53442c986aa2e941644225911a2b545ed82249c7b1fec7ef8e39903a1b542744e2b9dbe1b3c44148f191e23f7234fc69f1f9936ce79e8f5291673cec4594bb59e763d4a429cbb510a52fb65f688529a532ed442840f581ea21423fdd0150ff52fae80a8bea89d340542744c5b8afe)) (q (ReplayFast.packedGroup 6 0x1ff46e58ee11c1a388472183ab135a367c1a38b371eb217c438080a30f923c640958c9d1f52120c18a8add171a126c70c8e051a5e1ff46e58ee11c1a38841d589ad1b3e0d1c5948fe7195e028c54a8305166e2d1c2608d671eb217c461387010f923c6409587251916165c2ed89890a2225046a2837d0146309c3928597195e322c4a085111312176c7028d2f0ffa0eac77083471c1a0c145a38add0982359c7ac87011e5e1f240128f191f7e2e34095877103822f2440984650fae15dc2798bb7044a23ec4588c9486fb36d41d489c90d7200fc3eb841709e6106c1658bab118e232446088b118362b0c5418641123e1cfa18ac7851a8a0bf46da83a90fae13cc20d82cb142e26f4020843685fb35140668bc715ba2e3424d8e191c0a34bc3fe8ee11c1a38841d589ad1b3e0d1c7ac812b0ee207043a68bc91026285c3eb837d09e60b7456e8b8d0936386424984971e5e3efc69788fb062a0bf220dcf2f111a3efc76f841a87372b745c68305098200945a3834b093638647028d2f0ffa372c7708e0d1c42390c1d589ad1b3e0d1c24984971ace3d643808f2f01461f2478c812b0c1e0e7c76f8e2b09e6223425d872b03be07843c28bc91a8a285c1c384d10256183c1cf8fa9073513466da83a91cbe073466044bb9e5e1c0478c8e4315ba2e3418284c1004a2d1c1a5849b1a5e1ff470283ab1b963b844d68d9f068e359c095860f073e38ac279888d1dbe38647068e21166e3d642f880a30f923efc64e8fa9090612ec78c8add1b9632bc0518a95060a2d1c2608d67184e1c043e480250e4a1eac64585db0a220e6c01f89bb086d12ee3c28d45073636d41d4841a839b1bd40e68808883723ec72f82251982106c28144379aa618821cdcd4515ba2e3424d8d2f0ffa38141d58ee1135a367c1a38e2b09e638647068e210926125c7ac8f2f1f7e04ac0e081d39026074c47d831587963bbc1124305814632bc54a8d67184e1f2456e8b8d025632342db85bd17a216d475d899b191619ac33787e9097e0b545c38c770e961d7c3bc8761153e127420b85d10b963a7c5458d2513ae340a06ec30d10e63b5a051c02515ba3cbc0e88caf184e359c7ac8c410146130425f84bb1fce0c1476b839b0e023c6469787fd1b6e037465b8e050f46390c6cf83471c1a2e140e08dcb0bee2be43eb84f3111a04ac56e84251f7e2e3476f88fb15aa1a6c1e98ed91e6e3c8c6608315119a135c7ef83f59f5234ca051cadd03a231045c2812b004a359c2128f591a5e1ff46db80dd196e38143d18e431b3e0d1c70687011e322e34051877103821de43668d6b1fce3ea41fa812b171a2b745c280a30ef20f221facdcb0bee2be43eb84f303a62f1c066874d1792245450b834b06fa125c24d84931c320b7417e439b90c6352c5eb88c919c90c567218db71a5e3f4c7ea83ef167629741fa812d17de35142d787e50b4235bc2998cee860b2e1c268830c85bb111c03482dd183d0bf6797888d1f7e2e3476f88fb1cbe089418a8cc083a73cbc4468b8d1ad61b347d487791fce10947ac8fbf0c1e0e7c1d1839b1dbe23ec72f822519823f4c7ea83ef07ea074c70c81dd03f10b761568d7883f332741f089150936166404f81f905b9028e56e81d11ace2e145c6812b01460b2c6d382cd1a16060c50b8d6905fa262a012cb8916162e2401288ff0be21f0c3898c590af61d0c3bd8305065a2f444c48c8115d22cdc4148835086e24cc3ce89b5199d00966138b890f861c4c2bd8681004a32bc5858bcd19722f442cb850b050517c65a085f08d6f0cb434fcbd119a119663bc8d6b0d9a3ae46c44657970a169c3e4876310810fde7e98fd50df629741fb84dd072d188643188e2872b38145c38d2f0ffa372c7708e0d1a8633dc1ca45db995e1882268c87310ee1f8c65285db01450b2616484d08a17142c14345f59dbe394a2f8c9d31325153e43188dd155a2bc2095c12b0a47218c6138ea90e6d009658580248a07386469786570df6140a290ca9b1d2d135e3fd86d51cfa2e84722439595f207041ca412b8256359a18ac3ef03a504ae095831505232e2438781dd04e504ae5c6812b0e1e135c14884c115261962148c3150e562e2438781dd0256218c3678a931fce34bc3fe8e051a5a3b2c7218833170e372c77083ab0f4630943ea8e1903c2077c7ac82911dbe34844458bf9054a2e146db807f038217dc6a78b5b10b626ec2528d3101620e3e792838e89af218c5498e8b1376309c4158caf15c6276c30c8ecf1d460a0c46e88db157a229c4568a7f0cd611a459b880d0b0e153c48c864917b90e3e35b85f10d360f4c71c4291864e218c57a844715c20a445498b830bea1f942c789d50a4638ec5908b130a961f342f284d7071d04ae5c68ecb170e34bc3fe8dcb1dc20c543878e0507561e8c6128b6b1dbe34846968e4310661f54367888b097e2e244c681dd1c323d64095831517121c3c0ee8be3097e0ee41938b91170e10e44c681e103be1cac54988631906285c4e18c4713020a365c28181184e20ac0af88071d523a8c2908bad031219ac1468289140e0aec65d891306960f5c0d9412b9e3226ec380882b054a1c445c28db700fe227c0e08c450bee353c5ad8a9310c635d47d48caf1e463a8c25284db17b6399c698869b01623cbc4758c8f1f621a7c774812b1f7d26064e18863064e) (ReplayFast.packedGroup 6 0x184221fc4bf0746126421f45518aa22cf2124c249004917ae1aa8b871b921bb426945e59fa63f5437d8a5d1cc2137463845db93860e1441587348ba3214c69487071c0a0eaa225c0c519950fde4dd865487df34cc1f78b2f07ed0b0e41588fd10c2272c1338d13095a112c4b486f915662a741618a531cc516c65c38ac1195e17821fbc3f709d20d7e40e8ba106bd168e25f8eac8b332e0c2e1838a8abf2e1c5608b8316c21782285c863170e2b042f38b6c8a0739745ca44f793ae272c75044e3970e14dc27b84e289c320d427044f7970e1fd43b5855889e72e1c3748d7e89af2e1c3fa8c6b0d7901ce463807289ab3c641b28b3d1e322b545da88ef0abd134e73a823882ab2e1428d815489a31c0473344c19a02286a25dc779170912466628ceb047103d670780f484732a3c11c8ec51c2511965c185af0b4504ae34d8ca70255111656a8700883f1a6c1e98464872f2fd41cb8bdb119a1c0420f44259dbe36b2145cd21167a2fd41cb8bdb119a1c04212412b87a61112055c5b5008100960558b87004a39aa055c12b015612445c68add07720a2c66c43f79fb60fda020cc8b0081124601280ab09762d04248444591ce38f21d4c3a91cda2b5434d83d3150a29a479b8c8f088912465c185af0b1e1f9431c8c270a7e12446b98637162622e4464865d14fa2a0a222cca711ce0e6c222881c897700945c188571da112465c1858f09a62304763447f9a660f2a232cca711ce0e6c1af844589d239fc205429f984e0a7c05a80bd1d09107e56a839b0d36107c1af40ab804a39ac5c3812b171a02ac56e8779170a009421bcb8308671f942d787c90f6e1c9439385da8157009473580aa884b2b541cd869b103a107e69983cb09d109ae79b8db30d3634cc774839b103a13a4205826a8837100c75e89a088173f8476943f79fc22fa21f7cfdf17d50f2e7ef8ed287533b54760439b9fce1fea1cbc88b11650e5627988b2871f222c44643879116227a044c38901110c1627b8b8e85bb102c09540ad967e02b2164c445169d02ae05580251c922e0a055c02517062d440128b83177a0e5401283051a5e1ff46a18b83177a0b2465b8dcb0796390436980ab184a17d2055cadd17120e1c16e80251706163c4ea8e051eb234bc3fe8d43177a0b2465b8dcb079639043698b871fce3b7c5c680ab05172b740128b83195e0a2a055cc5f0e5607746128e431c323a245ae85af10b21f942f8878512a618e43e487cd170a36dc0e08b5f1982216c1c78e05072e2d140918aad01550e1e012830517062ef478c84f3070e0e567218394860b34bc3fe8d4317062ef41648cb71b960f2c72086d3170e34a41be8b5d10b20c145c4438795ba00945c182dd195e0a2c3808f191eb234bc3fe8d43177a0b2465b8dcb079639043698b871fce3b7c72181d31b3e2e146db88fb03822fbc44f8cc11cbd0a2e2608c2705150df63318e2a868f0d1c71543059352303c0e089a70e150b760128b830b6221d46b98d570a662d342d88c810d8617ac39289ce804b009462040ad957e1fda012c2dd060a009456e812b19fa02b460e80bb0a8d0b761be8b8d02562d3416e8025138a0c146138caf083e1b8a1bec02515ba04ac1be830502562b745c38b8d0ef23b8a1becb851cd2307417e4315930e0b32182c025171a04ac16e8b89138a359a16ecadd097e130416e42fd991a2ffc36042dd9526218c4dd8ed10a2629b444e8448851727543f2858f0b5e35bc26a80b50a661d9c2f28630844b23f469241f998d21f82051c3b919b101ce462855880831ccc1414025995e0c1461380a3044a2e1c0e88025171a04ac56e80730d9a0cd40518863137628240208c9518ae11520e9c7c90b5e1fbc0e6cc8b1c7504b6020862080e7390c69787fd0146309c1828caf044a372c7708cb71c0a1e8c6cf83471c1a2a5459b8b4715ba13046b38f590be21c0479787c9004a3c645c6812b00e60ee416a8a7314f629dc3bc803d08720d2c50b8db51dbe38ac5a7849b092626f41c385f709e638644468e2118aa23ec56a869b07a604b426087c90f562b5c64585110d7211dc01f82290c8220a441a8a1f04ba294452b8ac8825b1e146a281cd19823c8c79b8fa9025901ce7218d2f0ffa028c6138305195e08946e58ee1196e38143d18d9f068e2cdc5a38add0982359c7ac85f10e021f240128f19171a04ac7f38073078630041df83c10e9a3ea4307839f1c5613cc0e980a3184e0c14657822500e60f0c54a87251916165c4a08a83115a32520e9c7851a8a0a2c6a28d2f0ffa3b8465b8e050f46367c1a3812b0c1e0e7c71584f3074638347ac8f2f15ba3efc5c68659084a07046b581e103f2327470c847f1c42074a145cdb50bee10cc20d81dd03f2282414986fc825b323c7df8b8d1a66239c7288fb11d6e3f1c4788fdb16ca0fbc40a812d07ed073670c8db51a5e0732112c7c90fc608943db85b717a216d439942258f561244645407395ba2e3418284c1004a2d1c1a5849b1c323f9c69787fd1c0a0eac7218d671eb21c0479780a30f923c640958dcb1dc226b470683471b3e38841cd8bc7019a033c112872b03be30543c28bc90516351450b8d3d00e63ea417e40739b6a0ea43eb84f3111a0b7476f8e5f19821bd40398808844b3f9c1cd85bd1ace033456e8b8d060a13040128b470696126c70c8e051a5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c648836300421ccc0908a0482a3275c4ea80599706098c1248b8903ba031402c8269087d01665c68b7907721f8424d843902c230f424183dd0242044c02c805f050a054440e475f8ebe2e0a222cbf508890e3e1c7870081ff03fc380894c81fb094c0498327070a1e5c4cb804306e603c407e8eda91df33341e548e38b4e1952462ca9314fd22ee4b68b131d3d22ce5c28253028a305a12ac025071a0952235c9bb184e1474235489d804a032412c475d897e00941248b89008a1a5c69b846305851ce60098327090a12fc0ef87d68d9b09f413d875c87371b341cd46e39652126c3b9439798820e5a35ec739004914866e585208bb70e242ed44eb8d7a327a202c54d080902260098015066602220f4c0b503d112ce3718582844b08942758b8e85870b0c012425589660952385c2e70e152236661802490b72a444df40a981520092200c1dd18821002404c99500491dc645f88c10ab117d645785f489172024245843689d308e470b806e886f16f401280c5132e2e344968b870a9a2e1421b447f9bce0d7e4668e6d07362b541af869b08fe13a236acc2712350f2e466839b07961b36274835e8a9b09243b88b8889170c1454386d488c7077c2184305866a245a040c3050b1e0cd40408b85007a2e1c5998463017e258c5a588bf09ad0c564eb899106e10c1624582d5193e02045c2803d170e1f8c1c48a87178a29bc1828b831a5616ec3d6430598d6275427986cc8103241418280810a9a0ccc18a8b8c8a9b0f0c2c1854c860b31b45c382d50712359c6958b830b1e202442d82a10e9627542dc830490b70b542118987173e2e32404c905066232b440448539b96092475948179b960924702881689d3310427442c398820b0a366c6cd171d1cce620873287df31041f743a998820ea2095cc410255107e620841e873731041cd428b98820a2a135cc4104d520be62089c4903b3104602479798821e5a409cc411691202e6208c86901330cc5c74807988232723fecc4117f90c6e620831a8ff7310462f47f79882310a3f7cc41159d1f866208d088faf310465847d39882319a3e3cc4112551b7662083e08bef31041a545eb988211ca2e1cc410f8d1676620846e8b072c6c5c7455f93d62e3a266cc4108e11146620846c8877310422843fb92de105c5ca82bd07f50ede3938c5b0b3a38ea183cb85170e36d472185eb1dda3512161cb8f097e10ec1db8b8505aa0b0c5c38d0f06621b643a58b8d07722da418384cd171a25fc33e8486899b062421b44bb96521f94360443b876e2e145c784bf0db21d2c16a83890d2e0dbc1bb8b830b7a032c4eb89830b2a32c42378489165220ac5528b8d08a201d42c787e501b6340c755883b050e322c2e143b7971e0b0c5c3877917190b0e5c784bf05aa160c25d848909ee2e341618b851ace1de43a587d30abe1a5c19a833110c62b0450684fd076e20b421d8b8f097e0b0c5c28d670b0612ec2448b8d05aa1f4c2af8697066a1d2c19884fd076e0314685804f084631944188911105e2e2221dc43b1cf6221c49e84171aaa1b72161cb8d171e12fc2c184f70976122416a82c31ace1de43a587d30abe031434b83350662342c4318ac11536283427e85f70a6a319441882a70bc633ec14384171d26133428345f7971a1224465843b1cf620d4440893d160e2d2c36e8416858709242c18b8f09760b0c5c684bf09ee1f5c48188ff120a113c34b85f708dd1f5e2c184bb171e2e2425f89ab0912195a36ecb8d091210ec5d186dd110207cc50d455f971e1de4431855e8fa72e3c60e8ce30b7a24b22fbcb290cf50b0e2448b8f097e09242dd8b89135623f44d2848f02ee197c59c8b430bee0b0a2c1cb8f195512ee5c784bf08e611c427b8ac1171e0cd45948863141a13845c6818d89361f8c561818d0e4e1634255418d8d0a03845c787e30b0614d42ac818d0975160e2da8cda89ef275429d84f682f32e0c2c181790ee51ede1648ea517311ce63b78dfe80df3cbc3808738806701bc019478399ba2e0a2e1cb830b0625dc3b9438b9706170c1c5477b93ae272c364476f84921d9e6a88b888ec7003c00882e710f11d863f187ac85c70b8c218417982f214fa3afccd519e60a0a3a5c0250e87003400980c910611cfe45d8c5c8e6f2e241244735969a123a1c5cb831c4e0e2a399cb830802347232fc96b0cbd168e242832717210b364058b88843712fc2d18d0b0599085e5c387e30d0a395c215821b042e1ecc5318a1a8e1706140658b8084ab108412a47078c7603c237ac0c51b411b665a686d88dc732ac48546d991fa16ec3c1402d92e223a200ec019003a007c01645dd8786177236acb8f13d62f12290c8170f4629641b58b45161a1482369c2a506d505de244848511e605dc6a646cd8b1e105c65044b1970e1f8c2c684b10ab118c664c86d9027e18c21d4cf191b3e3b7c36783a88d832e0c2c78e33191612aa35ec33511fa28520f4c0bd03d11aee41d80da8d03075c49941cb8b1e072c65e89628cf72e0c2c7867b0b7212c233dcb830b1e16e426c465d970e1a143bb821b0fa5196649b848915ee1f1a31cc533191518c609b888e8c4319ec5c2414d96022bec2448acb0f8e2ca42c786851cae05343b745fd8f9219d437286bb105617f42f989348c23269458c45f78f7a14122fac8d911562294458850712de) (ReplayFast.packedGroup 6 0x163c29f85e902bd01c60078025070a024c0298b8504a6017c37a882b15262e0c3f280490066218c76d8b5102be164c6b681cd055e0fb202fcf2f1c86003c76580531b6e2fc45c687ef1c321744419804b10c61b3c7df826b1eb200740388edf0492220c70283ab152620ac6be8ae711be269c52c8d9f1f52017c03f8cc50ff6284c5d082cf06d501c60388025009609ac1938385142a2e84025800f10c62a4c4158ae7115e352a038cb8d0fde390c0078ecb00a636dc5f88e190ba220cc01280c51a860d5465b89ad1b3e1f545c185bd170a1b3c7df804b04d63d6400e8f2f13aa01d449689a7170e372c12481c11cea38146be8b5b047234c43df86a1071e111434d83d307960fd2029c00f10c60a8a019c0250526003c4318a93105600cc5a08b37195e2b9c6138545050619ac1ee4033801e20ac549802510c60b740af85d91901003e5c68025009609ac193805300662e1c038800d001e004472c807880e32e340298033170e012c038807997420b3a038c04b171a014c0198b87158209ac1938025070a1e5c50b82af0bc1014e0298b8d05a20b5c3cb8ba10096219c1868b8706d230540128093090a0c9c1c28d4b1c9a157417788c515260d3c1e189710bd62ca403880a1011e0f8c0ae8bc907da0a842c98bd71d3e144c48e8449114e228405f40718492024c00e838507b20822029ccaf17062e3416882d70f2e2e844338053017202cc3dc405397061f946578adf0e4a31da025c6d9097e0c9c01283850ec6012c50b824905ca2e243cb8b8c80971cdc5c18327097e00943b18385090a1ce43e38b29171a3b24403872b03c226343f284cf0b1e389c5ec85bd00ea05e41438d0280670c9c01280330db212fc1dc876300f21ff2019c249004a0c9c1c4826b006609ac2428327004a0e242258807105e0dbc0ef8b831012265c2fb81ff064900ce5c28d6d04a6013c0198011019635ac497892701e22e0c03589d70c7616bc6034033804a024c19383890ef2094c027826b00660054064808b124e03c42c980f705e100ce3bc826b004a09240498485064e0e24409827f048a2454157828f064a0d3c5498845099e25c41388903124a2484019804b10ee165c2da8c8b0f361fa2025c04b0cde27bc50e404b95be255422540338ef232bc481802507120c9c0498485069e013c129805310c609ac00e802507120b4c0128389018a2554019804b08ba056403883e485a72e0c56f87e50b1e036c3928edb187e2e4203cc079078a0b4c00b8011071212fc36c8431142e39542fb8b8303fd112e5d082fc84e309fc48a827106490e5e1e28441007a0e5a03cc079007a01e422083c5072f190c5c2407985a6112c25f86d9152a0f1403d85f716520b4c3bd8079002e00444188697058616f45c18b8d0e56215421c80db00ea1f942c78397045629dc41a854b1cca12ba225cb85084612fc6228b8c8577077c0f08e4a83ff21140ff428b97920912135c735169a171c2e285b515fd091648a860280ab0efc48a8e3100a905563808e0080bf0a2c5d0805e825b03645c281550a0a095c5dd401d803a2e1415d812c84132e1465a8c8c83ff2ca406d41eb971207fc5f18208811b1f946578cd50a95007600e8b8304922e2422582bb184e2a4c4158ea91c11007600e8adc80bf3a2402f401d8492009400e80c50b7a00943f28caf0a9635cc2998c8b0bda38ea00ecb89003a12145f18489004a094c046858f0fca309c0f5804f0712112c76d41eb937620ac54980251712094c04682bb003e00647548d111b5e2bec6d58235048a132c50c8d1b0be61a0200ec01d174232bc42b8d6e81fb1f243c2401d90c62e245e5802504a6007470c8e0503d610b4135808d18222e3440381e115ea1b241cf8d431d7a0eac52c8bed1c86367c33184a30e5603f478c858f0fca170c2de8c750bda189a2e1cfa9004a2e24129808d085a3d647df8f2f0e020aec14f8b191d9627743ea8bb706862f6c1e58d330d362b541b282a300fd09ae0128b89011a3044218829312b600945c4808d182210c414981eb05c20c145c3858f0fca32bc654868b0d3d07ae0128b89011a30442c782bb13aa32bc0f58305086233ec1498c8b0d3e19ac2e141eb8d9e218c76f80fd1e3220ac7d48b89179638140128253003a38645f6808d182210b47218f591f7e2e3479787010032201c39581e10c1a2e441e183bf0c3239645608ecb0a4220cc6cf88830e220d0c56a8bdb0d3609ac6998a6907962cf40f58a9900fd18364ea858f0576389c68185c396ba0a1a07ec82b004a2e240468c1104a600742c787e5085a2e3415d83270ff61cac43189d501fa0efc5c88e27017e340c4228287064a3a3a1f6c431113a09fa14fc2cb004a0e240278707053e0fb41ba401d9712077400e444b804a013c129838908950e3e797838e887f36d45f88b850836398421f8d44839b16bc16e85130399133636a836a887f1834381435d86ba3ad424586c887272d3452a42379706163c2dc87e303d202fc19682370d8103c6049839301e106c65c28181088e15341248b8904aa0b846b384bf05be10c436483ff099a17dc5c88399073a2e0c2498c2d0fca334c0d885af06b90f764dd88631d2e1acc26f80ed0aee161c2f48a8a872f1f942c786e280bf2cf41cb40218a9a05845c182491712077424d85c309061b7406282c90862)) (q (ReplayFast.packedGroup 6 0x12fc06d82df197e07a42c783b901e21f8c0128d67130e34343d0814b1a36388c11b85911056053415f81d7082e26e40bc41c9970a2d2c26b8b85155e2afc375850482f314ac5be81f8829f0ee425f814e81032754040415981ee036c25f83b9004a05640bc8389138607240e681e90b1e07cc30d8cd5046202fa0f9c7e314f61eb20e6c14f13b507262c78e2701ee0c140af417985be00943d08d6682b3389c07b848b060a07a42c780db05be12fc07887e3004a056407b80db077212fc0bc81e914f621ac6fa4179829e00941c480f7060a270c2c78e2713b6057e20b8e9e82b3072c65f8417017e38cc5be8a29159a14ac118855508220204333414f954e2a6c7118d0b170903de0f4858f01b60b7c25f80f10fc6009425180bf01ee036c25f83b9004a1c9c56b814f0b1e036c16f8025097e128c05f81e901e21f8c11b85b90cf60cb4116823112c6085c20b831f0b3214ac5be85bd0822176c50a40f781ee036c012814f87fe359a07bc5b9065a1b04255838b0f0608b4118852b16fa28a456685bd08223b0c44a40f581b60b7c3f184bf004a0c9c4468b830b1e128c2dc80f50a56053c07b8736829f07a419684ab0e561c4c5c687fb171103c61248b8901b612fc012803d170a1b641708cab171a06c42a68be3014610c425980f081ef12fc65585a281eb1f8c01285d30132191a06dc0db0db203dc3ae80f5022f0a945c240f781ea2e145c1892d0b8216fc65780aa81eb036c5c6877904e503c65c1892d03d21aec66a40db804a036c5c683b904922e243f184bf04e60b54161872b03be07840788d671582110c14980110e1613f40358caf1d6212c434586b681e309cc161872b097e009427b82d50712036c00787e3170a178c3e48ecd1856177c1b7830519f6238a06dc5bd1d21028e01282e307fd02662de8bc306b900ce06880e107ed007e01986d9004a007c04c80a19a6e16c204cc01f00661b6400284bf004a09241618b8901221a5c1828033170e007c1618249171207743f1872b097e009427b86d90e96003c049c005018a1a5c15d83310526024c4c38ac118ca218c5068b1f1cf61952049cb87170a32bc61380aa81232e1c0ee87e30e562e0c2c785370cba26ba038c7a11705007e7218ecb0066372400f800f00e203d44198e0f000a1b6404880930f46367c3ea8b87171a0ee4565849b0fc620ac78c801b1afa3d6438086cf097e00947df809900662a4c36c808e81333b7c12487111a422e241c381dd0bee3cbc2278fa906660cc421b8ad517b61a6c46683ef00de29a459e8099077a342c484880b170201ac474896f0a1502665c283070bc62672049ce05049102460198dc9003e01c47078a93003635f436c8e431c323ea44d68fbf1b3e023c7218ecb0066372407a88330faa003c78c8b870db23d6438086cf1dbe09243888d211c0a0e1c5098bdb1e5e233456a869b1dbe3b2c367800507de01bc5348863141a1542038c2a500e1023e5c387e3105612fc012807585be218c2d880c507fe0e7c18286b10bea2262038cdb717e22e146e48b871cc20ebc2014033952609245c48b8d077210e4045803305ca0b9c25f898d05aa20ac0478075109202441f685931216219c007800501320f7c0b1842b00e2088c41580a1050e105c08b89bb126501c65c683b90872022c1248b890066263425f807512160b9417382d5004a20ac047884901220fb42c9809907be058c2158909010a219c00d8c3900e2094c0f58093113502864158092813309245c48b8d077210e4045803305ca0b9c25f898d05aa0094415808f00ea212404883ed0b2624240428867003e006c6808c39144a286c038825303d6024c5c481c9097e2e341dc890b1056226c21581f3082e3a7c751832c8127237c573407184922e245c683b90872022c01982d505ca0b9c415898d097e01d44248a1b144a0724047809107da164c4858867170a114c33a84171d3e0cb44c1807081232e3421c801f003625fc0ae867d07be2a4c2604075971a0ee421c808b00660b9c218854d00e9023e4228b8d04922e2425f83b90872022c019898d06360b5417382e510ce009436c882b00ea095412981810a9a2a4c484899708620fb415085f71216164c24b83d701b602fc5c183a51d4a3abc5df8cd30a12101c277814f0f11022e22d80910a7100ce019807480f303f46a24075970a32bc0e98071970a1b645c1875d054900ce5c6800510561de454980710aa612fc5c68c45083a15340c0802504922e24129825507721b6436485f7092601d45c683b9097e09245c485f7092e124c59480250ef610e46578863152631142a6877904aa00cc00786d901b6211403c87e50b1e32bc2f8882b030209245c489bd06fe2b8c6ba89dd0b22334c46e88db1142228c66f82bf1232344461c89ef1cae3354577841709fd01e63a0836f142e0a242de8099012e18e411540759706031429386171a8e1edc13089bd0c4209e40fb81e7100d01c65c68caf030215340128331086e10c41498cf917022e0c03589d500bf1f9439480538cd626ba019c24917122e341dc80250db212fc16f803d01462e14170854d08620ffc3bd85f717062ca42c780bf118222946b98ae30b7a1842007c737171a218c019800f077e1e5c5d08a930bb9003e0128053170a094c007886301260e1402f86f517061f9454980710b7a) (ReplayFast.packedGroup 6 0x2e1c7df801d1e5e1c0456a869b1a660f2c6be811710120f0c5c481dd004a094c02a8333010a15f410a8daa805b0f0c00f8e5b003e2e34012826b005a2e8465788090782110c149838906de0c147d48fbf078600746e5881700fe2e1c00f824917122e34012826b005a2e8465788090782110c149838906de115c044831503ba149c02a892f17060b34035800500bd01fe5c2807f1b6a2e1465782491c0a390c0e98d45083639d411c8c2719161cf414187690fd101fe02c841b009624c44b785870ed2322c3f486b680b3074c6a2404b803e1c04797800f1e320924702826b1eb2390c1a387a30686367c5ed88fb11dd00f65c281d3170500b61e18aff003f007c03f824917120774161802d097e2e3421d8d0b152620ac2a98b84803f007c182807f171a126c25f83b90bee1cda00fcb8d00fe126c1dc82df005a007c25f802504922e240ee87e10bee12246878d0b170e2e1454a804b007a0ae42b1808117061bdc0b18b970b1e2114245876b12ba275c02c408184922e2403f801f009600f415c8563005a2e3424d84bf077217dc6878b871a162e1416f8a950fc212240ee8025018a0e7c02cc0d110561ac404a812c80972e341dc84bf00fe126c1248b89005a17dc6858b85152a343c5c387e1091231bc2fe8024807b092403f8b8d093612fc1dc8b890bee122c124802d00fe2e3424d84bf07722e242fb8d0f170e1f842448417004a1c3416f803d17061fac65f850703961dac3b8403d804a01fc25f8b8d093609245c487e109121c341dc8c6f05be35343d0402d80fe007c25f802500962e341dc849b005a09245058cf102c22e240ee84010fc217dc227848909060ccc198803d171a0ee425f807f093600b41248b890bee0cc419987e1091207742278cf1108a0584505802510ce0b5417383631292167c0a88059152620ac61c8b851532140a01ecb69154e029401e86bd0ef2167c0a882b300421c2c67c82b50b1e01ac1fe87e507e220ac43188e90cce0fea01ec07f04922e240ee801f170a00f416182b3084e10a415a402d971a01fc39b8b87077212fc0ee844f010200b43f585371582179c27140818b62023c01280c5171a01fc39b8a9310562e1c01687eb077212fc24d85f70666077400f82b90ac602641de881d12121c2c56081030212042c11786b10101026606c80d110562e1c3f5844f170a13cc282812d0f961ef46348658811f01fc39b81dd0586009436c8d36805b2e3403f87370fc212241dc84bf009607742278b87005a0ef432b402d971a01fc39b804b105600945c187e109120ee425f81dd089e007c40e8cff011e0af4142802d15e5023e5c187370096026439b807f003e07745c6881d19fe158c1dc84bf093617dc19989091526012c4158025018a0cc43f08489089e2e1c1cf824b0d62023a04cc07f03ba2e343f08489077212fc2278b8710c62834420408f927a0254583812d082d02060b1863080ff2e340408b8704922e241dc809917c6009405181b101021c040078f1904923cbc7218853011e3b2c4198e051c3214846cf87d506861b647ac8fa917b60264051807f06ca2b5434d8fbf1a663ba44158a930be21b3c43180251dbe2cf4534806f07de2cec1ee8ae710b61512051c08f05490266047811701323b7c721808110a6023c76588330d9e220c5c3824917122e34797804b1e32381470c85211b3e1c441ca870115aa1b647ac869b07a612fc18d843907723efc6e5802504aa15347d48d331dd202ac0408b87171a32bc047882b1526153401282491712095425f831b08720ee436c80a3015a03141648cf90862242c7528eaf02c63a8c26c40ad810209247028e191b96350c20d8a130132275476f8e4310a6023c76588330d9e220c5c48f2f00963c642908d9f0e220e543808ad50db23d6434d83d31f523efc6998ee9003e13746628b3d14d201bc1f78b3b08c902ae5c18d45018a0b2467c841b0862284c2ce8ea51d5e0f347e983ef00de29a459e8cc5168a2c343a740a38b1e275467d8d03060a12ca04cc081170e1b6404784bf004a0b7c01e8b8505c220ac6558b8d0a9a028c2188b830ef6242c3f2858f017e230445280990c220c8a047c081170e09245c484bf011e0b0c36c872b03c22e343ae8405170603f45c2408f85aa09245c484bf004a00f41cb8b851166265c36c82e10885020606d80f101022ca4611824917122e341dc84bf0bee122c18282df0fc600946b38ac1011e058c5cb830b1d420dc44e185f515c5023e3f180730ee20d442ac8537170622c445c812912ba141c047839f12ba00940628b8d0b06141c16f84bf19f625bc5a58b8504361d14571408f96262c844b484171d0e2cdc18640818e6e2e340478b85010202d405c80bd0155020601280db05be03c425f8081170603141cf8225011e2e1407b86b101ea1f8c0a58d370b7621ec0568b4d0726099c14a87b10ec21e3c3e586eb089a33b455785b50f6612543ac873e82972e1454d8be108d503de5c285d6811f12fc06d808117060e7c16f802501e2359c10d86c9029e023a040c0f7060a07a42c780db097e0ee407887e3004a056439587270102053c0a589c31a3627740bc83b9097e29bc0a6815e82f3057c2f38e830299052e06d80f7004a12fc0ac872b0102053c18d872701e2122c1988333060a0b7c0e5896f12d625a44b681c912de))) (q (q (ReplayFast.packedGroup 6 0x7c0108a93105600d40078863195e00b4778832d007a007c65780351526218c0168ef105060a840108b8d00be2e1c223826b004a15341708af504fe0ab4025802100be2e1c00f8b8d0a9a32bc01a8a9310c600b477882830542009457a832d04d6230446388b10a0e2b8c49489bd1d7e01c2025c03719661e8201ecb851502123463e88bf03b62af44dc8c8b0a0e1b3424f4037970633546b9402d803e218c01a882b1526008401680b915b622bc573402d803e2e3402f8b87054a2e142a6802500420b842188ba1195e00d41248b8904d60cb414182a115ea02bc48a8de30ef62e0c25d85f6801f003c721805f102e0924702801f105601bc3d18d9f1f523c6401a805f049238147218ecb10a620cc00f87011e5e20ac7df826b1eb21f54690834317b6012c01e80e1161a00dc662802d142638640768b8704922e244158b8d0042126c5c581dd006601fc18288ff065a12245698209054e0152037cdcb170e007421f81c1005901561248b8903ba008401282e110260fb40428215040500b66e584cd06d63984392802c806b02cc01a404b803e3efc010826b1eb20074498847e807b007c1358f590df61b3c1af40379d962cf4797801f1f7e09ac7ac8f1909aa314400f8fbf004209ac7ac83cb01023f4c7ea8b3b165e0fe407f4035937602d41f94021803e0f24124803d003e022c5d08025006e2e0c135802107122e1402780c51712094c5c38d6b05762e342a684311c9639c43074021806e35140458ba1003e1c04721803500420924702803d1b6e2fc41d589ad1b3e0d1c70c8b85001e3c641358f590e222a4c7008fbf00960084139404b970e372c02a81c1012a3cbc1d44037803e00dc2e085bf0b6a396c0444037811e01bc01b886313aa022c59b80210be209247028e19006a284c721861514b6153c0258cc5168a2c34091864508d1023e2c787e5190a022601b8fbf007a36dc5f88dcb1f520222025c01f1f7e003c78c803504923814721803d1b6e2fc41d583470e0200844d68d9f0e2238043678ecb01162e8476f826b1eb2012a037c01f006e3efc0078f19006a09247028e43007a36dc5f883ab068e1c0401089ad1b3e1c4470086cf1d961f940458b37174217c45c28edf04d63d646a185af125a152c02a8a5b00972cf453484d100de04aa01bc5af01162e84380803d1b6e2e1401a82491c0a390c02587e501162e8401b801f004a09ac5c680c5007a2e141248b891ad6153415d84311c96041c3074037970e2b0429b8cf5006e18cc426404b9a8624b402a8dcb1cea012a045c08f00f3007c65788631526022c7788cd480970924702803d1b6e2fc41d580351f523cbc7df80790095023e380808e812b35147028e7516b634c45a28b0d1d2d023e01e8b851f7e35147218035004209247028db717e20eac4d68d9f068e003c78c801f1f5203746e580551cea23ec700804b1c8600d401082491c0a00f46db8bf1075626b46cf800f1e3223ec70c801f04d63d6400e8719084a1344037841e81171f9465780250f5a320439287270bf6152201ec03d0865022601a82491c0a390c1d58347001e3c64797801f0e020d0c01089ad1b3e1c4456a826b1eb21a6c1e986cf1d9638645c48edf1a660f2c0408fd31faa2cbc5e0806f0bca385a03cc00f1e3200d41248e051c860eac1a38021135a367c47d8e011c32007c1358f59003a022201ec03d1f52022a01ecb8d00f200f46e58b87004a2e0c0628d4504922e2400f826b1cea36d415282530a9a013c6b583890862392c15d8e7106e5022e0108fbf006a09247028e431a8a3af41d58347001e3c6400f87011e5e0d0c03c89ad1c32284c5c4826b1eb20074248804b01131c641d440799742016600f82fc807b007c167805913da27bc53a803c80b3007c72d403d9dca2e7201ac01f04d6009401a803d006a10ca01ecb831a8a0314201841b06aa372c6da8ac101ba0a945c68ba1071235ac2a685271c96219c1508ee51c4900de4ea8a60806b00946db836b06aa35142d7835717261c943938dd4805b01e475e4021803e017c65780590be22e1c016824917120774702801d1c862e343e987f7090602244318a93006a007c415824917122e347d4826b1eb21c040078f191e5e017c40b8e051c8632bc02c834706862f6c0168acb1f7e1e8c6cf8dcb170e077400e807f004224c45c28db707961dbc73a8d331a8a350c34d88571ade2b545d087111ad6202a01ac2391bba377c0e08035038a071c5c2803d01161c0c1648ce71c9a161c5cc84b7166e0b0422788bb006d008600f8caf00be372c5c3802d004a074c17e8d451742008473a4089971a3ea400f805f102e32bc02c8fbf003a012c498800f005a2b2c415807e80b3372c1b5841b00b10206473840b073501fe4dd880c804300846da405f80be21dc398405f803e2b0456d8c2680ab2e1c6e581c109a500b600f83c304922e341e0802d015218645608b8700aa2e140e08db71f5209ac7ac8edf0d9e390c76588531066220c0078f191c0a205c36987a31b3e1c440aa8bdb1b963efc00e8f2f0e022b5434d8d330796239c6be839b03f6102c6a18b2f1cea13a202acb8d078200b405482a4805b0f0c00f802d0c322b043698249171a3ea400f826b1eb23b7c01686cf1c863b2c1e186191582214c4198883001e3c6470288170f46367c388815517b6) (ReplayFast.packedGroup 6 0x243c2c68568817b02f45c140c3828a067a060c0c1018609fa163c29b1f690b1651d8c351469016e02d811285871c7c57e8aec858320fc3cf42bf9072258202cc4bf00b10af61948aa0857726dc4e08b9a80fb29ac6e58b87170a36dc0e0807d17ed0a3e14787f2836329ac0d842b994d601f203fca6b00fd065653583170329065e18b8a6b032e391a091ca6b062e048a038ca6b062e01c2063ca6b062e031a03cca6b062e01e215bc00b109d05460a88500856705443fc42b1851e230a156c28f11790a7e1478fa285370a3c7d24299850e07a441b8a36849720f4125426795ee099a14aca770f5d0a2e29b8ac51195071e18b8a6b00e215040918bae838b1f9439381c4836b208c50e400b94d6071c0da8dc9174a0a2c00541b5836a002a147cf9913f63e6a145c07d00fd096e12d823d12bd08b61168b8685030a1c4b9882704ba2262103c6350a32081c60c860484f3210c51e4271970a2a94135c679093908c6141867f0461091622a824484cf27943ab422f92ba08bc4b38007050d07162c4876c80f30714175807884630cec1184129970e0534348812884c3237c50842559402092e40f879e8493259c003895c825304a43d94245850e196c4128ae4846f19dc5228a1a83f31df40fc4231850619a43b2422f906a259c12d88d4845b2ae40a6422b90862adc46a422380a2137a10dc5730ad1085e29b80a8842b15e449f42098c4a30841f542078a3218d430441ff9526278c0ff4203885e1062100c6910b1e2c8c3b64139827a04e430241ff83d225ca0fec33f050507ee0f281e3121107e6344877483ef045c0f4851708ed07ce4f389e9050507be3bb8c370ee507a65218a45050d075e2378922835f0674489419b8b8e1eb20cccfad1f91048e0918df8832f06540d78e34832b06540cd8e1e832b06540cc8e0a832b048c0cb8dfa824701c40ca8de480e301c40918dd0807b0a840098319007901c606380711b7902be4f482a70d1a19c405741d38fa20b1c4dc8aa916122d620e6c4c7056d072e262829a838b0c240e240798612352403c8800818f0c24063869283933f447f1400b801637c20e3c00b1bdd07166a480c680ff01fc6ec41b580fe375a005c07f0016376a03ec07d1b7d01fe0da8391076a01fc40c41b580fa370a0d8c07d1b8106be70d819b9c0e06666fb81979bc206566e6812380e236e2063cd5f00f101c634c87ff075a01c41b3407d86b20ecc0638d8500f901e61a483b100f20d4a08bca3f1482048c08b4053800a014a0c9cb85032e2f3c0cc417b857e20120bcc2c51661058e15e86aa82bf0af40bd4159840e2e220aac6af170905467ff8abb2001053e1bd839906ed05365c386910ab105265c481490ab5052e5c2814904a60652079c133027a223a005c14b0d520bcc00580f28297371c6e283010656361c03f86a4826b16ac2d68282825b0254141412b970a06045c281470372066a051c96701462572091c64f0ca22e6a08bca45148228fc52182870c92192c5cd410b9fa6291c7ea4109850e15b420b893a820f1c243828b9a820721a414140ff949e292c5cd40fd949229345cd40f793f227dc14140f592ce30844b040a990862b14253408d970e02a45ea808c81e328d46268a3881bb1a3451840a3800e028a06dca41147e2e6a05ec62b182618b205cc675050d02be38d866481572c8c05540ad8dce1b7a055c6910ed902a60da8b8680df01bc42340a59076232a051c265050d02663478282812b2e1c34686d6811f25946278962811b06bc5c3408b919e31344694089962e2e3a040cb870dc230d436d405985aa0162005c00b1b3101fe0058d9680fb002c6ca40798016364a038c00b1b2101be5bf82b080bf2dec14c405d908628c202cc38106dd01564138a431441014e4138a4310b9012e47b88f9173500f6043807c801736346c786948013002c5bb8008806f2d5c005403596a6002a012cb2d001500864ef800a8007204400140078b36001a00fc561000500762ab800280030a04000400f801e007c00e80210049003e0078a86804b003c1a04021801e327a00fc00f0abd0076656800f971a009400e80350042122c007872b003e09ac69b8b830fca16f416580371752128a01bc025003e09ac010800f1a6e007401a8b831012215401a801f04d60084012800f1a6e2e0c2c7801d0b7a025c1248b8917c6122c5d08b91006d00d600f803504d60084012800f1a6e2e0c3f282cb0b1e00742de848b17421b244eb838906ba2e34404890b006f230405f4035803e09ac0108025001e34dc5c18078805b32bc141401d805a007c5d08021001e0b2c012838904d62fec1ba89d7171a34dc1248b891706163c02c8b8504a60a7c2d88249171200940428b8504a6003c027801f04d6008469b801d05c2153448a828b04fe0b6c17f819303de07f40a38451050a01745948135017e23041f8402d803e0084012800f04d60e2469b8b83142a2a4c5c6803d005a2e144c180350c3223243f28036807b007c1358021004a003c0504037803e09ac0108025001e0e241658caf09d634dc5c18cbf0ebe33ec0294035803e09ac0108025001e0e2450a8b8d005a2e14165837106160c3c65784eb1a6e2e0c65f83c313de16d40468cd50e4e163475f8cfb006e08ac1db82011182297c33a831d0a0d00b61988333004200942a68e94801f)) (q (ReplayFast.packedGroup 6 0x4940d541cd964605645188689062d0596682843082b32c8c21a400180020bb45c18ba100da0b7c1cf836d0b7a285c4e18158807f1f2459180a7086a144401f833b11560bc20acc7c9166e29cc5a081cb069d00061768b8317421f2416f839f06da03342de800102c903d620b80f5050d04e65858138817307a45118365017104e655283008247083c10e815881072e3c38f82d6800300045c789011636000447a407b8b8a048a037c32d0715000600086ac80bf1a5436581aa80030b7c25f8d67000201ec19b844105da2e0c034805f01060a5c14e81cd0c260ccc687806f0002343c54a87c9066a01ec17682fa80df01bc18882f905ee34142ca841880bf0bb45684001897e0b7c1768b83085e00041e3805f077201a42208138814f0fac0538282839707dc08b8577051d04e61cf837901060cf417a829703960c4202fc2ed170610bc00083c71ad227ec4168aa5056a04e421783b905da2e0c03689a500022a94034882d08820e7c041805f053a073403788e110c2226209cc7c91376147444784c90b7610a45e981390cde0154143442f85be0bb429e42b58cea291451041cb80de072c15a44298206268a20fc3c7083d109e58583f087d3126c1f4441f932e110a20dc86308232a4c4f18a8888171ebc61487b4880b28ec61b8a3688071f643ba43fd80f236ea1fdc48915fa2f921fcce1503d1085e4ea821687ef2c2c089428b9086275414541138af2044a1b5c8d906d50fd654e8a3f1449064e0248192829b05345c3421592de08521f9cb171652139a1bcc74d06f10fc614181f30ce228720a6c2830a6a1f8c0a643ef90460b021f6c69104a90e5603c8e78870f07a413c42559646210c184419790760952082caf1020a283a0cace05032a2e246988d63032d05565c185bd070d00f60aa8fda802b004c00a803c856327e438d839480ff01fc6c14231856208c21ccc39917090d0e5538342872f341c5c3413d93d20e5a099c13302790956483825485c70b8c5c143eb8e4a27a434787e887a703dc1e9422d8fc608b21f2c3270649047e393858d0fc602aa02dcb83023e016a186cb870fb60c321f1c0cb08610f7e193838514290f76347835c82fb2e140be89108437163410d4197832e1a7204ec09d17050a7e14f8f4d10350cee20b81e906760a1a1afcb8717061fac1af43d9850e00142b143d783d228ea1a9c84306a50afe5918047082e0afa1e9cd1b06fe0a0a177c32705dd0cee41c88290f3901f603e8d8085e70bcc6c042d3971e0cec16941358b4204d4304437596160dd2169cb8f168e0b4a1e6cafd171d0f2e549831e833b067468843c99a5e36dc5c28b831a862ef401743c3948620dc51d43c192b217e21dfc0ef01b203b414c43b78cc200ba1d9c0bb1f950e5e38a8396839f34bc6db83b31b3600140e743b58a5a301a1d9cd2f1b6e2e146cd802f192d0ec63448a450cee1df40b143af8fba2e0a1d6c1e9146d0eae4f186188753278c55b86188737105c563828708aa312c412879c87331b9433a86b4872f1a3c64d43958cd21a0c3b24393961607fa1c8c585011d0e3e5848b031735038e071843087170a0c16ec58b05b90e1e3f586c518761ec21afcb83170e0d7c29b89d519e50b0e4fa8b47162e0b0a1bfc81f0581044e4b7893881c7018408980e30f290b4e5c78afd05a50d4e2cb835282a719bc5e841438286054a07ac83901e9084614381e9042217e21bac9dd03fd0dae084828286d3162c05f436793b20ba21b2c82904c90d8e0f48a3b01e220dc344828686bf165c59a435d964601721acc68901e10d5e1ab828285db210c4ea858f164602fa0e7cd3b039d00be69d82ed005d071e69d82ed038d06561768d3b0329065e1768d3b032d01e61768078856f34ec15b400b9a76002c6c5435781ee0d563478a3086a7275429988ca869f2c8c4f188431475097e59280be824b1a1c522831c813b097c092809c869319f42f7415382a61e621a3c52513e10d0e244882b144904f6079813d18a6225a0aacfc71e9a0552132ca431449097641b88d0847b08f412e82c4839f0bb43768b85039e049c017423f847e099416242359712094c11a432b86ea2fcc1b940c7818e0bb2194c53713aa235a192c385018a0dca063c0c700f2345218fcab913c62a0a18eca37189e28e2100c7f50401055614f8fb0820f041c0aa431b88fa12046694319971e2bf44808756862f115432d851b141d0c3e591858d017d0c365c386870dde1eca185c96f02da2592184ca3118c628ca178c41705e2161c04743078f761f6c3da42b18e421c8c141407f856233a403f8dea860319e441582ff9436318c50e42fd90da03064f18ab91af500f6060803c85e736dc16d8cc885df0b2c17742eb970e14dc17542f1882e0a1c41c896685df0e041bb42eb970e1fd40a64025943a0094510429b8d460a6a158c07f1bd90a6e14d82b081770a6c7db40b7817602da125c85f04950956435825485c716bc3ee863707d50b7638e8573121900f6006803c85b706c433941238e2e048a16bcafd0c5d0b4e38f862884cf2e3c4808b1704cd0ab65c38ab90bcd02de05b88ff107e31ea0cfcb090eb5048e2b9819e80e322d4156402f80e2048c017405f905a017a168c9e3156e2512164cf4d053f0a7c278428f8c0e3034304427f91da0a3a081c86f0205017655b805c833f) (ReplayFast.packedGroup 6 0x16bc0ee8e191a5e07840ef872b179238ec2ff85fb005e01f474c402f818e34bc03c8d9c8057005c03c8802802f091c6db8b8505e6203c6dd80171b920eec6cd8c0f16563a040158d45039e018c1798e29101e36ec6db801716e500ae179880f1b7636dc2b5801785e6203c6dd80470fc638641238067170a1cac03b802f005616f45b880cf1c86387417d8257073a19b45c48e21002e0cc471b8e2d1796079c2b88dbb0fc616f470e8b891c320bec7108e371c5a079c5868b451c5e1cac61f83310056031400b898f168234bc5b887cd04ae0aac57a80e4805f01dc179880f1b76011c12380671b6e2e143958e430cda34d40ef81e10ade34bc0748431064e0cd40738af500ae26ec07c8e8101a60364330802f1a8a0802074cb8505e636ec69a81e10ade34bc3c3872b131e2e840ef836d10c6242457a80e91cdd043e6b58da881f336dc5c28e770af63a746a289b1076d03a61798d351b761cac4c78b41166e2e843f18bb107b6039e1798d3503be2e142188d6b01cb218c6dd872b131e2d0459b8e1905e636dc5c28d1f137638dc7108e0d05f6380c70285af03e207b474e8d45005e31ca03bc2f3101e36ec0238e19048e29c2023c2f3101e2e140e08d9b1b76091c0338db70e5607740b08263171208843e18e771a8a0f9c023872b05e607745c4880f1b7639dc1108263170a07046cd824700ce031403b80e901f206a427d80e501ce10e40d18789154e218c18f40f984c60774110872b171239dc03b80c513ae0484422811904c605840f181e5023a03e407281b712260aa40c483aa81d31cac0ee8b891cee078c6db810f022a06d403580e9124610c415781cd07860dca023cd2f038e356c6ac81270c9a194c3f18e1d177216dc2d985cb0b9a17245b88893047603e40db8913000a19840238691164603dc3a3821904f108ee0ee8b891c3a098c0f1872b021e06d411d41218e5607745c483e704c639dc06281e303ca048403582a2824313ec07483a307d2048425a852713c6242472d43c3815e37f2123c3c3158201f44078dbb00f23514063824687872b045c2807d101e36ec03c80c716a9019e5c289fb00ce0f0c00683cb170e01f44078dbb00f2031c74d43d980f200440068db7170a39646b58cc7039d0f263a6899707910f564138a4306c10f2e1e583d3877207da1e5c86307950f0e43183c300f2351439583a9078a248c714820100f90f0e179880f1c5236ec1e283ca874f045c12f439d8e5630547148b8903eb0bcc1ca807c835f2e147168bcb03ce06ba0dacd450e7601e466340f183ea087c07840a593ce06d2037c9d5014a01ba1c8c8fd12790cf62d0833c871707a4202438390da10421bfc9e303d20a1c4138d18847f105c1c88286847b20e411f823d00a50d1e1a381fe867b1f0c19e41239b4a05140914131826223521bcc0ed01b207fa1b4c689148a278c51a41298506040c09443679646309c1ab4361944a30c4510420984122e0a1adcb1d0fe22ad41b343539572049219ec5751a81075e5948b1703ae2e3a16cc18505b218fa19bc77502e21db2138cb850a3a09c2197cb870a561ba404042f993ee0be2195cb8903ba156a194cab70785090e501845482531bfc12140ab970e02ac2c38b230d222c7c094828703d220e451e4321958230ba18bc3c708610c4628685288617000466b43098a6a02a2181cb870a6e2b1404a41c7838e00bc5c2430188aa022a0fec2830a6207f20b2c2cb02c90bee17983d4827704ec5c242a3873e275c42184a68373272c0dc40b381660a8a121c9e70485086e481821a85f323fc1bf42c392020b0a043c32f010d0b7648182dc85ef2adc6d142f5956e106a16bc82b067108ce54a80b88373275c4ea853b0655057e11981b902bd0b0625e839d06ed0ad60c08b84840f081c14342a3956e0d4a14ec7c31a2e102a0d6c05f03590a5e5918587017d0a3e57880fb141d097e3e186050c0e14642ba81e8810f021c73941ef95b21c4c0f740dd93f22ae406e424390420b0210ecac50651083e56283088327064c14241bd954e06f2105c7db0fda127a0fbcac507d907364e588751086232a0decb85037a01240ce400782da001c49c417590c62adc0ba41ab9086097a0bac84313aa232a0b9c2df15c105ae0b9817502f5000616f800080cb0cb41e9405f84de017a000c065171e2bdc000835a816f2a544f1814880cb0a9425f80650f92000463f80650f9200043d84065888216f42d785bb170605ac1cf83351a1e0ccc1988371064227ec2ca80b710e601920b4c66f13d228720b2c38908623a320adc30b12de159a0a4c675148a17e2080c3d9029102de1f78064814f15e460540658526029a01fc499074e0e0a000ca87169a000201cc369050500065a382ed17060e7c16f8ba100720bb45c182df1742299c000833514f600fc00082df174229cc53b8a7b066a299c1768b83073e34dc0628745016e0bb40008b831a6e0b7c5d08d2b00ca090a05bc843039900fe421803f08820b7c6878419073e16f41b886b1016e2ecc5e88303054e059201fc7c9016e0a8c425813b007d01965d082df17060e7c062874514e629dc53d8a670f521eac3d280c51a1e0cc4193833500d20b7c220882b08c201941b08891108a147c6498d050506040421881670e5a159c0b4848912de302460a84731652082c684826302b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2053c779066a299c5c28a77161633ec3e08679153e029c11941418e2605020ddc9cb10c20c0207cc1e301f106765c281bb04a20672029c83711b2014a03cc82b0e26278c1368361145628b45208079066d09be3f384ac84db2c2c1b281e9078106fe2d780e1037d09ae38d83e684bb115412e82868343105c12340c38342030a12fc8670e89093e4d28390849b2adc1a7405f8e26161c3bf805e848f15cc481893884772c2c41589f3134a23f44ed8215050108ce5c28a950cf2093c53c4201840204f46578bd0811b02346f9420d8402083210ecb8f162e0c62106c5b30b6e2a4c0c582408403023470e41f9964607e20dfc0ed0679050656c895682631c7c5c7405d90862adc51d820d00b903e607c81408137278c119408d8e26026c0468ba10ea9026e04684bf011a1f0c4318a93174234fc53f8bfe811b074410e86d104de1f0c0358121171e0ea40c081310772023454987e517060f9c60e81bf05ca0b9c5fe87a701363a5a0dfc439171e09b40df81bb07720c9c6228a1708420dec100831b08f104c610e83a902422e3c368806b02621f945c187e70fb20ea40908b8f0f8608ec55b81ae8477307412382e505ce2ff43d38b2310862a4c17a8ab7069e0da45938b370475091e5c787e517060c9c55b8a1713860e143f382f5069e2cdc3d483a6826327ec17a8ab7082610245a68b41166e1ea4098831d022e091a125c2df0741091e51f8a41064e0f141e3887904be270c15d8a17075d09064158426847726dc06d422f8b2606aa110c24907ad08765c28679090d086e4f487e884330ee41d64201892e124c5cc41cd956e07320fecab5163a0ba20fac2d507121d020f8c00105c22e120f6c0c90579079e06384a880b72e0c1cf805a80bf1dcc02f842a818f031c6ae8de917be008a0f2c9d7099e2fec1b84161970a2a940b041cf89120bfa0e3c17912fa25e414341b78f9e09c20b0c51502c1039e4e580e682c71e340b141b590e20d1a03fc07f1c21002e03f800a818f031c16d41b1818e06c20bdcaa502f506be5a68382835b1df415f402b80562e3a0a6c7270e4a05320d4ccd503f901de0c18076805f00bc5c741a396820d6a0c5c86b05f102ce05a80b282ff1c5c10d417b8cf207a44158b0b144d05865c287c104d5057600082b4828b2e1c3f58302826712b45cd8ab111a904c65c3826f0d2a06b2097cb890ac60caa004c7db0011049e074822e82432d1c4f282f6823b2e1c55c809480f31f9c03c411b970e2b140a64027804e2e1a08ccb0b07a1029658580a4808f011c5c74105970614c43f582088007279c30e8003049503e60a280eb97122c2c33e882b15260bfa074c1311195039e4308e6281cb1464099860081af1a540ae835c81a7237c08240cf96523a7a041c691041d002613e800904f609dc37386eb02f501f643382df08aa08aa03cc545080612b203bc3c71b49019e43382df0515018e5c28aa50a2a127202bcb29162e13b2026caab151a2a22024cb8f1202020a023c3b91b9d00ee1c482cb1a5500be23a8c0308d900ae49183e0802f2d3417e40118022350c03c82f313f9004600b8d4500f20bcc4078dbb0022218c3988ac50053218c42182f906cd006e421821c802f2e1400b8b87003606041d4401b8fca16bc395802b002e01f44078dbb018e34bc3f285af170e07747218e190cda2d8c7028e0d1c4238dc5a280290036001474085a10a5a33ba015cb891be500a65c282531b6201240d74017802e1cac1004027958a0baa00bc7f503ba2d8c5c44011802e36dc5c280111a5e031c179880f1b761f8c01380111a5e031c179872b002e203c6dd87e318ee2e84721866d1b6e0b6c014804d00ce2782013cd45039e071c1a24023818e0eea008c017170a00a40088017170a01346db872b005e05fc0118027170e37240158e7714ca0e541dd87c31a8a191c17980d7101e173c2ef85d90baa366c5758b2b008e3592017c02f00f22dd2017c2f3101e0e744c240119c8600ac336803b02fe0e74008803b018a2e240ee8e1903c238145c28ac1005e267c1798998802301f44078dbb00f200446a2403b970e372401d4047849a01e46dd83d9025d004606385af1a5e390c3368011002e013439580c50f262e2470281dd008e1bca01dcdb70572374c5c28b8903ba00bc4a740298e5600a45c481f50052390c3368017170a34d43c8802900762e2423380c500522e243958017072a390c3368d3504420794407803b009a019c08d403b9712390c3368db70e5634bc3e180c705e6203c69a8dbb044239dc6a281cf031500a6721866d002e01340338db7170a1cac0ee81e11c3200ac1cf8af50052078400b804d00562bd41cf8be31b6e0ae45c2872b04a6031401d82f300fa01e41ca80ea8077005c5c2802b018a0e7c0f08e430cda0134395880f00762e1406281e1009a2bd41cf81dd1b6e0ae4395898f17421d4420789bb1a4a37246e984f9005e0eea01dcb871b76103c03c8240805334bc06382f305b6203c6dd87e319c2263c5d0803b004616f41e4843105f600a201dcd2f018e36ec6db82db139900ae3958b4d131e1b0c03e8d4507fa203a00bc01700562e24702804700562e24721866d002e01e46a281dd0fca031c2d78e191c0a34bc12380670e5638ec2ff85ed0bf600ec71b8e211c1a01f46b040479c8619b403c8d45018e) (ReplayFast.packedGroup 6 0x5cc5c38135041a0b8c53689e315260f540d1829d10d620840268361148a290415d8174802f005c5c3820d04d60f9c38e887d19ca04a209ac1d107522d34087800b183a2e0c09a4047897e191c0fd804682ab2d3401a81550e262e1c3d6819b0b8a0c8201fc4b9087a00fa0aac0350d4d04365c18b870a560434104405980b230740aa414787ee0e4a093c8770b2e0cb42c6896081fb0e6c1438245137203f205ec0bd020f18f4083403d821600f208ac51b089104464f18110815b2e1c3ef80ac821f2e3c4fa871f0439030668d80c08167051c142402d816600b206fc78b02f103365c185af01bd004e00980cd021d039665780af17a1037e5c1814506bd017602e8126818f3d6414f83b281772d34734407b970e372c0e08194801b003403d40b18362031c08a40a790c603a2038c859170500f67ef803c80530ee4185400b8016148a008c6891646291455b89e304f1002e6b3800b01ca0a42005c3a900523b2c5c38d2f0362372c06380e50e1e381403f87a3184a055c76f8d210016390c41987d50d9e222c25f8b89131a077470c8f59002203945c4870f03ba2f8c25f83b9064e2e445c38439131a07840ef872b1526218c6418a171386311c0bf828c80233c644dd870110560a943888b851b6e004444f81c1188a008c6a78b5b1526218c6ba8fa9195e3c8c75184a509b601c47338d310d3602c479788eb102a0b2413f8fb1033202ec7f080df014e042c7ed417f9386218c1938b8708720ee425f8b8901ca26340f081df0e561f244d18be7105a150c0c08c450322063c0c48d0503660a2434a827482af055c59188431376309c415800315263a8c0ed828303e60d520abc70f1712039427a414782ae051a072c0e515b905360a68b8282eb06fc103415f958a210c092868713f6015c10740e582be1f0c63c882b161626ec2bd8a93031603944f183610482240c1fc413590562c2c4dd857b1526278c0c583d505fe08dc33881350a32144c39781fe822329140884165836e2e120afca9302ca3a9a0a3c14702bd059601488b7171200a462f8bf9171211ec014cab7152620ac751802882a329141ac414f8b1601e20a6c635076905064548940801701fc005412393f628c208ccb67171e2e1c2d2811916ce2e245c387e3184e151c1398b8703ee1282055c003015504665c3822717122d9c5c38da702322b0465780aa82332e1c0fb81a481572e1c3f189e3029a02aa01ec03d014d037e06f810a822b06c40f34107869a0a1a063ce4f018d029e15980a6807b042c380803c8207218c13040a7814e38fa07ccb8f161e0122078cac109c9016e5c180c500b502ee05d8fcc81bf0b1c0e4400b80162142069c2b710a1029e80a8150813f27ec10c408b97120764091407b802607b203bc1df00ed01e64ea81aa80d32cdc3e28a97033d01464e98b410fda07f201ac3a900d2312401a89fb00a220ac5858a93143a19c403d81f117060b741e283c70862265c045842d00f1022e04581030475022e1ef8b1900be346c1ba405180f62e0c1068174806b01ec5c180350116060458582dd1056029c0008a9304960b0c11b8c4913c6062c106842d07e2170443889f1036a0cfc20b857900a2067406982df070a0c9c5f2814f0582027a069c9bb0231029e1008174813f11f42c8408b80f62e0c5c2882b05ba2c2c3e0867900c62a942da8a1c80f7312401a80c504c601f403d8cf9062e08342ca809f1ce627ec04580d3014e218c0368a930475034e4218ab7094d01ee01a807d040201ec67c80f9156e10c415181af0d91022e4eb89d50372037c08a407b90ce01ec54985a880f703141c482d5014e08344318ab7108601ec465407d970a04e203dc9cb03c900d601a8069897e312201ac0350115017e4b7857907ee04644828b18806b01ec0ae844105be00d403e80c5073e01a4591805f014e1d144318374814f07c418583c702c901ee01a807d00f600ea03ecb8f1636012203dc0c51086218c03d896f0af203c41fb8119120a0e9414b407b8402029c0838035105601ec03e8a93156e0954069868904b903c64218385064e06e414b407b961623f44d28215164601ec24781bb0b8e0ec40f980f0820f210c06289e30ef2218c5498ab711960a8c06988d113960f9408383f712de15e4482813d874a0462083c1e902221152053c843161600d43898b850f8219e41f58003154a074c0318283065a16342b987490f0206b4187851b13a6271c083409990ce218450b4035806a022e5a88b8280f307c416f830b078a107a01dc2ed170500d65918b4d0986031401a82df088200ec1cf806902ba1d1402f8a7b06e900d62618713040203145918b4d00fa20ac0018509006a080403c87d90f5204f40bf8a73166e0d3c6938a4104dd00d60fc8a0304660cec43187130466210c04588d113ae274c4e38ab10e8a226444b80350a1e07bc0a0858d013101f6421871304ce0804062838905aa011422181e5054e0c3c55b8597119501e65a684c30e26099c1008843018a01e406284c307120b5434b81e5014d01e6415807d13c6210c10087a9027a05fc5d386fd13e22a4c55b88d1166e01e203ec23304861c4c5918a0303f208cc19d882b10ce01f457889d3138e2ac45178141154626e44e842438486275c3a2832284870c3c045813d174d08ce59181f9048501f659181f91406)) (q (ReplayFast.packedGroup 6 0x440128b85007633e400981811712001c2318431062e01646d24007800e142417a4007807612fc00886d900da001c36489d710862c8c14b830f03e61bf43478ab7014e0e1a012c01317122a9401a802503be07841f58072804b009402280b70206105c02985871339011636c802500262e240018045006a001c03d882b108612fc00882a11206013c33a80690206105c029806312c9013e25f890310562a944218011016e040c4f1841700aa3a7c4b2804f00c501ee1f5828280e7210c0128007097e0044415800305da0a0c5c1830f018a275c3bd86b10662088c0c4400d897e00440068069897e004419384850ec61f5a031c9d70ef604241f186b0808b009400382a7030e0f1c4158003065a0a0c05b810313c6016420b879900a619f414383390b02033c2f540258db200ec25f801100262e240228072800f0bb45c186d900f62194149801317120044687831708c610c44158a93156e0bd44f18059166e2d044bd8799170a19f40008063004a001c034828e80f7004425f82f500e101ce34b8d3708c6011a00ac011018a12fc39c87c715420c945ec898d13ae08bc00a4071956e2a4c34b88650a121b2450b82a3137a03ec06a40698f7a12b202cc9e301ad002e038800a80332e1400c805880bb26e4034404f87e60222023c007002100fe134803e807b330c008c011075100865c387e30041001e6208006805f310401740399882011a015cc41005500de0cb8b8e805331045f2401f9aee2e3a00ec231171d002658a8b8e800f2e3c00e84bf09ee00240038b87066a2e140098b89097e218c115888510c6210c05b807300f500760048b85171e12fc36c807f05aa0e2434b836f06ee032c2ca8cb108de1224552882b16522e0c4c189d702d2210c001803880132e3c0038b870846060455b80131712094c02784bf0db201fc27b8843094e01ac4a185950c86218c415822b01d2221c00e80090862030c4bd401d80262e240c0804f084612fc0be814b0862212417f40098d2e11c42378b8309122ca404d8585017d001e5c784bf000e13dc00e8489158a085c42180a9170601ac2978009003e085c5c180c5097e13dc054852f00d60c246b382d9183a1a5c4188335054e0194749809a803f007c0408861171223544d588891102221c042824e803f12fc27b8309042e2e0c054806b0a5e00242448c1d0d2e0cd4415800315260bfc01481690cea22141b54009818a12fc5c28d670846013c16c8c1d0d2e20c419a8d0b1222051c5c44007800e2e3c1e283c708be07d46b34007971e0ee456283c5078e265c4fd84bf09ee00f442180a900d614bc00f8335064e0c5c11082d916222c7420b8b8500a6023c09c8287000e05bc0b88b8900e62c14004887f136604ca00fcb8f03ea11d404080e7171223f40bb401d971e12fc239847109ee2b045c78327066a2ca44318a0d09c206344318b29108608ac18481ab00ba259c440888511ba03dc0b3801d003e29dc14a87ad126a00dc105408780261d9a042c399082d020e0438bd88103055400b407f80221d0a03dcaa508aa045419d407384920fcc0ad40599226004c5c48253030206f40098b8904a606040958192805f004c5c48253171e12fc0178cb10b2a0162017cb8f1712021419980c904b20814109802e802312fc0084071941e097c447404d9a363b740d4404183d22e240a481010bf100f64fd83b9158a049201ac8670a120b42018c1e916960a1c3438162805b2e1c3748c99010100a64158aa505fe05a433a8283065a3a4c19d402198d6105c5c388430d22056428380ad00e6271c4e980fc802700d400b40118242004c00b8011004200a408c40218022002c1d48013002e00843bc81188043005c5c483a907720d2c24d89e300422e12014c33500160ea41dc89e30ef22e142d38a95108600845658159017100861f5811f195e165c0208bd118c100461d4801300162e1c3bc8b850f922a540088335195e01340184011802e0ea400983b900160b545c38779170a2a543e48b8913c60d2c59480bb07d600a44df8c27005a210c2cb8ab7195e17c40088b8317a20a0c50b85110d7225044e18bd308ee19040e58229147a0c4419d802111ca22a412d891917361d4c0e34031995e210c4f1800b07522e1c3bc8b850292105c59183eb184e056417881270506050419d40138026008e0fb8b86802704846138b23002e278c01887011f7a0ea40058e43021634bc0d88e0500fe034c4218ab7195e359c04183dd049a17c4008832906ae3d6460e8dcb17a219844c48f1901620e2c3d185771b3e01c45c28db70382004c0118edf06fa00b411c8d45062601ec700842509a21a6c14d88cd1eb2031c7978fa91e6e00f2038c7c9152a14444df81170c1501666a88430809b04ec0a98a9e80632e0c4ea85af1646309c0a68d7300e214cc0f9815106c622b419d4017821e00c45c3801701c900c61d4803100161de45c280170b6e00c44f18b0b0cf22a5451180a5145a2f4468b821a8063005c2db85b310862c8c55b8caf06ad005e08781d10752013400b800b183a03341d4800b009a0b5419384bf070200c460e8713011a025a026c5bb079e2e1c00b81cd0419005e00b81d080270e7c1d484bf00160c2c6b580130b29005e02683a9021e005c09a800b064e0162026c1d1021e002c1d48017183a2e0c25f82ef13ae) (ReplayFast.packedGroup 6 0x342c1ff8b871572009c0148489002e0abc0ee800d17061fac66a810d0076359c00a8b870022000468583ff17061fac25f82df1572005c1578cd5021a009c0148489030a00d200bc4bf000200446b380271a1600541ff8b83170e2ae40c289230b3a261c1508b87002e05145d3402381d6278c01381dd000219f425f802308761f8468582d71709008e00a8022803310542f5401580020572009c0ef0cea00c2000c007170e0f4c00a8001004e00245c481dd008e001c5c3821717062b144318a0d00160c140108015000200245c48007170e085c5c18863141a002c5c28019080e00040038b87004e00245c481dd10c6283400880150db2085c5c180c5158a000c55389e300160c140098cff0e160b3403584890152176c0f240198002009c0048b8903ba00545c2882b000e2e1c4318a0d042e2e0c56280030022278c549801319fe010c166814b039d004e1828b89004e10c41de807706a61a5414c83bf0065002e0038b8705ea004436c802703ba210c25f88490bee10ec038803b165203740324001804e000c25f801105be278c0098b8903ba002c220800108322e14553882b010e0b84218802f10920d0c6888019148e08d4059400b804a2e1c3f582df097e2ae401380131712077400a818b10562a4c0058b870026278c0128015002216f406580c5005600dc48180391712009c0ee8489029e17aa005c00b007a00fc0208095025a33541498036808314dc5c3403f897e20ac549800b085a2e1c3f589e305be00441cf83ff0f420894358803f0a62188c30f8065011e1a344b7896b04221eca01fc82b03162e1c3f58011055a02540968417009a0a4c386893b170a10c4244857f1821002e2168b87002200ac295839f1a6e002c1cb403d920620ac4f18027097e00ec2448acb0bd60d4c59480f5166608f44eb86b1021100ee48189e300732bec749837e806f062c01380131712077401282df097e004401a8489109217ac21882a7009a2e14129808a806b2a4c41589e30346004457d89ff04ca0fd41bf8a410b0a00d40d180b5020a030459b863c806b019415381c30d8a10c459b84a30179004e4f180250346005425f80110026020402e82dd161604441bc8b87031620ac549824113fe0fd42e081b51482017c08380c50209009600882df1706359c3d0838d07fe34dc25f80c51a1a005401289e317060044013805b1ace34dc549801510560b7c3d089c3097e03141cf8225006e080c20e8b85000204e405b802d082e1c3449d84890bd60104594816d1d3d009601a8b890026017c585811106f2009201ac4bf004e10045c1803f073e0044062803700b6000c01a402d9056270c06880d9193200b201bcb83073e004406282df004e07740f18b8901020ffc07187a0806b2e64399809d00c20a140a18430801704fc0054025850e004425f839f05be0314358882b15263264012402d905603cc5c38b850a0a2d2c28d802d0f961ef42aa87ed11ee012c47c891912da1c32005c137001500ae5c18b870a561fac55c818b023a3354086401f970a1f04282401d970e2e0c3f58ab902190016197823e8007001c36c80110006028400180070db2001425f80110012011c5c480910d2e0c140038b870006011c0048b8903ba1f8c39584bf002213dc36c807f0036024a001c00715262e1c36c801103ee0ee40138acb158a000c2f080c5003e001c1dc8b87097e00245c481dd089e0072013c007170e2b14055401f970e1f8c41584bf002201d200ec9e3108600445498863141a0bd457d89ff0bb6142418a8a2b0145006e1d480158db212fc19380110ec6006c01e80091712005200dc4bf00222e0c00d8b83097e0c9c00887630f8e2ca40038b87003a0774033800c803b2e1c56281450d22071408d82af107a1ff43cb812280372e240098009170e0f7c29b85bd1ae5005e644801b00f2161422a40098012005c25f8013003e2e1a00bc01300122e841678b8680130ea44318013170e00245c187eb0a6e27545b78585158232a42dc806f034e0754206400980fa004c5c3801d0d0a0024013801d006a005c0098b8700ba274c4e387e306a21bc410f86ef1d0e0e3c24f802a802f17c40098b8715820c14070805d10c6005c3f18ca306a201ac37c870b0a0e10c441d82a712a100d60098b870fb61bbc1a8402b9626037a013c013170e007474e80e10012218c506802700ba2b0400b88430d0e0144158830d013e0fec0c580351086271c3bd82e705ca00ac0eb80ff146500d6184822b0506237424f8246803b004c5c38863141a009c00e8535006d00760138013170e005c0628863141a007401a8579082e02a409e403780262e1c0a380af065900d61828146803b004c5c38863141a0e4a004cc9f0012009c1e6811308aa004c5c38ac110c6283469c81a105a5002601383cd0262004c5c38a87009203e40048ac110c6017401b8307095a34e400e8247128e252c46a402780262e1c00f8013170e009c72d89ef13da1f8c4a84027806a1c4c0098b870fc6020425f801710c6009c5c183e513ae08cc115403580262e1c01a8013170e2b140408327002e12fc3b1838502ca03141f2808301320a8c01c89d70e720f1c0c181e31086057c02b805105ea08ac4f18b3701e225d410782c508b2236c34a86c70d7e036c3cc87bb02d60d2201ac217170500961168b86800f))) (q (q (ReplayFast.packedGroup 3 0x26a00bc00d002a2e1c5c2801d060a0c9c00087eb065e005c0138b8903ba008c008832b002603d45948018802f0b741fb8016803b359c00a800d170e2e1400883ff170600043f5832f097e009c09c8b8903ba105454a89e3109217dc05c858500f1005e5c2816103e605ea006c001082a359c00a80110002342c1ff800d1712005c15784bf170e0b7c5c187eb0d92275c0578025097e359c00a800105be00345c480111a160ffc00b82af17062e1c0578cd5003a009c01484890fd61b244eb85310aca07fa012c5370ebd00360008d67002a004468583ff170e2e0c3f5800d00820472006c4bf00020b7c6b380150022) (ReplayFast.packedGroup 2 0x2e12001c01d064e0c140068b850046359c00a8b8705be009c0018011000a2e0c02d87a11a6e2a94016801309122c2c09740139056270c5c280110e1a197c583872d082e007c282857f0026095c0f54005801a00545c38b85003a0c143f5801701c203b44ea8004802f00345c28015170e1fac19780170912)) (q (ReplayFast.packedGroup 1 0xd02003c001193d0016000855e800732b4000c3a900021054001801b004e00245c481dd008e001c5c3821717062b140008863141a002c1828d0b0042) (ReplayFast.packedGroup 0 0xc001000a000c00380088003000454340098002))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x86000a0a000088004002000000000000010084000000400000000000000, 0x8a000a0a000088004002000000000000010084000000400000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x86000a0a000088004002000000000000010084000000400000000000000, 0x8a000a0a000088004002000000000000010084000000400000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x86000a0a000088004002000000000000010084000000400000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x86000a0a000088004002000000000000010084000000400000000000000 (by simp)
  refine peel_all [58, 86, 91, 100, 157, 170, 183, 187, 205, 207, 213, 215, 229, 230, 235] 0x86000a0a000088004002000000000000010084000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a000a0a000088004002000000000000010084000000400000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8a000a0a000088004002000000000000010084000000400000000000000 (by simp)
  refine peel_all [58, 86, 91, 100, 157, 170, 183, 187, 205, 207, 213, 215, 229, 231, 235] 0x8a000a0a000088004002000000000000010084000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])

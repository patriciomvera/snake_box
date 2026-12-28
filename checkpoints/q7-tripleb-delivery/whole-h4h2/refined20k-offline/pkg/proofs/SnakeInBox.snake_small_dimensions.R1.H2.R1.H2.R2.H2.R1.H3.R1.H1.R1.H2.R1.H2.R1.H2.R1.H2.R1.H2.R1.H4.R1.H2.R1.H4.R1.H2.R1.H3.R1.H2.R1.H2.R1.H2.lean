import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb6565234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d33a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106e0640a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc6d8623e)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe0dba372)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x14227c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xce595242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x160eba572))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc6250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11762744c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x109e0c416)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe3dc037e)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x114e2226a)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f23c)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf8dea25a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc1f82f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe9dcc252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb255d2b8)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11b62f26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de39c6786f)) (.fork (leaf 0x11518f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd65a5348)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622b45588d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2026a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1be27c4d88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc568ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1035ff260)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc758e3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12c828)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1288a0)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13683c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a824)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4561234)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1388c0)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11b806)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeddd43a6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd5da4246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10760740c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe25bd24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1358ba)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f42e83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc05792f0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a625449883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14227c1081f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15787e))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe45c1380)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11562326a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12e82c)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdf5b736c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110619268)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeadce252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xb355f2bc)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11c63126e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x124898)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10960b414)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe35bf37c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd159b244)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1298a2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb155b2b4)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x11a62d26e)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43b859) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x87)) (.fork (leaf 0x1be2844f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf3de0258)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcd593242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1308b0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x116e2626c)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f88e)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe05b9370)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605408)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xecdd2254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5563234)) (.fork (leaf 0x1622bc56891) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11e635270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d639c71863)) (.fork (leaf 0x1ea1d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd55a3344)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x107607262)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f125c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12781e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645488))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe75c7250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf15db256)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd8daa248)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10a60d264)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x108a0f) (leaf 0x114e22442)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x12964b494))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf95eb25a)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdf5b724c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10fe18268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e4748b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x11be3026e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8d6a236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x124818)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10960b264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x113e2043e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdd5b324a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129822)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1378be)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x133836)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121892)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x130830)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1368bc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f80e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xfb5ef25c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe05b924c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd45a1246)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1722dc1c837)) (.fork (leaf 0x10e1a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c678af)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4346)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf225c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe2dbe24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x11361f26a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x72064)) (.fork (leaf 0x1be27c4d897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x13625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x122814)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x102dfe3fa)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe7dc8250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de39c53867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10ae0e264)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128820)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x115623444)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc4581300)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdfdb824c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110619430)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123816)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeb5cf252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x11a804)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x138840)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd7da8248)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x109e0c264)) (leaf 0x1e634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc024e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23a473869)) (.fork (leaf 0x102181) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf85e925a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1161b9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe95cb252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11ae2e26e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11d88a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcdd94242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe65c5388)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762726c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc658523e)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe0dba24c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xba15426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xed5d3254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11ee36270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec0de44dd85be0b6c19a44db910e2224091c123124113663a789d50ea5134e4028807066513163af8759066d12de19f83e885131ef425b4287850e0a2419744c189521eb425bc7c1066d12ae49085f5138217ba142c77b0efe0cca141c28505060cba254c9250f520aec3d644a784e609bc19744a5843210fa251cded1bf910ce2198c10894310cc607449d8866303224dc433181512662198c08878b0f145924497878a2c8a24ac3c51641124e1e28b1e89230f1458e43db87b62c5a247c3db162912361ed8b1289170f6c588448987b62c3a1f0c3e115ed121e1f08af4890b0f84579448187c22bc223dc3e115dd11d60058ae688df106c54a446788362a4a22bc41b1521114e20d8a8e889f0f5c543444d823229c2225c11914dd10262048a5e8893102452e440f881e294220ec40f149d0f46520841d07a228ca223c41d145d03be48d80ee8113246c0444073922e01ca222c8e108871ba440c44418f0e0c9c179443f860e0bd221ec27f065d10ee2c285f2887317e42ba85dc886f15442a9893480b301641974435985230ac3754433980a0004603412182422482218c91b0b2203ba216c80910160cca214c91f0bba269c2ed442590f6208a210ca6714d201c626080711249104e53b84d714f10f86575835315d90f6e585859116190f5659a8b4687972c9c59483c98212247c2d78920878b2c641af8b1a823f2b6456b8963155d031e0638ac28017002c5698ac3077e002c1eb841b15a6047c5428a95154e002c20d811915a6047c56a8abb157a2abc5518a9308422a021dfca9912c22a6a08fcac314ee254c53c400b884a047c20d8a9707ae2a242098a75081229941e483c507960f541ed83bf001637ec6fc89f48017002c50143bf877e28421edc3db14350f561ea8a2887970f2c51c43c5878a29221e4c3e114ad047e20d83d7023210242078aab155a2a6c54a8a85150e29e45388a5f14a210a41e883c9146228cc5168a21023e287a214ca410a4a28f2212c41b07ae046455f8ac1155e107c5538a95150e10865378a67129a29a220fcaaf1532256c54d441d883a287419c8a1e883b0f24510441b95160d5454643d78232104c5394119883610741eb83d10792290c5228a3d146228cc5168a210232287a20ec40f14a5106e2048a608827104c20783e114a9104e2048a62881f292c0018a4c8813296419d8a5a87c30f141eb8a46878b0f2c1e28a3687970f541e58a2687ab0f6c1ea8a1887b70f6c1f08df91bee27ca1f0c00b14010f6e1df8a0e87af0f141e88a34878b0f2c1e28a2487970f541e58a1687ab0f541eb8df71bea27c21ebc00b13fd0f561df8a0c87a30f141e48a22878b0f2c1e28a1487970f2c1e88df51be627ba1e8c00b13f90f2e1df8a0a87930f1450983c9079637c46f789ea8797002c4fc43c9877e281a1e2c3c5079237cc6f889ec8793002c4fd43c594120efe48d8a048017245c4fb40098012269400543b78012268c00543938012268400543798012267c00543638012265c0054007801225f40054005800a2514003435f800a250c0034355800a25040034003800a24fc0034001800224f40014353800224ec001433b800224e40014339800224dc0014337923a246449843359236245c497433392322474496432f922e246c495432b8016244c0044321921a002a18dc90900150c66478800a862723b400542fb9122002a176c6ff000d0b3637e8006858f1bec00342bf8df2001a15dc6f7000d0ae637a8006856f1bcc00342b38dde001a149c6ed000d0a36362800285171b0c00142798d7e000a13bc6bd0005099635d800284c71adc00542618d6a002a12fc5a5000d09762d1800684b7168400342598b3e001a12ac59d000d094e2cd8006849f1664003424d8b2e001a125c595000d09262c98006848f15ac00142458ad2000a11cc565000508de2b18002846b1584001423389d6001a118c4e9000d0896273800684271394003420b89c6001a103c4e1000d07d626f800683db137400341e389b6001a0f0c4d9000d077e255800283bb12a400141db894e000a0ecc4a50005075e2518002835b128400141a7893a001a0cec49b000d066624c8006832f125c003418b892a001a0c4c493000d055e248800682ab123c003414d8916001a0a5c44f0005047e2258002823311240014117800e111400240ff800e110c00240fd800e110400240fb800e10fc00240f9800e10f400240f7800610ec00040f5800610e400040e5800610dc00040d3800610d400040d1800610cc00040cd800610c400040b1885a0022050c429001102762128008813710840044099883e002204bc41d001102561ea800881270cec0044091866e0022047c1e3000101fe0f0800080f30774000407783b60002032c1d70011018e07e800480c303ec002405d81ee001202dc0d300010166068800080af0274002405581360012029c0990009014604a8004809f0244002404d811e0012024c0590009011602b8004807f0154002403d80a20012018c031000100be0178000805b00b4000402b80560002014c0290001009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa741fc89268ab32ed42ac4651882614ac36889250c73249c1ff829c8c671fac17a461d8b2e1fac17a46078abe165c2bd85648c070fdc0a083e28abb157416387208beb0fdc1f143d3886202341e980f28b9b0a7c4c082a08ab30a5c5ea8bd117ce2f945fa8bf31806300421984a1184a308461c8c351892311c62b8bcd18aa31a45f18c65179231fc5f88c7b17be32545ff8c9117de12746568bfd183a330424d8c3119aa30646228ceb185e314c67f8c4318c234446288c771a3e31746468d2d18e632a46a08c89197a355c6528cd11ad632e46738d7f199a33ec6c68ce31a1e366467b8d1d1b4634346958dad1a3634f46948d531a72359c6a78d7b1ac636246bb8d971b0a36846ca8dab1b3e36e46d48dc11b6a15622aec2130ab9171e49083c30245169642c89e910ad16862fd85ff12690e166b783851ae1167e6dd84011b791656398873f0e4910be0a083e888271c8c4ec872087ab1f2c49a42979b960e4c6e64295924217b42e385ea84930ce40068809085a16bc27785e90a2612b42a188a90c39090e126864a82c7247c01a8039005a00bc015856682bf1a9c043415d8492092c2ea40b18c6a18cc199408b91b2203c2b8893510da181c449408791c6163c32240758f161652039c8fd121d006604387f709ae247c01a8039005a00bc015801908fe17d430186b30c29006626b803500e2247c01b8039000600b4017802b1242057c2e6804516b600b4593803f15ae11d41f0802b153200a451d83d1081e1024226844f08de2a9c01a8aaf157610845368a8308ce2a8c55b8ad115c6121c58483db078a2ccc01c8a2d088e28fc20e844914d629fc22b8a9f15662b345708485160e0f5459a848f092e2cc45a18b5916da021c5618ac715ba1204582848d092a2cbc59f8b5716d22e142098a7b08a62a745588ac515b611ec580848b09262cb459d8b5516ca2e045cc8b4b169e2d845be8b95175a0034017801d006e247c0af80a11242135c03885a318b201246418021187a312c2cf8bc50392072c0ea8bf7173602245f58ba701162f0c00c8bd500ea10bc039894f0b4236ec68285650d1a1a4c348857b170e2f640da8ddf125236bc5c78be702c605240ae8ba317ea2be45b98baf177e300c57e8b7717722f44219848917162f345f28491173e2f8c5f98b2b176a2fc46008b3917922ffc2508b4d17be12746138b5f17de308c5ba8bfd18762e2424d8c49173a307c62b8bb3186e31a45e38c4717ba31545f68c6517f6320424c8c95183630cc6228c5318c231f46488cad1bca248467787f71a2a374c26b8c4b086a238c6178dc50c8a310c2c88c51024a31741de8243078e0ed463c8d5b18da36746d28c8d18e60aac162831d132632a46448cd9198a348464c82f51986329464f8309052e0a5466a8cbf197602c46588c1319d633446668393196a305c67f8ce719c637346648c2d1a2233ec67b8cdf1882347c6878d0d19e6313c6968d1d0b49173643487030b9a165c2b287250d161a4c348857b039607540da89290292173a311c75d10da1c9230ec64b049a0cda30ac535137614da301c071036e1a4c2b287eb056a0bd22fac6a109e614d22f4c5930c8a0c4c2f3c8df1269173e3ac870311c621ec3fe86450c9621742c388fd066e199c2b845cd805e00ac3f582b505e916be317862d066515666e48dbf0ab1169668d8d0918b634ac6948d1918e2350c69f8d27190e356469d8c9d1ad635546598d67198e360466e8cf11a0e345c6928d371aa2358c6be8d8f1b32368c6d68db71b8237246e88dd91bc637ac2518de91bc2375c6e78dc71b7e36cc6d58da11b2e362c6bc839b1abe34bc6998d4c8b4736444388d928b431fac15a82f48b3f165c3f582b505e9057e038815f0aae165e34284f30a19155e3f5852d93260bd2043c951010e1c0c48f8869006a01c401c802d005e00ac2b1852d03a224842d6888310ae21644f485571251077e0ef8332810f021c2cb81d10b1e24822cec1530365166e2d6885e8b3308d42eb4597806a01c448f8039005a00bc01589510acf158c296c5670d0a14b22cac789066504a60948920810f00bc4a8802b005a00d401c891f00e2021c2b180c90acd164e32789cf0c8d15ee3498147036915e62f589c50bd915c63ad875d126915ae38086cf10d21c8a2b4c62d09a60ccc37288188acf06dc34985658a1a26ec28545638fd60bda0afc1b302be06da2b0c69309bd03be48f85d7138a1752043c0ef010e00bc01580850d360c9c2ab8555125108c611884c5066e0aec390455f8fca1fac492827105e9157615d833681e31d344ec874a81df24840e88921006a01c4022801f003a00b401780290056003c006812902460ef404280ef01e2006403a807304ce0c9c179455b923e1754392825b0989130626089248ab337446e38dd91b9e378c6eb8deb1bc237a4251455784fa0bca2aac62b11c619122a9c8690b5a220c2a8c70310ad14ce315892888470e4c21140dd81ba249a1a5c34506961114494452f923e1a142db82148a5b0bdc27987eb0a1914ae38086cf0e45085648f846510d2175a107c215041e0cba294c337098a1b743a94061924e0db41ba806107020cd2290c92101da0ef409044eb923e118c2fe85de89d3239432244e786a6188c2b9856c89cb163419944e39242162c2f544e186a615cc2d9856c89bf)) (q (ReplayFast.packedGroup 6 0x25ac26d85910ac6247c34282b5040e148c28f80f10dbe0cdc1ad8563056a148c2d8808b124a099c179435b90d2094a124c5b310b102c634284f3120616dc058867e82c70ce435e856b0b5d03262b184d7123e1a142cb82b50d4612d42a386a912420ce40e58921123e04a409185210b220ed41e384d3019221b443786948193247c295867d01130ccc19b85b104a5021648f8037019221a4001802b005200bc0168039008a006449084d7010a18542b187030e4a1ce40b186bb0d461a24262835b0111061e49081cb0252061c0d94163806e247c434802b005e00d42b180390e061c943ac875b0c4600b400185970aca181c0b1868b0d261a440e581b50492052442e88fd05e615c4133828111b6249446588c0819300d419c8003005600a4017802d0072011401b80191242135c0428563019215540e589208aab15542b1891f0d0a1aa42cb45558d7e1aec35185550b2204941e183c70b0e16343594555923e00dc01c859310d21ada064c4d70c2a158c490891f0ace04a409186bb0b2225ac1e38555030e06cc15a820710d20322359c6b30d4712ec35189248ad3238c32281d70ad11afe2b1891f001a159434981b502920bcc1338281124a061435ec33911c619142c6856b06651aa643486a88d4b099c49246898826057435283368193104c2ca867b0cee096419b408b856a151c34484b5011614ac1994085805600a4016804509ae03240948591010a15562aa88e3036618c432246b3898a0cdc36f87550e020bcc1998267096a2492354c4130c56238c2aa864b02ba082c19b86a58da62494351c26705e519f605082bf103d0a5e14b8dd08ca30a5c6e7408b90de21b43f284b5056a134c2a4808b0d7917362e6892486b7072c1ad455b8b4e162c273455991ba236449a40cb9ade156200cc019005a00ac06586a10d660b02065c01909ae032c2e743e787e20f9a194c3e712ea0f7215fc2bf059a1c82160c1b712e606ca15ac68509e6143a050c29305661c8200dc6a70b9d00661948339000600ac014802d0072011401b8019014200bc15a863300360b0415a82ab0196247c434892109ae1c0c3928759003e0cdc04481cb03aa1aec0ae835a858324a4160814707c60f744cd89268863247c34286a287a712ec49283f7053a07ce0f9892686b7164c12a855a86a31ff447185870c8e097c41240f38ffa0236471858710310226490891f0252048c2c8888512d61ff442e8903036e1a4c12c88e31041007e43487030e4a2484257842d0ca20ccc2d98859110a1ce409181d50c29006e15a82c10d5224a400d835107ba25d41f3401b800600dc00c82ab056a1aa44948039005200bc490802b0c6600b448f886908261afc05082c10cfa0cdc06584d7008a007c00e800f001a0f4c352857b039607540ae8259011218540468595003603cc2188125078e0d6c40f43d3800600dc00c82ab056a1aa44948039005200bc0158633005a247c43484130d7e0284160867d066e032c26b8045003e0074007800d0252136c36083d28d4b247c34286a502ba096430a859506b6207c361c7430e721c921e9c59d07a51b062c884d7123e1a1412c835b103e165434e861486b724a41ad83dd12ea0f9a33ec929097624941fb867d07cd1afe36a86d3124e24941f8829c8d53247c43486a9005200bc490802b006e0ad431982ab0142032c26b8019123e011401c802d003a00340e581d5011218540468595003603cc35f83bd024a16442c9820b0d6a095412d86bb0ba91afe4908037008a00e40168029003e0ce4007843111c604941e386390b0e164c12f881a8d7b1a1427986890a1e081c2a38549066e24d436f88d91056208a35dc5010a0a14ea31cc41300061aec25a84af124a0cdc36a86388d77238c26988190b1a194419946b78cde1ad626287030e491aa6014802f12420ad4022802d006a00ac01c80cb0142135c01b801f003a003c006812902460ef41e386a90c66247c34284f30a1e081c434891f0d0a16443198003082619ec35183368d5306cc0c383d387a6022234ac69501160cda351c5b704a51a2647f88dd0d46243a045c689126a022c41688208d1319dc40c882d0d111a5636f8677103220ac344c8dd126919f61a2892684a7247c2ec82530bad10166dd84051b79096612c891e8cf71b7c15f86779036279c40f4673923e16cc2b785d68abb084c2ae466f84b609542ea466d8b6e240c42d455d8aba0cda0aec15d123d028605080cb09ae247c01a8039005a00bc01582b50c3a18cc2b28693036e1acc2e7c7f708fe18520c2c4ef0959028615a80a109ae247c01b8035007200b4017802b0006187431985650d2606d40db81850c3a248431985650d2606dc0ea81b5029215ec49486910d1621a438185cf0e49096612e82590ba9028601782b50556032c26b8019123e00d401c802d00560074006861d0c661594349857b036a06dc0c28089011a006c0798929005a00d40158039123e00bc31985650c3a1a4c0db80a1063a247c434802b005e0bd401a8039006e247c30e8921005a18cc2b28693036e07540e481b502921a4434580450052104c328866d077a04942c885930c8a0c4c46f85710e061c92336c03500722484022802d0052000c00f8339001e003421888e3024a192c32283b5049a163419984ef095a144c3c28543124a0cdc18486d51266) (q (ReplayFast.packedGroup 6 0x21a4303826580e224a42af841313260bd41c684bb07a62494154828f04c90e3626287030e4909960a383e2846309dc146872281971574118850a8033247c01b8039005e00ac19c8019019621a41c688690d4e1fdc23f8323064e264c2e78633099e104c1998265110603c21dcc6a7099e18bc043438d923e17e42d3856f0bb5032e00c891f006e00e4017802b0d4e0c9c4c985cf0c66132443486b48093236c2f3403f844a082c285401f87f205d200cc91f10d2006200dc38d1265006600d8045005a00ac01480350072248401b802f067215041918019003e0754160401f8fee264c319831d064a248448f801f0d161a4c34881b5036e05240e486ab007e18cc46d88df0ae21c0c392403f8d661644126857f024a192c1dc84cf06661aa42958393124a16c4499401f8fee264c319841302ba15dc2c9852511c619342d7826510f603c200cc02b005a1504490801903aa0b0200cc01b008a2cd4016803f15ae00ac54c8029147600d45578421007228b42238a3f083a1124535801914ee29ec2298a9d15620ce401b85410fee00bc0248327064a264c319891f003e1a2c3498691036a0524301857b0a86132429b864b0d86199c337401f978a168c64180cb0fee24841938993064a0c7431985650af612ec49282c105ea0724184801e8197238c5ed8b9b16b62c9c23a83e1153228ec1e8840f08121134227846f154e2abc55d842114da2a0c2338aa3156e2b44571848716120f6c1e28b33168e28b42238a3f083a11245358a7f08ae2a7c5598acd15c21214583848f092e2cc45a18b5916da2b2456e8481160a123424a8b2f167e2d5c5b48b8516962d4c5b28b8117322eac001832713262b0c3198ac50aca104c56d847b1602122c2498b2d16762d3c5b08b7d172a2e9c5e180cb03c206b419b84d301420afc365859c81970ad41ad80030fee264c319855d19b601c42098d05064a37941918c6d063a0c9c4718dc5086a356c5f58d1512422e6c6e98c59004230f462586150b2a1b0c6ce85690c7216442c682ad0252049466281c917ee166425d820b097212bc4928cb11762192c5c384d30666101416e8bbd0c622e3c69888230da233bc17a8b711746249c6a38c1306122ddc5dc8ddd12662e2c1da838b173e360c06546b38c9a198c337870311021872354c3cf00e61aa2355c8e30b0e191432684cf04be1a22354c3bd079e1c0c216872510ba23dc2b84695924204a44b581228d13238c269867b903a2754410466f8e0601cc30ec5710e49180e46d88df0ae21c0c392459d89ca20722ccc4c50e061c9200fc1e10976249410580711242164c2c88125077a0ee449982dd003d15ee26287030e4915de337891e8ac309142cc4541806a00ac01c8037005e10c448f85610d3a1fdc27983271326150431984c50e061c922b0c9930c39149628d85250a1d15060f082070a750ad66d283791b4d006e015802d123e155c0458037007200bc19c82b5123e000c00d891f10d2247c3fb847f0d4213cc2a085a904a6264c31986b4803721a4038891f01de264c3198295124a006c2ba8577124e0b0409d83ff030205c200dc9930c66006c35a42b5923e00b401582b50af61a4c26d85608af700ac01a8039005e15944c986328aaf1a1434984db0ac1006e0f0801b019e0b022a0c1e1040e150226dc97703690ad648f8035007200bc01589930c39022e01b8035008a00e4016802f005200ac19c808b123e000c2ce89210c06248400181cb123e15ec09484db0b22155c15a820710d2104c33d8431066d180e0e582c08b3b24a4434855f1242072c494859d0112249413884150c05022e015802d006a247c490808b007200bc2b289930c6519b60e5859c8c07022449286031251194666c82e119b5171e6b78d71106220cc19b45b186120bd22bdc92101da072c094408b8d0a072c2b040858d0a15ea00cc08b005600e40428019123e00dc001802f067221a42b18295030e24922b5c8db0aab237c2b842958826247c25d84b50a561b4c14a8337066617e42d385da852b104c25d84b50a561b4c199856f066d061e17b899105e5022e48f8869010a00ac017802d006a00e401b891f0032159c2b181870d560ce4006808b09ae159423f8693036a052417b82f3050226440c289250a560ccc2c488830529148e2d688588a3f32ac66043c78b5a220c38185a486b734841b18d2284f3371c328408b8ac6247c2b389710396022c26b856512521a4c0da8149010d061e015802f006a00e448f80190ac6165a042c08512520064017802b04fa0bca0b1c27d05e503261a283de81631b9413c881e8113247c34284130a561b4c25d84b50111022e303891e810b0ce4001802b005200bc01680350072011401b80191242247c04281d50ace24840ea891f09b60b04045835a810b00ac014802f005a00d401c8045006e006448f808501620214015802f006a00dc00c8563000600a40168039008a135c48f87ef0fea0bcc13389250192061c1e384b502c50f1e0158029005a0114001802f006a00e401b8019010a1fbc3fa82f304ce2494064818709ae1afa058c8690ac6135c19c87ef0e06188c39282f30e6a099c14089250a5602c40c383c7096a10b41248332878f0ce42d7800d0aca06143458691085a0ccc2f4824510b10d6e43487fd0cd9022e49081d502460ed41e085c70252) (ReplayFast.packedGroup 6 0x1d8464246bd85e6256417e4633924a099c18382a28b8b13143198336824f049c49045bb91a2233449a451984ce0be227fc2f9130e0bca271c92703e20ffc1b644758efa249218fc301063e0bf2233c4d509d1112e2d985b90665107e0ad8159065d0ca61948928883724842c7825087c3248443e84e287b7037413243d78b86171419943c58672114216ec5bf0b760cca02dc05b00fe0cba08cc5870caa1922063c2dd05b224ca005c6bd0d7e0f141ed840916120f84233844b001604641eb841b15ce2b5c5748a99083e031c54d8ad909fe29a2063ca6f150e031c54d8ad90a3229e2063ca9515022a4c5548abb018e2b3a225c44b154611d408f8ab688cf11d408f846715762b440058ae88d7f0f2c59946bd966a2d1a243c3cb1661102624386bd08ae2b44204846715791af6572845715962b0c5718ad912ca2b5a22bc40915722adc20f840f87a22a7a204c3d108962a921e8c4570d7a1afc204840f0d760f4235fc42114d91af634a8a7c8d7728ec2418a3c8d6f2fdc0038bf88d6b30f40028c3e8d67312c3838c4c8d53344c3fb8d1487eb36444358d928117249c0458dbd07ea36ea045c08b12511a8e6ee83b71bbd11be6f280091bcd119e2258aa908de1a541eb8a848897119c351842108951a8e34a8a8080c3249c19e80608d2b29dc26b8a788ce701a402f466f86aa0cd231cc1fd043e07922c2c5850be118ce369872a8c631f8c3ee89348c47195c32a84c48bd7000410b85ea8c1f1da449a460b8e961d5423985b1066e1d9449a460383d60a6a2d8c7630b6117ae0f481e48bd3216c4ee88548bcf20c441145d99ade0e2c6b845b18ece0cda2d1c859115e215a2cfc4f108b211422cec785096a12b22ccc4ef09e20cca2cac4c90a6e0894325457b924217bc2b481a7066d15de492857713c21eba2bbc7a7124915a64908251049617ba2b3c9210d4e1624128456380fa0cd22afc929117a2784462443d84f610f21fac3f5124d0f8e1f189288abb24a447087fd117915662ec891e87cf14e41f385558a8a0cda2a0c13d027e0cba28ec3ab076224ca282c13f00bd1406387871106650e0e1c083830669029e05380ab065d10be1ac8357065d10163b78779066d0f9e29c81e30a690f3e3d48924871b0fc41a283e88323064419a42958faa1f6c19b426582e2252c0ba42518bd62482124c415085d090e25a850c83af183c3058934835b0ee42c788e309a62062045cdbb1b7a167c46a8924807f0eec128403987fe0a6a01bc969024900d633389348057209c4158934805300fc2c981e103c6142a00cc02b005e0064014892904fa0bca016c8010ffe0cca014c0291106247c014847f0d4e00b42fc85830b5a17da016c02b003200a40178037123e21a42b1803900060ce40168295030e2492016c02d006a247c015802f000600e401b801910d2022c3428693036a18c42b1802908fe1a9c19c800f001a06b42168187124a14ac19985a70b1217dc2e5856c83ab131439241ad89de133c256878f05e506565b08b7681632ebc0ca8bb08113169c2714029923e21a401440458a8e15242ac4029808a00b40158029006a00e419c802f000600dc00c80b10112247c12181d5035a26d413286850d161a4c34881b50c62158c0eb8249030e2492121c039006e00ac01780350032158c0168339000602c4044891f0ace15942cb86af0d161a4c34881b50c62090c26781d70492061c4924243867200ac017802d000600d401c8037003202c4044891f0ac6165c2b28693036a18c4348868b0ace1abc38187250c461d6c02482430bd109962b182650a5619cc1994265830e24920eac921123e09940ae8577071a164c0ea869484cb1a1434981b703a21abc132438d91c6161c2bb82590c9218bc3444251840a0942124c91f0a560ccc2b7857f0c9a096c2d985da83af236c46f85710e061c92067c51d0a4e144a044c5631242247c2ab85650112061c49240898112072c16040b1924200ac00c802f006a00dc2b1891f0072000c016808b0d0a1a4c0db81d10d5e02c413281e10af502c60158029005e00b400180350072011401b891f003202c4490808b0d0a1a4c0db86af036a18c4348868b0ac60ce4067857b0a86132428984ef030e2494295833303ae0ef41e78703085a0922067c039006e00ac01780190ac6104c0018339019e133c2648337057e1b2c2728688819f00ac017802d000600d401c8037123e0064058808b0d0a1a4c0da8631036e1abc06743138992192a147c58d0d11099628285010d76091e4d7853e83af248409285910e06164c322872506261552067c02b003200bc01b8563123e00e400682f3030e0a0449281850d7902c62ab808b8ac6159420981870d46249436983368033247c01b8035007200b4017802b003224a44348085011602c42d682528163247c49488690c0e0992045c02b005a00d400c802f006e011401c80290672022c147891f125221a4042857702ba24842af860701621a54357867307ce0ccc26781d70c9d02c61c680b103aa0b02058c91f125221a4042815d04b2157c20984050aee094c05884cf0ce60cca058c7f70826193c0a3824703ae06cc19980cf01621b0c30a45258f622492227c1d704720cca226c6e9110e03c21f3c929082214ac492892704d60cfc1f3440590f602c21c6c91f10d210c2147c91f1252)))) (q (q (ReplayFast.packedGroup 6 0x31e2359c6b70d651aee5da8bc88d6b2ed45e746a989122e7a351cb8b173d1a565c58ba488f711ec5bb462596762d52307cb3b169d13462518d750ee23572251c4990ee2358224cc4a309321dbc69b44a38d52353224cc49909361db4685449989321dac67a449989321da4670449989321d9c665449989321d9465b449989161d8c650448b88921b146454449886a1ad463a4435886a11242458499183510d621a8c5e8893128c224875317c1128e24b87491795125e2488747176d124624486bb1741122624486a31719122623d869516f111ee1e5849116c50f2e1e5848916a10f2e15a83cb167906163c584b3067618942688184851f0394068828e87a30f4424b442187a22b1c210860f15bd0ad61e8847b09462b22045c2b501151dee15a877a8eef1ddc3bd47bb9ada36023dbcd6b1b011ec66b68d7e8f5f35ac6bf47ad9a8235623d5cd411aad1ea667f84a08f4f335467647a599ae33aa3d0ccd519d51e7e6558cc28f3b31fc64a479b990232523cccc81192d1e5e24a8c6888672f54219479397ae10ca3c7cbad17811e365d58bc08f0f2eb45e1478197062e5a005c00b16dd125e563847a87a3125c1e88aa0892f2a7455a43f59baa0fd2247cdd307e9121e6ea8dd8888f374c6ec40a5814a2d5a005c0a500162d62204c447167d02963c08487092e123c0528409160d1e062238b448eff111c5a043f59bae0fd214bcdc9052d022e6dc808a8ef736dc04546d59b6a1b523bccdb30da90ad66c782b48eef363415a460b9b16182a3bacd890c1516c66c385b08ee736142d847719a921aa63b78d3289433444250449d9a1e12721adcd0d06b61aa468d435b86b634a23b7c76d0ede341c3548d168edf0d6c692476d99e21dae66e8769998e1d9e6598765993a1d8e64386c598e21ad621a8c5a892b309424a44939842124a246cc1d09191ace60c848a886b126435986b5182e10d461646b58d6a3102359c6b3189d10ce5f3843289032f94240445397c6114a35bcbdf089112663a984990d6e2f743628bec8d6f1adc5fd4753978e1d265d98747973a1aee5c486a396ea1a565af8491969a12261e58b3888f72b7421043cb8c1e0f2c248848915fa2b6c23d43cb87962caa307cac509472a74558441d945a1072237ca2b08390fd61fa846f0d46378a237c46f1bd50fd625183f50d4637821fac46f1bd10ad615a8da307ea366215ac2b51b59182e3058da107ea365a305c2b51b5516c62d88d9f07ea36522d8c2b51b51128625086a91a3d12861ad8d2c893b12743548d1c893b0d6c695449b89361aa468c449b86b6349a24ac495093610d461c449b8d6a312224ac6b318ad124e2498495086a30d224ac6b5188d124e3598c54891b123424984351861124e35a8c44891b1acc629448b8916123421a8c2e891b1ad4621448b8d663142219c43309161b145fa448b8d6e300a240c4a109021b145f944818d6e3002229c49d08a61b145f844538d6e2ffa224c49b08921b145f744498d6e2ff2223c447092a0294581848c888f0f2c59744218842124c245848115fd10861e58b2c883b114c34a84210892107422386ba8b3f194c32b86590caa182c36f833708e61d3c2d8860e87a7112c280833308f2167a081c07107a503561a9810301ce03522f3c6df0bcd161649085f90b09154643485508e871fdc17c4639800218e22cec33b0b39141619c859e80bf0cec041805e86c70cec28240e986c61f443fd407386a6040407480d480130024039424389ee090a044c08912411d063fb81628e7f0cec0c2434b867a0d2a212c86310e62162101c2010406109221cc439123d137e0e184de884f143c4d98514876f06d44b681b887630c341db83b1084d1ac63588009111a1fd448743e587ca24a22b0c561123d156e403855a813f0d5404f45ef8bde248235cc3e512510f761ee8928800f001c35c45f18be224822f9c5f31241177e2ef891e85370a6c49246c980021b2239cc37911251c7e1c988f489db0d54276471b8f5e2492386c7ab1249079600081e48dff1eb4492449f8006127a37ec3630ff50db61b689268df70d4c06a42998532249214ec29d12490a7e14f892485470a8c49242a185422492368c33b00bd00ce19c8032824b0494490420d800a08321bac375124d0dc61b8892686df0dbc493437386e6249a2b6c3530ad9176e2ed891e8bab175448f45dd8bba247a2ebc5d7123d12b61db890a890b2304494446b918a24a222bc8bd125110ae4618928881f22fc49443df87be24a21dfc33b09590e26004842a870f0e1c1c48932844f11ac48f40a5890a02945708ad70a962b62052c6d108ae2b0c113845715861b44052840f156a2a7422986950842112420e86bb088e28ac4a38a2c844f2abc55983bf081d029654c80a51535087e10f8227065d1be649488e30c56157a37bc0b501660cba37acb5b0c022d72379c349065d114619c870508fa114221dc9210bf210ea378c921095615a42fe83368ddf1f443eb89348ddb21f4370c85b13b6214a35dc6bb147d115e22b8aca8117022c6e046d5811636fa368c457159910862108a6a8d2b1a5453d45ed8bda2482339c0b9028a19ca0bbc17312ce05da363cd9b10fe367212bcc8304ae3212339c33b04e619ca32dcbaf0cb62ec2330cbaf0cc22ec2362cbeb0d5e2fa2360cbbd175e25ec5d846bf9906) (q (ReplayFast.packedGroup 6 0x197237ecb5b026e2d7232ec6670c95098e26285710992197c32540078fee001c32c87550fbe1324322864b1026197c39c8631121d001e26280070ae21324131864a8be71b9404b45c1975e19945d845a3912a225c42e8229045623c22a8c8c3028e238c46a4421997210066668ce287a313143118312823f0f4408f842086ff086c10b88f0800f13142b8854d0cbe001a174cb5b0c122d7203cccd905d2336a004c0af00f204ec004407983860edc490883d08fe2032004c8c3015e002403c81c3080202bc0a1814506fd10061db8921107a0c8c17989210442100443e851a880321a448f437f864623cc1794317888e123a03cc0af00f2070c1db892110fa01e405781c3076e248441e80091186238c46a832305e608842d18869123d0b2e5c38b8e80f30024057832305e6088c10e88f0801300241858925061e1d7c43f891e80130b2c461830b124a070c46588cf062e02bc03c83b7036a24842e0888306fe10042a888830fee2304004875d098a243c41a455185e60e941e3891e8a37226442b44019242160c326825b0be50dfe44a889710da217a165c87b061e0c2c49288cd03860b2c46180af00f20edc493892106fe238c461437f91aa0de420887fd010e163c40c864d0dbe07b419b437987e60fa2169c75f10fd0b2e46180af01f601e416588831242070c1db42cb815e070c1db81b5124217042c185f304b6238c3264079861e0c5c1858925118602bc03c87f705e60b2c1bc8143028a1dbc412837f0616249443d88cb119e03fc3fa87ef0b0e193432e825b04be1db4169437f8b8a21ec18589251196233c1878317135e1fd43f784c90c96191432f89350ae21c9437e875086f30b2c48542ef83a206da169c73912690b2e47188c28413112c46e4097901223d203cc30f062e0c2c4928311060a100446180af05de0bcc03c88e3118501e64858143028a20943b7891110f6070c46588cf11020c5c1bf890709ae03fc46588cf110215440db81d30392025c48384cf01fe220403c88f106721aac21682090eaa1db4326857f1209025e16582d3012e24cc1bc85870c9a19743b689350e9e1f4c28d437f92420dfc3ad847f0e9d24462e2887b0616249446588cf11020c3c18b84c90c961914112865f0ae21d5439280e90dfa24d2487c2250cbe15c40748934921b2ebc3348bb08dfb1ff440988590e72172448f451b8a361bf2485c8c3028e2352484c57101d12096434891e852b336414a8cda8e3708cc10586fe85df230c19382ef11c6230a177c90905de241c26780ff11860c2c49288cb119e22043fe887b0b0e193412a825f0eda20943a786e508f20ccc2b6844b123d0bbe485887b05de13243ef42ef861e154418589251196233c44082ef064e0c5c057864b0fbe08942ca82330416197c241871b0ae21b5c3aa80e90dd624d40f2886111e21c94113803292172484441847f118216542624909828e2352483c64b049a1912440c8810011241619988f58d9e1b22200c8c311ca100446187f111ca235c26a82890dd21ee2200c92510b60c2c156814711aa1004037829e91e7088c10e832e829f053c0a8832e91e3050c0a2832e91df11cc3a743c790d20f1a476cc1303e63052473cc130dae30521bfc88301fe160c326865d04b6097c331893510c21ce21bec37f06f923762b7856c91af239426a8467049a192a2a8c1070212247c2a888691133226442c48d5885627a424248cd81f603e4262887f123d19663fb847309b1194e3298658918724a446183df07e6249a463c3370b8a1b4c462c9ab0e51230e0a3892891831fdc23f874e905b195441646dd866e0a2436e87b88cb3196449a48bf99a2339a45ec1d10313041c0d9414d8312053429b4095812a24ca455c4c5066e1b743aa48a186160bd20c5c5d70316177244fcd671af52276083892091271ba443d875491231ddc3ba82970ef2111c13c848e86fb0df4499488f8cae0cda446c65709d9222e0e9893291130be44c482f4910b2e3c5d1487f88c621da43cc8690e4921de43488718e4a2744393486d90d2247a226c47f0899219e32b864a90c7195c266864a8a6b1fc426a847f0a69216e057830b05f121562318725034e1562426c25f049e1932423c4610a8a144a422c929028e0fdc1ef43b387660e9a420c7e508ca12fc346850c907b16b448f44038806249a41dc19d032e143a054c0a9015a0cba41ac64d0c96160c26484c4905b161c326481b924a07bc16d82a2902f0434087843c8cc71314331876c901b2484443841a900f116c1e2480188be109a3ffc92110ee17fc2f747fb839606fa2bdc74b0e9e0acc2bd47f988ba0f123f9c34306820cba1b1c27f01520d8a3f6c4bb0a8614423efc337098a1b7c3aa47dd8b6e19fa327c4c90cae04c632789c30c9504ae095813109b91f660a780d48faf070c057813b037d00de490803702451ef610c80ad0f791bce1a386f28fa308040f247cf83d607923e4c0e70df51f1649284030f8701bc14d47bf869e0fc41f443638106019c1b144018802249a3dec03b021600ca3b8c4fb077d0c5e18b87e712491dbe114822b065d1db62b8865d09891dae6738ce90ca233346578cb88ed335cc2d847679a9635923b2cd4b1abd126e69a8d0909351d8e66f8cf28ea732d46674749996a33223a3cc89193d10d621a8c728d8b317463946b798ba) (ReplayFast.packedGroup 6 0x260e05d832e8b7f11dc2df48d591aa24a24adc42d0c2d15f62be88dc8f530f7c36884e08c2f234c30d898282e705cc19944e1869a0d3c197417381ca034430b84e0809f1ea43d5404d809a013c0b9435b99c6015e4ad8cf706b501565ad813916b9014e029805702e50146028805502e518a628889a70a250c6e2fe831a8c4f16dc342867f0c52189c199425d84ba0cda0ebc1d7066d265612984c4931b055c19b476399062634642449b8ec6126a35cc92907be265435c49a588fe1d3a4d1c64b137e1922221c87b0885268648f84650d26175a4cfcb9b0cb62e8c5dc492b923e1194495499781721dba0c8c18f0321264613883f707d1263e057893893172ebc5d886610cd624d2030c92707fe07bc030451b875a146a360cbbf0d822e6c5d1498984d610541c649578376255c0d945ab83fa09a43e7447d865e029c019445988fa16ac22c83c48b831704486833688a316ac228401b9ade35c42ec801a85cf0b9c211408181021b424b9c38f066a20c44b9498789f2354a4bfc97f053d261625d833693072394464498185a2260c167497d83de0cd240ec823138220724bcc62b11c623224bac00305ca0cd24b9c003066d1b9e37386c892e303641b6496b90d2217a146c8690e45077e357864c8297052c14681de92d31afc646469991c6115a131c9210d32098a1d9c3a9076515563f287eb124a099c17e42ff84ce02bc19182fe8a7b150c2aa45398a7226d429e40c992520fc40644965924e0ebc2714963894e22822dac4fd0b6a11e43fc4299924a258c14c493b924a01bc49d83ff12c7263c14d435f86be0cda3f4c7e10fd224d2386c1f312361b22292c9250a4a1c32448c6c71121128e489846f083a239c23484a28f53244c3d4449b88de244c24d47698d8e1da23b9c6c70ee51266234846f1226107447384991ac90d6e489835a8eff11a43bf46b391ce1aca246c8e70919125e234841d092e2f3a249c8e709251e5e4738796881311a420440a588d20292224c46911ce10742244435883a11a447384348d5311a420e86a8892311a420e84908917107423488e70916327a4b0c41d08d2125c5e4447b88d2107423d43cb88d210741e542b588d2107415a411f88d2107408f448988d210742448ba48f03002c3c047778d8e1dda045c6c701151dee363877a8c171b1c30547758d8e1dd23d6c46f0f591eae23787aa893b244c24e44a192263404250495b88de34e227cc46f1a7913de27b84f906651b5e3f484ac83e71b5c0f9892481d703ac37d4959820204141974955924a07c418382670535254e05d86f292a3249419989450d9e0f3a2dfc4f10b7e201a4a6c10d021e0cba4a5c459123d251e19182f28b7b1a842de867e91eb1b9447a46ff8e1a274437f49458f061e141994943924a099c26e85cc928311fc443874a927f2ebc0cf8bb0927b240c1db4217842e086c197493b924a01bc1ff82988a330c2c28c493983860eda49bc8e30b1e1932498c925061617322a5cad90a962b5a497ca9909ea2a6a210c92519621944210492d820e072c0dd492b8d1a175a491c1cd014606e2236c41d08d20f2c0ca847b0dea2d2a22ac46d08aa0f1248ec0ed024d095e12b8c7718b23182306cb5b0c1a247a488c2970ef209e4488491b8e021c1419949198cae245e2648648922b02bc0e183b692171c0c42c48ed84320c3c296c52d05ed002e2348b351216002a237cd2f100634c2234caf901ba2bea20ec41d08d211ba473c8e711da2492489cd050fd6340a488cddb07e9242e20480a480870eec1d340198086006401944e589921654322847909c91b2e36586db0d91153e2a7882085ff0c2c17f44e1866600b42c684e0920b247c199844b0ae6062a466c155033214da463c92911ca2352462c54508c2211c433c9b10a1d152626488668a8f151c2a489349187150c264853e8a4b26cc29248c18ffa21ec47186df10460b343aa489980e212fc2e643e7866e11cc1f3457b9242220c23f82dd0af5225e2a184c90a75010600c80410065225619187f7098a19643ef4881877a0e9a12fc7fd11c621ec2c3825f104121b643484650aca1c943458570907b133c39f48358d1a11942b2482591be2202406c323110623022cdc8690b351f4e428884b08ad1f16083876d83a20b020ffc1eb03fd1ce6441847f0e950ae639282b90e45185648f85ad087107fe0ff81e4833b06740cb850a8bdb135430a45798af22482126c24d0bd91cc63fa84370fde075c24f454f856e20621f5c40707d60fa22a6c54f0a9a24d2366c2210cbb0c8c35e45f3898a231a2d1c8e310591546462872a8873247c2fc8575087226ac2ef451b875224ca0c4c1cb0311097e12f864c800f070c003431b8bf20cda131c5fb0bdd03166bd8d7d070a356c6b140098d9a1b22003c0af000e0edc490883d001100be10381e10a6d0026490888308fe106a003c13b015e002417a837f10f61544057800905f2249c3fb82f51186001c05788c30012154417c8327124e1fdc17a891f10d2168c48384cf028605143b7851b0b72112c216800111e200bc2f989250f8a01bc0f98465018a1b24393841312c61cc42818538800f247c43485a311020c6c46180af00120be43fb8889110221a42a882f5119e232c0a181450ede146c13188710b92001a18dc9250f8a07cc23284130e4e0c6c26282630992))) (q (ReplayFast.packedGroup 6 0x14fc4d7889683372ebc0cd8bb0945f1b9416e45118a7a14424fac8e90885261643884610b890d7e1aa83368133026404a835f063a0bda4afc7030fee097c47184e51129096e13384a4849b096c126494b887a0bca4a3c281128d1c6e254871b066d24be30d88e311a90f1623c894b0789244e05d80b907362822473c6eb0ef122461e980011305201e51c8336886b10d43a347ad905220bc49a477992be0cca363c751135e1d52360c479100d186630c883c84071bac40f89c304050c5e14b8279062d16c66ad8d63130913463bc82788947100c1b6446d945e24bc236446f8d822242234ca2f125e27d43d684a2883b27d4517892f0f5a1b1c234846f1226239c20e84d10b6112664fa8a2f125e1eb424c474793ea1d1a24bc92f145e125a3cfc9f50f3d147e4fa851e886b24bc51784348d5324bc51786a8892324bc517849092c324bc517896088f724bc517847a879724bc1e5411f925e047a0caca2f03291226517892f09111e065178780801728bc0058b8317310a5e360829684f31b0413c4a4393ea328a520ca2f16fd28fe5178b7a947b27d46534a3b86be24cc18e82fc94731b7c3ef89af0ea128de34e853d048f091c29d495f805a163440c488f8dd2208a32ac2f512be0bf2245c655111d0dc63f8873881c3038437d4287850e0f7a04ac371012a02661b6809906e1112651789f5125e11243a3876309152446360877b122128d60588b9a94672eec5c386a28ddb1ff437645ef924211fc44185ee8d6b1ad422943898ffa1be20b7c0d902dd0cc619883888ec731b43b146c19b8623ac6e2412d97521b02095c12b025a031a0cfc511135214520cdc19f03360cd2518c1470f1d28be5b8814916e5277e49483f104e20f7a4cdc0af061e0bd2064c92904e203221eec92913360f724b3c37512ce0dc22f2c41513bd178e2f185e50a9d28b64c38d668a4721a42914a2b89ba0a72514c6bb0d65289e3a4849a903b1b7c3a8474d903a0b343a64a2581b20352511c7eb05f928864978ac30a960f2a15ac92f0569287e4e98c7a943b1c24385833293bf0d1413e83789337266c1f1497d8b1e21f42a747fb868a1e3a15ac54b05691eae08387fa8ce31a4c33887aa8b87170c2b647d5860a0bda1afc30313bd0b9617287d506bd08364be84dd066a0e0c1064a1b88a62ee45e64a198842015a229c7ad08a51ace3d686b289031eb424047938f5a1e4a219c7ad086511263d68448886b1eb421a448b8f5a122a50bc92511a60f3a1afc35f066907de0fb81e4942b1ff4509c87b10b9284637983af074d283e47b88fd0a8d28360e581b28a6b02dc27a853494171bac0fe894086f703b41bd4a09887a0cbc3b787d0940f238c2c6854e940b21ac15c8a0388ca247a500c7e508ca1432341c92911a61df4242467f89e61a0c33f425181ee0394490847f04a10b2e5de86c10cb60b2a0efc1b709b6077a4ffc4c50b8a118c438461187e6104413e814707d105be1ff816e8bbb2d6c3088b5c84bb062c12e85dc8a6b1a9c29a49859af2351c3b246ff9ade35c441986fe8327064c49244c1800a0cda0c9c985098106360c9818d126527f6084866c880b320c2028c8493f716342b649f98896247a4bdc9210396041c29047ed92f6269c3f649f788ca21a439647ad97b61a4c5ec40a58f5a02944b78b52814b02945b4496f96b62d745a5896f169127d664d828119311bfe6b786ff1ae106660cc833689fb1ff44e844fb8d5e1a74160405389f613f419940518e0e0bd2026c05100a6013404f49c790ba271c42949f3883e138437d49f184ce0c8c4ec44db89b606da4ecc21113b1094649082dd04a1106e490847f08351fee09d87fa93df1a74279853a93db1abc0e5864a8fbb240c34e84f30fb927ae48183d70d3a1f1e279867e814f070c05381b487ab1f1c1ea49dd90fa0c6c2d685f68c87190c4ee480190020cda4eec5870c8227724a7c0d3129d279629e853893bf0c3449949dd8a7a14fa4edc1c3015e06d24ecc30705f9106e49086a70835275e05788ec92f712ec2a1851292bb1fc42f64135816e1f12096c12d026a13724a7c44b0a09243e49282a1129e0a8a3d5c1b512ba06ea3c7c92907e61ae23c3c78f0f0e2ebc5d88ba712f62e6a103c50f040e14323d4c921110e02223a7c4fb09fa10b2039c0d900e51cc613d89468a6f199c48744f98f5224a20edc4730e6105560aa8199034e14dc3a781db0a01128625084f8891b12843d5445388a612323d6c0a516d513e627c87ac892b13e46aa44938926239c24a8c6a93ab124c63349d38926319224eccfd0939260e05c89828d271a4c48f480981ee2024386459b90fa1ff42cd49d19252052434c45ab838623c40dc421f843e0cbc37985aa92e7070c05781070ff507fe10e826f03fd185e3be86168f8724941ff87c291eb1c0447a40978e12025a32cc3230cb11dc61a082010f9d16fe38585be88a3117422846ff872225ca30fc34704d207ac31c41518dfe249202fc151017209fc02f44c3868209ec10085ea8963187c26184b10ee118363068b5c8c4b1dfc31249cd90d20ae24e5c0b705f1272648f846510d203ba4e2c0bb05e9270667d849c937f11fc12849bd90061ff41ef49b9809600ca4dbc1c5038224ca4d9c42d08ad265648f8869132a21c24d8c8691357119439148c78c36231a4adc77d12b5) (q (ReplayFast.packedGroup 6 0x2e8c51941f985aa0b440fc856288b32f342294455955e2b0c2a586a888a307f40f2444f880e0fb41f1437989c20de21f0c7af130e227c23743d3871e0e4419a43bb816e1db21cfc4c513090e7649484e10f1d0e6e3fe8903072b16dc4b5403b807600ca1bbc92707e625c210ac3111265062e362874682bf1b3c3734155863a1f52032c1b300ca06d2004c00912520e6c5188926813310b42af400980120e541cd837712cd00263fe800909ea0e6c1ca839d073e21ec0af80990292051c09d88e30abe240c42887c505821abc277815505021e0c4af82f282ab1ff447188d5094603744fd88f50b3102663fe8009123e13bc27880990b66112c4a288f48133057c00484f509e606241db81c50d260e7c0d981c90d5e24e445e891f08ca21ec1ca839b0ffa238c1dd839d001213d40eb85650976238c1e1800907820ed43fe84f507360e541ce887b02aa12ec1e1800909e20f041da84f507360e541ce887b0b5e113c372899501e61b1c04c8337034e08520aac25f0e060cdc4ca809901ba062c4fd85df106e05543a0855e8777179c4b3421581ba177a0afc009073e21ec48f87fd124216b427a84f309e2057c0d986af08fe02242cc894511e9075e5248993148900263f28008808b1fc426a853a8013247c10a868514a20e6c1ca839d073e21ec004804505021e143c183bb027605140a181d70882251c16082f30d5e1fdc2bd888104be0f9c38188c08777294402287830f0a0a0448f82150d0a1a4c1cd839d073e21ec0da80b901760f4c06883531412260c0f286eb019d075e1cd839d10f602ec4c18a0903ca1bac06780d107a5046e490847f0f51033e4718778808b29443fe8a51042a002408d8045123e050c0a28147124216b44d3839b10f6057c353883d08fe17bc504858b0ace14142e880bb066614ac47687ed0a720c6a022c91f023624842d68009042a1a1434889a70d2629441cd839f10f606ec0da89db0d5e02e405d87ed08fe17bc3ff857906361644493824b1412260c21e80010c720f8436f83d3096a167431480cf008a1d3208dc009123e085434286910d2629441cd8395073a0e7c43d8881026a225c41e88e30236051c0a184fd11aa1f4c47e88371196128c4b380dd0bce10a44fd81d7017622420ebc4fb04be0f9c4d787ef1186075a08dc39507360e741cf888114a2247c10a86930d0a225c4718009107a21ec0dd81b5149a1abc08d80bb04be0eec381892712ce092c2f38983087a0cdc00081e508aa239a1ddc39b073e112c49380010567092c4c14009923e0854342869314a20e7c0a481b5017600243c287830775002652887fd0566247c52882150d0a05241cf86710d2606d405d89db0fda002449085ad10f62124427896a8567247c52882150d0a05241cf86710d2606ec0da80bb13b61fb400489210b5a1abc1cd887b08fe17bc2bc85d10636164442f88a5124e0acc4be43bb8c5a0f4a159c9130497036437d400987360e541ce839f10f61ff444083c3139e18b4317850107a6034c37280090b5e1b9440c86c701e6263432141cd839a02dc0d9421594a208543c282810496247c2d684510e0611644a2842d0afa0acc29e83bb0976119428b458b9092213c471855e8777247c19b845f0ade275c4ca42b386a60e6c1ca887b0b160e6c1ce83bb0fa2260c17987f7101a0acc39c458b8dbe162c33b883112cd114652882150496247c2d6887b116222dc4b54215842a294448f824b0b5a0e7c2288903109e20dc4ed85cf0fda294c26283370da627da2dec8cb11a914e636c800888a3294448f824b0b5a0e7c43d84510b7a276c29c445194a2247c12585ad073e21ec2eb89db0c6a1144216896a8baf247c12585ad14a221ec29cc45112d6280425a842c889f20e43878711089e175a0afc1490276057c26485388adf117c2a284268a73238c353858f0a9e1bc21e2ca1d0b350a3e36d800884972944490839507360e741cf88810ffa247c43d88010292295c10a82810f0a1e0c0a3813b0896238c2af884f11ee20dc12580af0d7a13ec4af424b91c6247c3f689670bce092c1e28945051e15bc414882f066e14f422f84731076076c29c480194a225e43c2891f0f06112c1ca839b1242259c1ce839f11021ff443d880114a225e43c2891f0f06112c3fe887b120625aa400c8010ffa21ec451896a94af238c52b4215829229441ca839b028e238c46a87d30946037410a4979872a0e6c4908967073a0e7c4408a510ffa247c43d8a59123e29441ca87fd073616dc4bc84a301ba085252cca5914b6200212ec25d066525ae381896a9003179c529880094b7238c5284a59873e276c52887fd123e23d452c8a00900314f44004a59896a112a3eec62b0fb9097619c83d2849710a40c5825d066e092c410480193b629344004979920625e252bc149026a240c0a3855e94ab16242b64a53923e1194434825292cf259c49346f18876248419b84710de122f605b88bc94a324a40a3839b0f1e249a527c1c9038206ea526c98f0fd9292e29e84268b9f247c2fe845f0ab115ee3fb892105ba11fc35385cf0ace1324280857a94931fac17a4a47896a144a522c7eb05ed24463058910925b02ec4784897827624b218bc08b0daa0c5a1f3c89707cd25d666c8cdb00f225d414a483d896a20f251cc6fb02f605d215bc2b70d8d14fe08b80ff0a7a) (ReplayFast.packedGroup 6 0x220c489813480d71df4492870b00ea0d4c071806b1306057c493406b8efa24941408d83020e038c1de870b00ea1e242d789e3094a061c17a87f706121fac180857f0d5e074c0e881c9039617b423388d7090613542c88245046a27b4092891f10d211940358429027204dc097893307f60684491835505d60cd2491c33705721c0a2bfcd83020e0b04360891e841315fc104438793521c9a175c38705d60b0c21149139206090c48f470b88f21c2c066891e8a531fc435781cb0b2a241c29440e381c61e243c584f10896247a47cc6af039613a2071c7fd00ea1d1a01bc037024e011c0714121824e00f409048f590060d1443d890a91db01b416f829e8c6b24a413e863487ef100c1fb846a91cf109c28a850f00e21fac14d47c98276040406c87c8859f1bac37482ce8ed31d943b44195832a116241cc2070635114e0f5836c813f194c2294093853e024c04f47c7924a25fc14e42cb971e2ea416546018c0204bc490474d8e0e061a362c4f505e5122620c82d6832b0ad43bf8b530ac62e4424486c50329151e2a389ee8e3f0c9c21e86bc8e0b1d346b746fd8fe2132c3dc45418de6150237cc65f0cc5153e62c854e8da312ec1ca44c7898e0efa35ac0690da11a665ad8b5d123e1bd449086fd0e3d176e494862b0d31115e3158456815302a4185826705e9134e381887b09a514e6225885e828b051449c452f829224e2168c2d10fee1d2a27bc983029e2832269c6e90fe21d2a229c5bb0bb50b560e1813b1245065615a877f16a6158c307819505aa2e1c2488453146a1ad20a6c22102990e563f284650a15090e2168394829b090c0a686f8850b11942ac42438a721a143e38927068a0f0c2db8107074e21ac1d784650fca294c297824304721c1450e86cf0da6215427b8838805b0a14016426589a627ea04dc365013609923e3c14d0b6e1a743e3461d8e0618721d8c3fd0761219613d88648d0f147c3d040e381c60cd2256c6870959222e0e4888a91bb194c326414d829a240c494414d920609f40a689268c4313cc34282530d0a292a198c41706610646494862111a6103a026c191009a0cd2465c4191195233609e8a24919708141bd4541865e150451246f992521ff437c48c38fca119420947c78d0a1f1a3f1c107074d1c7e0978334895b1f8c47c88cf09591c163f288b681bf035c06f87048bb71c7c49a414d87e60d140a383de80d7053446685da809b01ac02648c1881a24ca373c40d0661063e26986e681b7063c06d45818b02237239cc7391add22de2328869143a1c8a06dc0db04c91ef602587bc8cb31d7c32c442b900a23d2207c42b13ce103a40fc8231386207a117c22f047a0bd23edc9d30fb5229623085450a1d228e34e83e68f3f32443cf4455955e2b0c22a854b113f28a432d86b28d531acc354865b1451224626484ec911f0b3449340818c8a02043264865843a11422a7cc6d0d7e062a040c1ed0a9d019e0338080909b0fcc0a383de873f1c0c1cf4821864e14622a7c8210a9e213419b448791e2029a0cdc5c10006066a1fac48707e9212627a8693033d11363f8844c849b09343264081845202043b747df898a1f7c23984d8893b338c24e483b93aa31ea41cc207066d09261fb826b049117d60a385f4905323844474447888e123a2fac26b0be920364cf84589013085c24b4801933a0f7a3eec11f0c1d1f6e63d87d59922179a3e8c47f0d4e25723e2cc590d6d0b565c38b8f0d2a0b5204bc6e3012d1e4e6698ce68d6f1adc29f86be8d672e1c2488a29146a1aca0b1c32302c51c1600b801313e51b0634287dc89e31c1427886c080e70d0c0a1807289271e4c24944338866124a3cbc7930f2d1eb62198796890f0a5c2434447852e111a3cfca3d0f3d1ea651e8cbe8bcf28f465e40a5814a29021bccb67147d05060a083788407179c49442018402080a227c44f12510e6e43d839a8ee724bc49445e582821792308c33f0c211dc61d78a04819b03344a7476d85be1064133832300fa081416b470d81ea2022030c0250042018230cc0f501ee1c322dac13b12e50d06259861883ff0d040ff42698e0a16d204bc783012d057e1348770805b00b40af474d8f5a35c228bc27d0a2d1d1e2c689f48d67258435943d387a635ba39cc8291ae11bde5dc86b4892f09c421f4453892e114a36dc3f30db313841ef415f943a057c19946d7832a1a5236ac7750ee60c5a200c4010939141613e85048d8b196c5dc468f91ee219434786d68d7714f42cc85128ce31b4c3ac87288cdf193c4168336823326d408c465d91d6238c321c92904fa0f722efc5df0d6518e66b78d710b8e0e441c7866e856f1b7c15b88228c6b24a40a983dc8bdf12546b3459f8ca61fbc2cf45e789c2277a2efc2e50d75175e27085ea8ba31b944a0459d8d2606ea2c5ca4312d115f663b853e85ab0b540588bb88af724a419f82cd946224a215bc2cd056d12065e884808acf0dfc296456396ca28fa1f6c3ed07d114fe6468a428a7724a447185af0abd14e613e865c873f1f941cf43d387a635c228bc3270dee13fa040c6f701010b960ca86a283f313740fc407999b2336c03c82e48a0b0c9c05b84fe87130e2449444fd8b0e20cc33d44ef899214fa13cc6d504f10de620a83788947020c33942e58fb60b92237c26705f900160cd80050b810b565c88b9b133e))))) (q (q (q (ReplayFast.packedGroup 6 0x109a04eca07103202041f386eb08be15bc39e872f0bd6174c4384065880e247c2d98537080e247c45688b9117622cc14085e9013a056c192831d0b1a15b449380dd068a18441f983eb0cf6044403281b50a3626dc1c58372813b0a0445988b9123e101c29b85e9064a0c741a9876f05ea249c0a3834507d6044443d8065036a106c28d809d07821f8a2f4c8690bd114de1cd891e862714dc18944078f0a14043c1891f117222cc29c43ed880e0fb2248c491113d04de48f8207026e1b6c19b41998fca0662400c33d0696093c41447f9869e0dda105c5270fbd07860f0820b0c951da64358a030825126624c846988d235e23a5c3270a31183e492838d124d13ae3b482788223041c08884638c1e248221cc10713b5063e07b8075031d0db648f831b0b521a0421c833708c613ac2ac80dd10d60db2210ccc5084112de13e84b68d4b1f94352802082af055c3a5420788ca081a3f4ca1d10f110fe494827d07c50c56009800d094e10fa091c925062a048a317c62f107900e6492806900711ca614f829d0fd607cc394415f8452057a29cc86910f614e2289c8670a251626439886110bd139e2c484e68fa31f9436d428d824624ec0f9828c8f830c9c13d82f28f6b0df44b345bd91b616f23d9c2cb09011e6e41c85588f331f0437e478f8fd622223c4c1b1124d119e49483df10060d1423346638f321e6c3b18c7a8c1f221c20d432b856a183a01ac75d0eb60cac01a86628e871c0c455472b8ede1af21aecd6f06ba249a385c8030ffa223a37cc1c7039e24ca36fc13b038606e2122c9291206091236dc46513991a7e5d38bbc850b21a4142457d98da1afc2be469b91061882347c6df11450d7e2ee835e8cff1944492466d84421552235c62b08d519a638187de894b11cc252464d8dea247a323c6b7197118de481892882af055c3aa463389662872304c609123d13862a2846111cd06c648f80bb036202e427086c1125118864df89208c33201437286188c0312e40cf45f587620cda2f6c3f1096d049e1d78880806f04ac01b406387e209ac20a83e880bb018c02e81268b8707c43194555864615522bfc92504ce206a2b9c3af00120e9a0d8c91f0d8206c43c740e186460bf206bc0d701c1157606c80ea88a31fdc17c428389c20cbc14181e908a112de20884b688eb19340f686448327045c07c80ff08060fcc1ff819308ea24a22a8c0af017a2102255c8f113b50e56420868d097e26ec1ca4471924211c42fe84aa899b13343e087b88253193c41683d1100d049e4908127129204a21afc2e906be1a6229ac147122914a62db85ad0792283449041bd8b5a0f242db8921039606f2287c9250616250a274c8630989135e2168928898f08643f144ad8432266a1e0c3b5078224ca252c75f09b1127e110816288f71d7c477446d92b219b2233c87b10a5116e22d81b286c32494133836088b71abc4ae40db8276036a22bc92910020f8a229c929068a0b32218c6d30e5906662138207033110ae0a6891e885324841de891c870f0e1c395440f880e23021fbc92900ea1572119c46d123d07d611981f50c8d0f5e0528b350811090e4bb8242806f00dc49042658c42247a104c0e5041103460688264832b11ec0ca43b190aa247a1d0c6db1251063e07a818e825f1a14097406b81ee01aa1ccc345100621f4291436191da2492195c32b0df1026e1b0809a86e30f3446540df801e037a18bc5f512510bae43784ac858b0d24466407f8f0610aa013c8d10d1d00863f58742803b008400e86988047009c011869880b321a42d685a4806301fc018805884c312bc2634255838a0ec2128c9b70375091622b89288487068c0d58a38846f103c4944235924a07c401c41bf8c16107418b41a1910625aa09ccd771b5e244209bc91f10d21194218405387ae0ccc50e80530ff104be349889680d7247c225886900d504963af849e824724940f887c281c70ccc50e859908b60ae429e850e808f011c09140618f66018203dc997017202ec4c186f30f9d01ae2b9892a80c31c2c03a806100d61abc490858911060942035c061124214d43be892500d60184490870b00ea1e2c21687890b5e061c26a82dd14aa03742c4807b058a19ca03dc07b05821a6c274813b037e1a4c4f5407b9b060e644a683a3124e0ffc229406b80c224846c1870704420dc2030c70b00ea0d4c3c5842d0f1216bc6c180e30efa24944f1810700d61c1c110822904560e5c1d082190ede265c09c80610e1601d42c6812e80c323c4339806913f2135c03d80610b2203b42b688f909d2192406e82c104aa0984481869f07ee247c0b882430cd619a41b688750fd20682030c9250ce6135c6c189f9020e0ef42d78061000604840e888f90a5208d42418125026e247c434842880c3249433984d71b0623c44fc8107077a16bc11b8d8300c2249211bc335123e21a4232823711f208d436089a1036908de09382c10c021a142ac41a1898a07cc2a8407b80f619ca097cd8300d60884385807506a6265c3b7822b04521c1c3c5842d0f1216bc4f187b51b06041c1a988f9048a08dc1758d83020e0d4c0d0883f0d3a06cc27b815b025e19220d0c69d03410bae27484f7120619fa122cd83020e0d4c2e1856d1086068627b86490c461b1a09ccd8300d608843838370825f18dc235406b8f161c2c0358d830fa2) (q (ReplayFast.packedGroup 6 0x1f9436887ed017a155a004c0910032013404d8037124a08841d3800903e6007c49085ad008621f431a87fd01120c8c0508037124a1f9400c804d003e02444908089013600dc110804310fa18d43fe80bf0032013404d8037124a08841d3800903e6007c49086350ffa00040fe827b0bd6119443485bf0e461794427853a817f02e405d832f06a6053c05e89210b5a2494232824b0b2202fc35789ad0c5a17c434985ff0636178c500842711b212d450783c4817f24842d6838a8143075c2ab82c10d5e1bc4050846510d2159433e84b50b1a22da050c23b05ed026e0268037124a043440b809b130607f443285eb03e61f9423288690825026e40b832304420bca048c089044202bc19182f3102e070c26d40898c6a00dc49282210f12240c0b18388809b013401b8925068e0d244c1809100be2534379809b014202fc4908221128e1fac43e86af01ba036c492894d09b6030c3498339100611942b284b50112249411f86710236246a044c033090602241998709051d037649085ad0875036e26d80c30d26249429e80db124216b423840db8da20cda05fc3470692260c048805f129a0b02050c1cb029a0b0204dc3470692260c110852c812308841a38349130614b411083470692260c19182f3017e1fac03883470692260c40b855708ca1592026c635073500de01b861f064608841a48983030d00de31a82210032187c01b84a3129a0ffc09d82ff04ce0c8c00f8043124221f40c381b11306092c06c82430b220bf44ec87eb10d2013201bc61f0646088401b83491306061a01bc86913e218d400c801f1242156c17f868d044215542328037017a144c28684b30b5a287415c84070a7900de1918221030d007e11083c30fc5006631a8221075e266443583ad123e006405d80bd015e02e42aa801f0c3e099c10f894d029e02442a88835118a01c425c8037123e1a34232887d139203742ba86fb01d60cdc2c882bf014219da01bc9210786072c3ec8331006e0da41b5829c8123006405d801f0c3e053c05c894d043e247c1d780af044215540d8886b133218d41ff8541027a092c06c82431242164443e804c803f0ebc00c81b1015e247c1108555017202ec1d683a910d6266431a813b003e02440d2809b044215544cc886503e614da04dc9830a8204f412589210b2221f402640918276088400c8555017206c44cc81bb129a21940f98536809b04ec0dd869308ca1ff42d6867d058202f43cd401f924a1544057813b0aaa02f43f686350d5e072c0d581a3124221f400f81ab039e04ec05d832302f605f40bf818d049610f44c181fd05ae024417e401f82ee01c400f886513060d4c12580d904861644201857908ee251425485ad0de1007e1b5836702e90066191822105e6061c40b89250032072c21582c0803304ec191822105e6205c490887d030e249414082f70fd6058c31a801f096a12ec06d832304420bcc40b83af10d6061c17b87eb124221f4026891f0aae007c49284bf0032026c0d9807108ca03bc06e8403030205c206dc91f124221ac2ab846501de013406d8529109e1dc437840db924208dc11c83c48137249425d891f08ca24842d4843b04ca1b4c39084c4803f0c8c11082f3102e247c2ab846505ee1fac2b280198442055419182f3102e09fc398891f075a0ea44ed87d7003e071c0e786f90d020062026c6af0d4206ca00fc22102aa0c8c1798817124221f40c3892504fe0a0417b87eb0e62058c48f83ad075221ac4cc863513b61f5c0e186a10b52071c0e786f9031a102c1fc801f08ba0064469804d00e212f40bc86f106ca1b4c1738524809b1fac492891f11a6285c33d84a903e612c41b6401f924a247c17585a901de15641ed85fb0bfe234c0c8863f079e12a40a888ff03e61bbc1b6401987f2102c1d483ad031a070c06d801f01360364211832f05c6006402646359252105431a467b8fd60b1c2ad892511a6254200cc10f0031054e0a989888c5b06ec49682c08ac7240c1c4445984fe09ec4ac827d1252099c49283bb12060e2215ac2b50ac60de44b7832a83a302dc0e881b2806f00dc49040b18dae286c22c80b10c59198e18587c28c5f2cd408f403785be0b6c01b42c786161fac41a42bb85760b1c393462d97360b9200fc933031a007a08fc11f0ac60de44b787dc8c4b2cd42b643c18f020f022f3cc930bcd17b664987a88bd332443d445e193aa198a2edc9d518f9174e4e9866288b32eec22c43d787ae2e4a005c3d7001502960528b928b7b02945ca45a7814a002a119c2330d29167611986a28adb08cc5c842b5856a18922aec2b50efd047e08f8624880f03fc20345398f8e1ca2141c8031001049e19e8126841f083c1414537875e1da2273c5a709cd0bfe11082fe8a3716f4494413d827a157222fc26b0bd910ce3fd8928841303dc10440d18c5a0342088c1111251063e069818e88371e14317406b81ca01aa06fc10101bd101e18d85750bc10f063c387b30865033638880cc87171a6c4904373823e1dfa066c479019905065cd865b0d3d044648187fd0bb5027608c812880cb247c45688b9117622cc3c28281080e14dc032809d124d0196140806505e61e0c3838785123e22e44598538813b02bc0a380b701760d4c4c180b9017a0d3430881410b1a21ec2d98465140e1604068809d0a7a1abc37081110b3a) (ReplayFast.packedGroup 6 0x1a0a1ebc4cf048d04e617c813884db1fc413640f791a6186c47180f6878b112c4b5437f8c160b44223420d841a0dfc1e2892911a6078c0578773128e088c10e83e686ff078c05783d706fe072c26f437f841a0dfc48f82d30e060f1449481e3015e0f5c30d887b05821abc09443e187c2247a1f3c8f112710f863468284841b2494106830b04ce02bc444420d83c602bc1eb820d0396137a106c1e3078a24a430d8703124a02bc1eb887b0a32196409486af058107ee0fd820c86ff0c3c0f180af0a5a02bc1bf8938829f053c2a743db83e2249a1ecc8c712510d9e24e848d06cd0f5e381891f10d2042408383c51252169443d4021804212921e7c3d9076d0e0e3d2835b009e353c3db8d631afa0e0a1e2c1e30a6904ae252809d0fbd002e24c800a808f04ac02384dc877f10dc19b43bd966a0ad21dac3f10db10e9e34b86ad12690b4e38182d287170ed43f141a78a9e1d4a0cbc197034d0e066a3838087131e943c9836c87070b3c1c1411f966a047a1c0cd4f070105fe3d088bf009e05fa1c1c383088d0d966a7831b05ee0314171836487071dd414b43819a8e249c17b80c50eea0a5c223837b81161edc17c83851ab50de61ad87751a9e03121bbcd4f05ed0dc663686bf0f39099662c826486df22fc1b6c04f13820d9e3d78a2d05c635ec1b2c4470eea0b42198c7651af10c6e24a87b085ff12546b442f9930e1ec217bc9871ad10bbe66887a685d7169c3c642e78b4e1e1a171cdaf0eed0b5e6d7877a85a336bc26842cf9b621dda14bcdb109a109e603883be80af1fac17c400b883a0f5c2048b5306560de45c7812d0902287c3ea8cd119ce27044c38d671746286c6308c770a7e32e46668ce300ae353c6b18d7d0c1609e400587870f2e174c28f87a1009e1edc045848f052e376a0e7c64f039d036e18380da837f26040df42338b8624920a6c11f029906862d681a0827f1fe44934019827e0062072c2bf0465034607280d081eb03d40d142bf856a15b2142c285123d0ae61de824e856721ec485415782ae0adc19b428f8e060a3c19b42a784fa0b0c17c428f898a21fa11ccc59047109b623d88aa82eb23a40ba84e884cb31842be8cb8834f069c2ea425784521f02129c92503d61f3c15382a283c7247c0f1839a849f0ebc26341e383c6114c493404d867a10640fd83810099076e3af81da8497316463686bf0fb5090e037850e847331842be4237890611fc290419185d217740c84037998a00da0fec38306e100de3b5803719a107be66287a70f4233443288caf008500de2f480370bd9078e48f85b710f621a4385890a83af131440e8336839f35c439c85c70ebe11ec36387ef101e204c46e41c7864e272a0d1cc6d1076068a0dfc2cf05a106ce6318c770b1506ae35f8434834b2ec43328bae83471afc3ea419189821a620c6c54f144d06064928cb10ca2289a0bfc9c11b620f820bec35f0d5105ee191817a8253238c094417b8442061a0bcc7dd0bbd05de3f582a282eb23a4416417190f60f0c3aa415d84221e240b1415b8dd221ec411824f088505663f0875b0e49036e3f5830b01b505462db88691206215a07ac83b01e9053e1af849080873184021414d8a9615b209ec5631251010e2ed80428237094c06d4103924a07c41f8829a81ef157c03288c881eb1f5412b85e681df2e1c05840eb82822e1c16540dd923e1f442fa40d3923e21a42e740cb8a16078c4d140bf8b9a1fac4d540bd8cc62492048c7eb05ed00a63728701005221ec3634029924e0244014807f124a041c0a987590ebe0d1400088e30c36188c33786af0d3a26d43248591028e0acc1604029923e0e6c03f89250122249c48f814701ee034c014807508be356c3288cef198a22ec13b875f0eb217942e08b3508122e1c0528b9b0d3e09c41a283f107d223ac08385a70f0e32c438086bf1a8e20143728c6d00022f1445e843909022b0c5578493023e152c3ce8b8f0b3a08cc28f86f714521e8441d8c63009e1f5463b8cd10a7e339c21089c100ae261c6a78d67018a1eec05f8465028e1cd440c808d0b22131412589830186021435280bc817f17445a580bf03e207bc62c835f093206fa05fc925028e249c22f8271068a0fc41f488eb01961fac01c80bf05fa1dbc1cb87f8819711940a38927068a14dc43d8377011a260c26280c3010a02f60f085648053249c2f28147020e01fc4928701100a1b94364861900521c0437288050d921c5c38981470eb21d7c03f892501a606c4315869d017a1a743158271068a0fc41f488eb03c2165c3a580ca817b0cdc22f86aa805322f421c87170e2a1c4c38c8271124e0d141f8814707d223ac3ac800108be00a44c180bd049603642c8836f103213f4361873513c900a60a3845f0e2e1c54389871904e20d141f883e90e02030c04280dd0aca131406d810300520aa415785910d8a19cc125876e81bb034c07a825902ba1a2206dc20703a9032e264811701fe13cc51b40c38d5e1a740d940bf924a09c44c882a9121d02862c383e681371a4c06540919242000404880a102b2056c4c1876f0e82026a050c27d00fe183a048c4110121026e38785d08123248404886e5110e034c0d6807f04922492048c345124d022605182ee809b0ef41bd40438faa179c01bc76318ed0066041826d0d69002648f80090136024401b89250a86))) (q (ReplayFast.packedGroup 6 0x32c462c8aaf0aba2e1c23880a50a9602cc561811f05961e5c5e284810ba6147c49286510162010c3d28c610bb6249c381891f10d2109c59a8a210016356c6a38cef009e01ec09d814317360214636823900c200dc66289c1143228b46a787b7018a358c16b844705a2182c6bb833105be0f4a03dcd4719623164557855d170e11c4052854b01662b0c08f82cb0f2e2f1424085d30a3e249432880b100861e94677804f124e1c0c48f8869084e2cd43fe887b0016356c03d891f10d21194557854b01662b0c5e280b10ffa1c0c0058cb118b215745c38471014a047c16587970902174c28f88e102b6018433682f103a901ee66288bf138228b43db807b123e119433682f10e4a1ccc04684c480f708e450c8d4f018a358c1fc82d71696111c168860b1aee0cc41e9849b003a11bc3a4406191c21ff40ad887b1052111437487f119de23dc47e891f10d2119459a87030a962abc44982b70fbe01ec3ae853d099601843dc83d50632084c345886d033e1584389818f0b31021630f898302f501ee49286511962092c11c8cb90f261e9462c8c6d143e356c6a3892706da0dec23b8d6f1ae211343a9838f10622d2c0a7400b924e17945cd8147124a0d144c8840d04e20fac32888eb123e119421a8107178a0ffc65880b31586152c6ad86bf18b2351c5c38aaf166a02c443d87030ffa03344348427024a007c636802904720adc2d7820b03b210d40838147123e24944938345132223ac2f2887b0e061ff4138846507d61034092801f005203342d7820b11fa23dc459885119de051c4928927068a2644475870310f610d4138891f08ca0fac2068125003e0adc557854b01662b0c5e280b1047231b44348427019a2cd42f28b9b0ca2041c1ff8cb11ab61afc62c8d47170e09446628a191a9e01ec3f5881b03361a640058b4b0d4e163c130407b90d21c0c43d892708ca09c41a283ff1362046c0f9868b010a04fc1ba861d130601ec417820083b3166c4b583c5169616cc67782790f1607646628a191a9e0a8c3f5881b03361a6400542a38e0611944d886bb03e613f41ba4279899e1c0c43d82b718da249c4348427019a2494328846507fe32c40598ac30a96356c35f8c591a8e2e1c55782510e7e09e466284af143206446a7800b034a066c26282db0a71082e27a859901861634104847504161912130c47f09de2772128c70310f61fc4374815b08f61de41308742824b041c1d483ad072e0494511831d04a104961d68107124a0ffc29b8125057a0b6444581ba824b0eb4083892507fe14dc0f982bd054606ec180888a816b11cc09240b3816624a405a870310f610d4247839b123d123e249891e816b02cc4948435026a0e6c48f40b3924e10d4247828704fa0c9c38181370fd6015c0a38655016a02ca247c435091e1b0448f448f826a1c0c43d848e850f24a41f98147123e0eec4348109020a040447a8286892721a41dd81090b49123e1dd891f021221a42d240c7924a176400d835d018e0c0448744778ca21e941bc446f8d66153a08dc91f08ca046a236c46510ed0f2e110818681cb0c1c23740b1970e2cd415a8b8f123e03941e580b0847f0c8c10883c3049e041c1a48347130614b4179823f137210f218bc0df13050b7e16f8a26841f08440b182cd017202ec1a7820e8163286c49f8b870162286c172c90d03210b7e00182e480db01b416f8538803309ac20a87bf1306006423642bd8d2607042b280c708b904de48f868509e6229409b42519116094206ec7e5123e11942b284b50976112c06e42b1924a24a418b892707e6051c35c834f069a09ac48f843510d2119415e82b1076a19cc381878f12b223cc391845d0c0d109e492842700da0b7c13380bf83e602fa06ec91f10d20372213c92507fe01b416f82670539037652980dc85e319b421a89270a860e841788924874319b40bd861f09ea260c10386290d2601c40b742f18fda1b4427a869312790b266ad8d47124e2e1c4928cb10ca232e43d2879307120de41e986ff0ea600744868426816702cc17883a0857b0b2415e83e288e3029417342e58d7e0b9222ec1f300e21e8c14e44439252051c064432d816e0cb40c34367998a32e401b8366887321f41dc8a1d00b10a162d6868b0bf60a12213caaf1586109a21bcd47124e0d6c6a780c51ac61b546bb833107a6126c00e84490e910b960c58b870c72171c00e82e486df1f541b743799a8e249c6ad89c1145a12843db82e3088e0b443ba80c51a9e0de433f835a8133106c04c4435880e247a1b3cccd06cd0e4608780bb05810de602789c1145a1edc1b682e31ade35c4223839110660b444ba8378886313142188336885721a446141399af604e2213c54b0891108e46f86b085cb0b944868a28884304344a68983003106ae63681aa883b354417f80c50eea1b5404585b1088e184416841c784ce071a204c543033d0dfe16b8d7706fd0dee6308d47198a07bc01b8651199a013c4e0835b06f50ed605c80bb04050dee6a389271a9e0bfc062877505a20dec2234273925224940f88497060e09c410d83b5007324941398038880f24842c7888708fe1a9c2bc43f9923e11940628d6305ae111c168860b1aee1c0c2d688691ade35c42cd8159105e23f447b87050b421a2c14243658f4a0d6c027836487d300d40ef41fb83f60cd21f3c92911ca) (q (ReplayFast.packedGroup 6 0x10d42a580191586047c16584810ba6147c493800b00e6247c59a80b108ca318402180c91a8e32c42ae8b8708e231645e287ad014a047c16584810ba6147c66289250ca21e8402188bf091a099c493861100e60e1435f810710d2057c38189830582072c5cd859d11fa23dc41f8cef010a2704636823905f228646a782ff018a0b5c22382d10c1635dc3b3849b0e92062c5148baf17620694330890d0cd6187444a80568193249432888bf124e18446588385170e360c1e3870310d22d2c67784271382033c6668cb90afa1f140ff83230922260c0c3801d004609040fd40c783fe0c8c4798983030d02ce48f80b300322abc5e2854b158602c467789e9166a0f1c5a58d8310d21c0c6588bc5155e15745c380a5086a152c561811f0596120462c804308ca1fc423887ad0ba6147c4928927001601cc1c286bf1a8e0acc13383c90c22194421387a5009e031c6368239112632e43b0879313820be4171844705a21dd46bd82f71a9e0d6c3a9818b01921aca067cd4706ca249a064c01d004607ea063c1ff13060b043c786af0e4a1cec4ae40b3923e119421a800b003221a40668925124e1ba447284d5107e041c47b88fd0e061fc4039815f010a260c23d889305821d6401a86af0396164c0988351029222c429e80450f71026e0c5845505ca28a200cc435026a247c43483bb079227a4159400b924e10d400c800b01361f943818136813724a40a3809b076e02e405d839c81371c0c34980dd123e1b3c215400b924e0064492800b0136247a036c9250b8e1bfc3af846100d9026e494827110d216dc47a8844801732c462c8aaf0a9602cc5618bc5003224944938929028e02c46308b87166a0ed421a800b04e20fcc4de870310f6247c434885913fa2e6c2ce809b121a28a435b8cb907920b0467781d30aba029408f82cb0902010c42283e3079e07140e084710f2e174c28f8d831ab6351c32880c70f2605fc4e08cc5145a0ac40d38382813710d400c8929124e24940a383b5123e002c13883f3137a1c0c43d886910b20f2416081d30a462d2c6588aaf0aba2e1c052854b01662b0c08f82cb178a120462c80b10086318442283e3079e07140e084710f2e174c28f8b351b06356c6a38651084e031c3d281910d661adc65c8793091a1ebc1678447052e1dd46bd8a2d19de270200cc70300321f9409b800b003201fc381887b086a026c0e5813b123e0374434869303760f242d2409b8032247c381807b08d90066005870310f600640a8891e80c313cc0304019803232c462c8aaf0aba2e1c23880a5086a152c0598ac3023e0b2c3cb8bc50902174c28f8927124a0ffc005870310f6360c6ad8d4704ce194404d81cb0276247c59a80b108ca0f1c4348c61008633bc5a585a5084e176c3d283c90a5206ec27a80b901761a4c06480ff022e150c06d819f11ce206c25781f303d60d7c225832f0d66063c3e486b706ba0d9a064cc591a8e249c0c886ff0d66191c1c440b591c61ff4381887b0fe21ba4414815b09aa1d1c262875708f211cc03a833705da1ee204dcb9b003232c462c8aaf0aba2e1c23880a50a9602cc561811f05961e5c5e284810ba6147c0058d83123e2cd4058809b078e1674630804306aa24346778b4b14521adc1644019828e249421a8927016a018c1a68018816b2f145cd89250ca209c46588c59155e15745c38471014a152c0598ac3023e0b2c3cb84810ba6147c00587fd0e0621ec6c18d5b1a8e249c48f8b3501620f1c4e388690b3a31840218cef169623f447b88b51166109c3d2804f0136243451486b719721e4c4e08a2d0f6e02d426480cd11c61c0c43d87f10dd21ee43e682130f961cfc43680cf0fd6186448740b5998a333421b409b9a8e32c462c8aaf0aba2e1c23880a50a9602cc561811f05961e5c24085d30a3e249432880b100861e94005891f19de013c493870310d2109c232815910f61ff44e388f711fa0f1c5a58c61166a238c5cd8d831ab6064437f86b30f5e1adc65c8793138228b46bd86d51aee358c6a7835b14321d4c66284491052056c330898b005614f419b82fb0169002e0058453124d002e21a800b123e1c0c03f846d00f604bc06e408d8a8a02d203dc0cd0ffa1c0c43d807f11c6106c2d783c50ef2112c19988fd11ee1ccc39785810b1a00d448b87de801724940058929124e051c06440618d3a13ba005c00b0736247a005c925124e110c3fe870310f62494328800b19623164557855d170e11c4052854b01662b0c08f82cb0f2e2f1424085d30a3e356c35f8d47124e247c59a80b1019a21a402184270f4a01842cd896b169616cc677807b009e052409d814307ee2e6c0428cc518da08e445f8a191382353c2f780c51ac61edc16b8139088e1bfc1e982d1121a0074234860a80f7247c0308cef0e06166c5a58cb118b22abc2ae8b8708e2029421a854b01662b0c08f82cb0f2e2f1424085d30a3e249432880b100861e944938869084e2cd40058d5b1a8e01ec43484650e0621ec493866d0db61c9439980f3098a14f41d0407b847232e43c9848d138228b43db807b10f61ff44b585b310d203342328703020e1fc437488e107ee11140ad889300ea12940ab82b70a7a011437e407b998a28646a780c51ac60b5c09c844707a60b4400e860b0d66063419840458b5e1904022818f09ea1c4c04d81b480c3) (ReplayFast.packedGroup 6 0x11c0058bc512422abc2ae8b4b077a22f4561854b0c4a203411c8c5918c2041c38180bf004e1afc63685bd05ce1eb43ce81410902287c3cf861b173633140f7803700f61844493407b9ab61ff4471887b01ee0adc4928cb10a7a194465c807b0942351c51687b701861f7c6778a191a9e031404587490a9e247c59a8869084e064422a40c38972193c35780c3109206ea045cd5b0fea1fbc677849b0b62182c04583f509d635bc6b88739039e20bc1d340c9817e0204434891e817f02fc2298926817f247c493870310d202fc48f8395001502fe49289df1006284a03dccc50ca21002023c91f00f60e54005402d808e00b2058c4b90cae032a03dc07b124a011c492802d00f5011e00583230cda088413886c5123e01ac34684650b5a21a441a879b0966287436d402d864619b4490810707860884138800b063e00b417e8309123e01ac41a84b3124e22dc1c683f1010a0ecc1f5845d081a037c445804681371a344628771040e0cda03dc07b123e21a404040998c6a249a040c703142901ee48f8869124a249c4ef88030e06217443d4069833a0cda030c33709721592016c35706b2260c1e5400b923e00b44948147124e00b449483f300160cfc20883e4803721a4159400b805a24a4493801b0b6e0fcc04d8069003600b44948927001621ec1f9890111f613cc34e807b04fa190c20a865d137a026403081b10cf2057427f80810fee16342c388a30d1e055c40f8501104e20ac2678546813713cc34e80cd0c4e09f43878466813324a41f983df069e0d3428b4069805a249c005801b036209ca00dc927086a00b400584531b0624a45e28d5b07e6351c557855d170e029467780991586152c08f827d087e0b34206820f05960f041a7834d18da12044c18371076e13fc0e081c505520b0c18e80b10d7e3364662801b10761e7c0bf80f5195e01a404d40998a0a24a2034c27f07fe07c4183867300d20aac1524097852a1e84022407b89e61a142b740459a8e171c202836e807303640a186fa805b247c4348703005a002c21a8927007228540668219020e049c3fe807b00fe0d1429d4039923e21a4381802d00162854493892503e20c1c01c825b12a60112016c54b001610d44938aaf123e2cd4016880312062f1404b8cc50132360c1e38b4b017e21a4159807f0836112a05fc32b0aba2e1c05282b5059612041e08cef171e249c4928cb107fe07c418389f10ca20d8401c81c70afe31b41b886991586147c07784910f42068c0d988bf19722704666809b01670de41c280ce81370d341a789831011026648180cd0e06200c2328851107e0e8c1a38349067a08fc4c1825b0582249435781cb00fe16bc471841b04be0adc199858d01a20204322808d094a172c2938198812f247c43480cd0e06200c4938099012e02fc159877d0fe2200c41f833d047e0a0c1a588290cd2204440987988133200c492809903e20c1c10d80390fe6085c1a9887b11c201d40ad809a813324941ff830704ce08cc15682fc805b002c21a8927120600b403984c30132260c478843d127a13fc11781c1038a0c74192837d12ce08ec116852c805b00b4662891f124e10d4005886913d21c0c4818bc50a962abc00c887b158602cc03f807b0566106c22540b38aba2e1c0528b35056a0b2c24083c1016217846ad8cef123e351c493892519620ffc18389f10ca2068c28f83610afe31b417788bf0d32013c4e08a2d0f6e01146c183c7169612440d98a1919721074666849b06f21d2412488a717360adc059407b8fca21a438184650432041c2b981f303d208ec396852d00f60b144c140b3833606aa022c92504ce0c1c49383ff0432259412d80e501b2094c4c1402d923e249c21a800b13d200b40228097016502fe20d844a8167249c48182b900e621a44f484c301320cbc19d844b0565026649380730986260c10d81050a5a0b04181830d047608f40e981c90f69011621a800b124e27a40168073124a0ffc0f883070072085c022402d923e21a4066870308ca21ec37488e102b600b4470815b0dd221ec3f88703075e0864127801f02e2055c38e819301320112016c2b30b6601d404d87e5012e1e64218802d0b321514523409b924a0ffc49286e90fe208cc4f882e10dfa055a04cc77d0f3101164928233055a039200cc1350e0621ec247400b924e002c2bd80190736247a00cc92700160064022891f0c221c0c215846d019a1b3c06e86910d1616bc2b58098808b02cc0228cc519622abc2ae8b8708e231645e287ad014a2cd415a82cb0902174c28f89250ca21e84493800b0c22247c00c843500e6152c1c28d47026a041c434815f0e062b0c4c1842701620b0402181cb117e2e6c246859d124a194465886bf18b2166c5a58cef010a270463682391432353c17f81390ece126c04d87488167247c00c870310d22852022c019123e011438188691429011621a813511ca135448f800b003203344938703020e21a43f88465124a01cc308815f010a260c374887b112612943fe82c110be1d6435781cb0b660d4403a83f704da14f44e887b9008a07d202bc0bf05390066493800b0c22247c23280190fca21a438188c310e214ac33888fd11ee27a406680dd0d1615c420d80350b5e0ccc28d82090f221e544ff853d112100660598cc519622abc2ae8b8708e231645e287ad014a)))) (q (q (ReplayFast.packedGroup 6 0x16b41f085ff0b76009c30d80490ca612144d181dd123e1a3430a88830e0611fc03d86a707a20a2c3a8403d8006249c01e891f004224a4004887d00b21c0a01ec003004200f4133891f1252139c34683230b5a185402282210cda0bf402182c6808b247c49484e7087224a2021c633008d00f648f892500061a34010892909ce1854420892911a61f9425f861b11c61dcc0a5868d08ca11b43e880b100d100b648f8395124a1a340848a530059000e00180211252186c1f3806b123e1c0c492892911ca061426a87f1019a01ec03a86e307b2099c3dc870d08060b840bb80c8805b04240828101008e260c253878e800700844948027198a2f1462c8aaf0aba24845a583bd0b7a0b9c3d68d4719de249c045891f166a1a342328003031222f427a80bb0172154456180cb124a32c42a5814d0ca204b424085d30a3e1e84027804304961c0c45f89c110f600b40ca82391432353c17f80c500ba099c4908189017602e43798107039625ec20c804d085208dc0af803d09ee035c022405d9ab6358c3db82d7088e0b443058d771ade35c439c85c7105e076c252400380061c0c045891f0d1a2cd44908cef124e2f141ca892500ba2b0c0e680bf0212294c023405d872a24943288cc518b22abc2ae8b4b077a16f417387ad0d7e31b43ce8cb10a3e1e842a587031b060084312812d0902092c45f89c110f6006c29484f5005a065411c8cb9013d011619a84dd00fa06fa021c92504ce1bcc490810703960f0c336821f003e20d407380d501ae01c4090836906d628aa016c68d01960ba42ee80c3100d000e6c1808b123e21a449080971586000c084801a8007249c48f8395124a00b46ad8cb1178a3164557855d12422d2c1de85bd05ce1eb42a58625025a12042e9851f04ce0c8c34681cb004228340dd84f50196000c031801d004601540c881f909ba01f40c18417081605ac0b48093136d000e48f8395124a194466287a1196211943468d4719de316463080430bb622fc1b68d6f1ae2017412c8002805b24840e580ed079a00b43b68343020204840fe40038196331467780830ca2099c022800308c2151446284dd0a2a1fac44c408b92420084494861b01361c0c48f868d08ca21a40598107019a02d4471887b0116131436388070dca1514482820b016d02ce557891f01362f1449083bd19de249c0108d8301660744084801a816f12cc28a40b38d7e3164557855d0b7a0b9c3d681410902174c6368a1f0f3e3314561854b072a18944928cb1101a1944021823903de22fc65c89c1013f3334059409b9242249c01089290646247c035809700e60e546c18925044219b413380850d8a20d41a484b3003e287405a809a812f247c34680b708b21c0c0e8878f0212294c0234073966a247c1918bc518b22abc2ae8b4b077a16f417387ad028212042e98b9b198a351c67789291586152c1ca82bf124a32c4406865104ce147c0218c610f4222fc05a8097017201cc6ad837906da33346b78d7119720e3c3e2883102f901ce4908073018d025e48f8395124a21a4232868d0e9a22243c780470e4a0b1c4d880610b7212cc482819704ee18f43b94083924a32bc25f87e5108e025a016c1ff1306099c1918205018e00b44444063978a2cd40ca405f8972150c446402b8b1e221c2fb402183c6249c01585e50041011e48f88690d1a0ec403040378896006a016c05f01060a44244402b808e00dc01088af082a09f448f89270056247c1ca800a8057249403187bf069a260c294801a8043011c01b800b11660d04010891f072a2494016802900f50086023800b016a00dc48f800b008e22bc45988fd114e22d404f86a70d2e2484010808b0212006a010c91f072a24941a0892700d6287413e84650d1a0084015409f923e002c023806b087200dc48f800b072a2494023868d11660d04493806b143a09f4232892100420342015c34110d21194013833700c20aec36587e1089600ac212809e8043000c2a280cf0fd60082067c91f00d611943f4875e8043008427a80ce80431e3c01040d1801600dc02388b5114e152403588b30682287445783370d9601ea067c27d07e2067c473807103d60c5c4a140cb8972102204cc1d30dcd011e0238433124d011e48f8407008e0a1c4934047923e002c1ca892510d21c0c1388047124e0fc41da89df07ba115c40188f511d60f240ad845b08e601843f582a680c3119434686db00c1011e677891f00160e546588bc518b22abc2ae8b35056a16f417387ad1586053409684810ba6147c4928d83198a0264328880d0f42010c45f89c10942011c11c8a19070103264d8845d1069011e138891f0016249c1da83f10f1e1c0c4d88163076a1e3c1ee8223106a01c422e82af09f100de0f1800b006e011c48f8553124e0e544c48924817f1fac0e34047817e002c30d8037008e03243538029126e0ee44438423004e1c0c3fe82dd0b12167a064c883124e16fc06481ad0dda0ee451740c987e612da01bc0bf001600dc064892702a624941ca891e81930204434891e81871d64262853d0c0102d630d88e30232168a01bc0bf008e002c04e89210192041c05f800b0c3600dc05a800b017e032401b80c3030a256c30b884b09e1030e492845f124d02d604580b4813b03ec381861b11c621ec04e408b8a86030a03dc91f00d6097201bc0c9124e) (q (ReplayFast.packedGroup 6 0x184c306806100ea0b0403e802503220164318808280ef2494037830b0a32099c26e88a105420c7414f807707f60ff44ac888b0c59020e434801b0b92187203ec69906aa01ee48f88690e0601ea03ac003007201ac4f4891f0212006a035c021125100e601c8021125100e6001890300710166264866713d900e60838b5d16b604cc02a860d00c2002c00180590072003c00880ab014e0b040a3811503a624a4115847d106e23dc47e822700ea2494035852d07261f9c30e40758152002a01cc927020e020c08380390016000c243807500b2247c03081a910d2213c3b78963124a01f2041c433001601cc001407d80f60d5403e81e70d3101f61aa8699087a07da03dc91f16ba2d6c30484c508ca21c203ac00b0386041c05781b68073002c5ad81430072044c4ab40598016004c02c40739206276a030c00b00c201cc010892880e7002c0018903131e248437a891e80db041432689208007000c49086f5123d000e001892680d714b40aa82148007000c00c806b004224a405788e300e101ae011801d04862492001c021125201b400180af11c601c4036800300d6249a038c9290ffa157c09e852e80db275c005406b803a2494011806f0a1d01660068015090d008648f827d004201ac0a385b7124e0fcc4de801a804309f4010891f00d6002c29a892110fa1c0c02c40218016249c29a89210042247c381839880d701ac48f840680d7002c4938345123e14d413e86c1004101a649488e308d5018e09d81bc80c302bc187856680bf24940f580bc808b02bc01381c3124a01bc18582670a3224c402b852d0556011202bc14302dd0106115810b0081013617582e70cb62e1c05240298fde03a2013c20d123e101a010c84d1251007e2a683be80170134490800b03c6000c00c8927075e041c10c801f03e20ffc014825b04aa099c18380e5004e255401080bb064a0c740b68a4f0de60254508401f803e24a43fe800b0c36238c49288d30836121448f878300d50136005804d0032000c10c8267060e009c0348057124e0ebc379823502da138a02bc395123d0136005801f1252247c2ad8925019a01b2014c00300320864013825b0176006400181f10de615ca00fc019003e114c493401f80c6240c001801900520134181849f04fa051c05c80bb085e0fb402f83c3020e007c04c805680bf00a403189210032247c44d883f10a2017c005800313e2249425f868d00c100a6014801908a6249a014c0190052018c459891f00160d04035c0cd02e5018e0f1801900c6000c10c807104b6009c07280bb063a10bc0358019020e000c12a81471322293c20740718032018c492807100e60d1449340738032041c001821900d609f40a3844f0652293c1ef840d07de28ea038c7fd01ee002a035c003003208641d5838a80c7247c203405d8efa133436e401980160062026c27d00b900660f1800300c627c443d8267060e1c0c48f868d10d20e54203804d12520f6c30d85a5124e0f241ff8019046a05a40dd83b70d5e072c27a84e102510136001806313e2247c06683950e0621ec133830700d2249c1f8810300e220d438e86c70dd61b940268173083e0cec1a0806b1166080a036c92911a625143b9406b90f609ac4de89c680d3086c4e24063923e0e5449240618646000c108892504fa019402e86c50fd612a4288405f8b0a26b421d405d8422038202bca4f0a3901266bb8048809b004400a85d6809335f430540479af60b5a021cd4f0ecd00b648183ba804f02e418a402182ce059414d401982ce059414c400383c6000c0a38003027624a4005801911a6008403f87fd0ee61e1401b891e804300b400580190006052449488d30ffa1dcc07b883710a2238c04e84f1073e25142c6891880330064001813b125200b4381800b004e1fc4001814911ca135443d8893025605d43ae86230972150c27686970d5a0f5200cc91f000604ec00c8929005a002c0108042803324844948019166a2abc5a589250ca233140168cb1178a157415a85bd01d6120412588bf0d7e31b462c8b9b0016196c17587ad0f3a147c3d08ac3029a33bc40689c10472128450c89271a8e353c17f80c5005a1c0c434892504ce2f14005800302ce0594213805705b60b8434c84550a9e011c3b3804900da132402f404986360dfa016c00b005a0e5448f402d83c6000c0a38003027600b4024800b123e24a40358438805b000c09d804d00c6002c49488e5124201ac4938003030a135450e805d124a002c001802d035e09bc3c7404d80c6002c49488e5123e21a4346846500d6000c0a48185106a28743f480b500c201340cb82310c7a2352031c049124e018c4928003065a088c10e88f080c7360c039800a80bb1fac492816702c2059402e8149035227b43c7863b04ea235202ec62d04de180a026c86900161a3423285650966038a024c9250006249c0a18084808f33140c040038006078a022c6730edd000e001800a807b0c8c4a540218c361c0c44189e9004e16fc21186a7085a00841a084cf0b0622a432583d10d8e26943f7865310c20e1c149848b08c2181404640218c3616fc2168341099e22a43224003800600843fe89288007000c48f85ad007a1c0c346861501a601ac441847f072a011c49287eb04ce075c06584f50b3211442e840439252247c0d088fd08ca1c0c4348159050a) (ReplayFast.packedGroup 6 0x249c0228067000211fc4908107000a11e44eb80af010a007403e827b068e1c0c003807f00ea008c01484cf120e01aa000c9270016000c0068921020e02bc0008061095600e4022400180160034490810700062494007800b124e24940068921020e00144eb8067015e021400e807d002a000400b827b04520d1c395852d10d21fdc3f5870305a616542e28007120e01042678052801f00e4255400d8b5a163c005800d015e021403e8887080e00ac08385f90bfa001423a870303ad003600e8073001608840578003002600f2002c00b029201544ed400381160224001808f001602bc115832301220014005810f09061d1439d803b0066247c113886910e1001600680110102043c19c8067010a01f43de804b1372089c48f803f10d21c0c02f887108621cdc2ca4003801608ac08780af0a5a000c24180c10065000e005800d0022020404580310016043c115800d0022020404589d70d7e02bc29687eb001e02a46578c5919de31b40448067010a009c5c38ac306e602945cd804d0006007c0028079124e351c34f891f0f2e1e74343804f0c7200dc5e283910902092c45f89c105f2010c02d806f03da024a021cb4b0c5e221450d8265199a0d6c1bb80470092010c24d8749166a05e42a74031845602bc29687eb13ae003c054808900ce021403e8921110600c448f801d011a165426481e10fea1fbc4d1871b0cbe199c02b893500da1ffa049c11d0b1e00cc11387030ce22772047c407123d0236490808500fa247c434888300621c0c2e2408b80160044115800f01522492044c00b04560044007808701522492043c00b01fa03e407d891f13ae0a3a035c86900d5019e0438067004a2482043c067005a002c03381c30112042448f887b004101ae262846510e1019e043806b021a002c051832704ae10f4045872b11e2019a045c71f001501ae00580a304ae01ac043800b007212aa043c06b001600340088081021e070c48f8039026a18b449086af10fa163c02d85310af100fe1158869007e1d8438188708103002c0a48055010501ae005892501462082009c00b0026005c0a18082803b01ac00e801880d700740058045124d01860058011002e08a44b1404180fe01040304021804201aa03bc02100ed01fe0108636808300840204075804201d200ec0210039008e010802280fb008403f405d8042017203dc021027901ce010811080e3008403d406f804201c2036c0210fa501a6010806c80cb008403240618042157a02fc0210d5624a202dc02100c1016601084d680af008402d4055804214ca028c02100b100d60108054805b0064010813c804b00942d6891e804b008443e891f00d5006600c8021123e21a403e40198042247c02b80190c6e02bc0a2802505821abc016808700fe052448f892508ca21a449383ff00de0c2c0e1805900aa017c14080510536216c09181f30fee104c1c38759006a077c28180a080bf18dc0438149003202bc48f846500be00b416086af00d2247c492801908ca21a418589270e060acc372826708960a3426785090e7d01a648f8869124e24941ff801900de0c2c38182b304ce0a642d9828d00e6141c0404057924201a2012c0190386249c492806f00ae04140128958810f263c00c40818b320f5c12e404781020084023405d80fe017202bc02700ad01ae381886900d50216353889d09f501d603f8074810302042234083929a276a03ac0750489009e013800a81030084168401d803a24a203fc8e31251017602e892880fb0204494402d805a24a203dc41b125101de03f892880eb1d3c49440738e1a24a2038c937125101b646b892880d716944944069878e24a2032c57712510186043892880bf27a4494405b919e24a202cc8f71251015647e89288083202c4944039804204f201bc021027900a626480290c9500c64908583049900a61128246804b129c02f4023936624a200fc0ad0081007600e87850f061ff401b891e803b00740058281095a1c0c05781c300461eac4718441020e13ec00f852f0d7a1fdc29687e70d9a01943c28783123e21a40128479128a10b410484e513fd009616980af03861eac08384fb104a238c29787e70b2a17cc26c80710b0e23dc1f440238f0a1e0c49082dd08c5007e03288e30c56240c3fe855e803b0e941158229001612ac00e880b128a09a448f401d845608a4478800b095601944f0807300d1000e00189210dea247a001c00b0006008c0108929001602bc00e802516b62d7448f86130c1204cc02a860d00c2000c190867509f6263c0a2806d11e2016c04788f705ea0bcc3f38311060a1fdc192807b1266045c1c9801f12120e9a011c023029219e44c74023804224a400580af003a00945ad8b5d123e184c03081c30006008c036896d120623dc47e893d028a16ac36f805b011e0bd417988e30fce1fdc189807a8047002c0018023015e0b04010892911c600745ad8b5d123e184c306806111ee23f403d80590a9a24d431885710051008e01089291206000a00ec925004a002c0e18003004202bc4948903127a05140a1801d001601b40188962803b0b04492800b061602bc03780550046007428c826709ba0c7414f83fb07fa222a012c0550016070c0018023003a01ac48180af028a01dc035800b000600e4481898f11c6052405788fd11ee27a45ad8b5d123e))) (q (ReplayFast.packedGroup 3 0x1884078881512d5002600380251241001e000800b027602bc49c4005924e0014000800b000e00042da800a800f00b409d80af12710016000892100120092001c001001604ec1b180828003247c0008003000201c400c4003800616e443d80208007000402c8019003601dc2254001801602bc000814900aa24e4203891e8003002c0008cc50fe2249c022800b0002331400180050d9a11cc26940058016000466280af010a01a426a801d00fa0a243dc86e88007002c0008cc509aa02bc042827b04ce09fc040892500d21fc40018267010e2492001c6e900b9000648f800b0006000423f8921020e249c022800f0016) (q (ReplayFast.packedGroup 2 0x4ec05781c306c6001c49080090026276c0dc83c9123e1dbc40b86af08fe1af43fb800d0002002c16a89d7015e070c09d81b90d5e276c40b836300261dbc48f8003021e0f2449386f300161af43fb892108fe1ffc492852d0fce220c38182d300a200d42b482630be6282c377802f03ca07cc032400d910e) (ReplayFast.packedGroup 1 0x1807b0001000e0058019008a249a000c00b0002000c05781c3123e018c43d8020800700040058003027602bc4ed80610841000e000800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400a00000800000a000000004000000088000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400a00000800000a000000004000000088000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400a00000800000a000000004000000088000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 91, 122, 157, 159, 183, 205, 207, 218, 228, 231, 235] 0x8900400a00000800000a000000004000000088000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x111197) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8569236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x19a32c6284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c145) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x10d18f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122894)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842c821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1181df)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1101a1) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22e454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x123896)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043e861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x10a163) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434851) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466891)) (.fork (leaf 0xf61bc3584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a452889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10f1d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x72064)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbf57723a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb6565234)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1b23542c855)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x1c61cc35863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11218f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61b43584b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5d03a)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11d80a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b63346588b)) (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f88e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea394718c5)) (.fork (leaf 0x19623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb5563234)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e821) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1141df)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe618c29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x107169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11b806)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1161ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc71873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de39c718a7)) (.fork (leaf 0x10f18d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10c17b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12222408809)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f80e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21a433829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c434831) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11718f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639471863)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd259d338)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x104169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xced96242)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7e881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334628c3)) (.fork (leaf 0x10aa13) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb9d6c236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239464869)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3184b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d88a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb5d64234)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x116a2b)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15229c52889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122814)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc70881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x10d197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124818)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x225439f86250b9d0f9e2208af508850f96449820a87bb0c5c579831287b32a2c497862b0c95023604685e3152d0f3e548818709260a321bec2db06f90f2651f877c878f061c21d43b5943e282a11fc23f15d208ea1d9c395072208321d8c39309de0e121d7c1d315210eb65298a1913aa29aa1d4ca1116b628321d1ca950a42081c11b439f8c9e2a2a1cdc93d12822aa21ccc8dd11c2083a1bfc65315150df616b81f686f704ec09e820c86ef21d443c820a86930d2c1a481f686cf13943ac4365810e042a19ec33f067a07da18ec31d064208321aecf271e6d0a461488d8686b70a446c243598522360a1a8c2911b010d3e1488d7e84b3096464e434d84b2326a19dc25919310ca612c8c96863f096464a426184c2323a185c26119190c261308c8a8607098464442ff84c2321a134c26918e10bee1348c6e85ef09a463642f584d231aa179c26918d10bbe0058c6085a30a1460442cf850a301a165c28518090b261428c02858f09945f3427d84fa2f5a162c27d17a909fe13f8bc8851309fc5e3425d97720a2412e8baa85870a245d342c19512167a15fca890b390af6544859a85772a142c8416f950605ba15cca8d01460a9e1fe812c854318e452f87c4853f0d140fb429d89220ad4187413182622a32149cd99056e366a148cd7b000235f2147c78b0f1a1e3c3c8820f10d221b4554428d83a22a42143c08701010a065ef8be104d71784549426998ca08746334261990632140c4ca9103122a6a12dcc7315ba31d212ccc910442324a06ac62d01aa2a5212acc51189e308c56c8c24823330e408c8c3a8017002c6258c391876095c0058283050a312c12a8bf91812306c005828504ca312c12a8c4d186230cc6118c25182e301c1468bf684af303456b8c0e84ab30ec61c8bef15962fc2005c28f04b20a14605828317fa0a045f6827d17ba09ac12b825b04c209a412a800b1e6a3ccc5b6400b80162dea12ac255171109a61348b9284c309845d0425b84b62ec212bc257178109ae1358bce84b30a14141826504fa09fc60f8c21181a303c6048bf917f62fbc5f88be917ae2f24143825d04b22ea45d58ba51732046c5cb428797722ecc5da811f050d0a3e142828304ca30d461b8c23184a0a2c60d8c0917f60a365f38bdf158e2f82145cc25184630345698c0e85130a245ca8215172d0a2612c8b98850f198c546428597fe087c600428384ca0a045f5426585060a14132825d04b22eec5de8bb517522eac5d28b99020e2e5a142c27f17950a0e13e8bd885030a0413f826b17990a0613e8bda84ff2f0c0018bc484fb2f4410c8bd284d7095c1328bbe84af096c12b8bae84b7098412d8b9e84c309a41308b9084d309a41358f331e622daa135c00b16f109a612a8b8684cb095c12e8bac84af096c12b8b9c84b7098412d8b8e84c309841328f311e5e2da2132c00b16ed098612a8b8484bb095c12c8b9a84af096c12b8b8c84b7096c12e8f2f1e5a2d9a12ec00b16e9096e12a8b8284b3095c5c5825904b63cac7948b6284b7002c5b8425984aa2dfa12bc25704b23cb47958b6484b3002c5b94257970209565438b7c80172a0c5b7400980122c54005424d80122c4c005424980122c44005422780122c3c005422380122c1c005400780122bb40054005800a2ae40034221800a2adc003421f800a2ad40034003800a2acc003400180022ac4001421d80022abc001421980022ab4001421580022aac001420f95122a14552420d950e2a0c551420b950a2a2455041f795062a1c54f41cb94ee002a0e3ca4f001506e64aa800a836f254c00541b5905e001a0d4c82d000d0696415800683471fec00141a18de2001a0cfc6ef000d0676376800683371bac00341998dd2001a0cbc6e7000d0656372800683271b8c00341918d7e000a0c7c6bd0005063635c800283171ad400141858d66000a0bdc60f000d05e6306800682eb182c00341718c0a001a0b6c5cd000505ae2e2800282cf16fc00341658b7a001a0b1c5b9000d05862db800682bf16d4003415d8b66001a0a6c5b1000d052e2d78006829316b4003412b8ae6000a092c5710005048e2b78002823b15b4001411b8ad6000a083c5690005041600385650009040e0038563000904060018559000103f60018557000103ee0018555000103e60018553000103de0018551000103ce29e800881e314dc00440ed8a6a0022075c50b001103a6254800881c7128c00440e1881a002206ec2cb0009036e164800481630b1c00240af85860012056c2c1000902ae15e800481530aec00240a78572001204bc28b0001024e144800081230a1c000408f834a0012044c1a1000901fe0ce800480fb066c002407b832e001203cc195000901de0b1800080eb02c40024073815e0012037c0ad000901b6055800480d702a40024069814e0012033c07f0001019603e800080c701ec000406180f2000202fc077000101760398000809701bc002404780da0012022c06b0009010e034800480830194002402f80c60012016c061000900ae02f8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a2a086c10d151504460888a8a8063085401841d583aa2a42166c005059910f621e8a9a888b111454d444388862a6a220c4411535089e11384ac838b071454741bf837e2a3a038c00300e107060e08a8e8387070c54745c7843a1b022e2c9811531170e3838a8e8b831c3c54745bf8e122a3a2dec983153116ee1268a6a8b731f0454a45b78eb22a4a2dac979153104be0978a8c825b04b4546423d847a2a5211fc23f152916ce33e8a8c8b6308642e745af8d022a322d6c6771519169e33f8a8c8b4b1f0c54a458f8cf62a322a2c7bd1529113e3dc8a94801300242a244498892113c55345798f1a102217bcb4f10b509fe54c89cf0a0e137201fc03f0b1e2a3a12bc2f704ae316462d8c51189e09542bc825718b209546278c5118b61a345468c3b187e30a413f8c0d01aa303a2bcca8b02862a3461c8c3f185209fc165cc0d0c7a303a12bc579059630ec61c8257059630e42d385790b4a09fc6158c11059214f414082c5051215641618ba3157a2e922d3c2cb187215e45458c251852169413f4257984630a412b827e8b4b303405e8c0e8b432a543e984cc8b3f0e1c1d98393071e07b40f78aa6837b06f4547459d85be0b940fb40d19536140454d818704d1033606880cd03ed166e5488181051916664898b4f12310fae1f58a988b2f002428e8544826704cc546459188ea2bf423945598ab22eda165c2cb188515362a68efa8af7153477c457985963112140c28117c514f629e8bf28aef2a4c3c7875c864737ac1918dec8aeb348c3c98d248ae738ec4718e3c880709c42018675025d15c64a18a8c8adf24bc25f8915106a082a2b6c85f10ba273c2c68a8f007e2a2a2b5c2e705c224522b4cd6104e2357a2b3cd311a462bac6924565814a02843be45638c721ee22b0c2b50889157e20c855d89260bba0ebc1d71521156e13887e515222a3424e805905190f260c18a9085df11d457c846c859f17e41e442c7893211e213cc58310ad09c613882c704f22a42163c7eb151909c654a82710fde2a32145ca95048e129211cca95048e08e4142c209040e07da141c5f90ced09a624e850c84cb08542bd426195261d8459a875c84b71b243ac425990fe21ec1054137951a04c4564813682330e4c1c78aa6822f37ac1978dec81bf245c5a989128017096c2ad825904c209f46408269059e0b1c005826505060a146308c4f18c630341458117181e30346288c4f17be2f8406f86451515045e5f38bfb0232303c6068c51189e2fbc5f881170cae2a3208ccc0917ee301c60e8c310232311a163c2c7182e0bbc12a8c2c859f0bbc12a82cf186231240058c628ab7327c654425b997a32ec2ad8cab04b632b22adc27d18fa0c2c1a682fb993e329a13ec2fb0ab60b2c624827d059e30ca2adcc5f0596310c61c8c3b18ba314456d8c4e859709f46178c2d051609fe12e8c1284fb09741638c1884bb0b2c2ad855d04fa09fc2ac825c8abb0a045f2455b8a7a2fd22acca91176a016c5d945579ada001c6b745559b4e00146d445539b6a0b9c6db45519cd20ffc735454f95323b344e88eca8a9b2a6477b85071de9152e78b824d1e310b4678f80091e410b3e1638c1d05a214f41418bf8858f0b3c2a58281058d152e29e8bf685032f7c5498be1050202345454549952628742a3c6d10eb1150e54884930a7e0ecc2a0c17f03ba075a29fca9103c201341d7453d97de02945f841d3989e314435486a3041d074641a892f0b02215a03dca9103a201ec0e9453b943a1ca45084539855e0b7c14a453795261b445498a1d0fb61d7a29ac5d90ec514be3af8a928a531b443af45239d5e113475845198eae2a4a288c09b04190a7e1a0829e8a1b0ad421d450b8e162a3a284c055061d116654c8005138e1162283ca2915251416343820e89ff194454544fb817e030c0fb44f9884610840fb44f388fa120455344ef87fe0c62275c86710e2083a273ca971022249c43e8a1b09c905c6546867b02e219da272c8ad152d13764bd8a9889b723b4479820e89b3246c597891c89af11d457d846e89ab2a54136823e887f1114570843e89a704dc107800506f511a652f88950c7e244a054ca9108d21264214830f03a202a4267c07b04190f9644a83e4899b2a5437a87410f751306419820a897f224c41989148977189444a891489732a543f2873b0f7d12de54d849108e510ce3e987ba804f2b7c0ea40259522009c0128433008611a2259ccd919dd04d609a8a8c8867009c0218025086512c620a84af892211b2255c8b5152d12a620a84a7892611b2219ca9115e210ca206ca2f0819129611c8a9489472a440ec8ae1075d128637a86c70d81125676f82271dc112365728238891338ec1cb8e3c814b02942fd8a8c890f383c71244859cea088c73b44679e02119a23bca950c56297c3df446989320c4a213c4271e15119e2138f0888bb187c3264447834a06d442a4439902a2a620cbca8f0e16065c384419f833e2a3a21bc6190b9d067e0cf819b0e0d10ce24c8314885f18ac52f891888532a4424c83ae884f3c141248f06881f103c54644118f7a2d143e1440f8cee2ca433c41c788121df40e3840d94722aa2203c4071515102e312864a83b3076454844098f0e2d0c3bf44078c962ca432443f795161f4c1ec43f1939e2a621f5c811143625ea11dc23b152908de11b8a9487d3) (ReplayFast.packedGroup 6 0x20440b1c85702c6217a373c5870d0e13fa372ca971022289c27246e38b16273c42b45f58bea16c2370ca8b126a162c54585df0fae176a36fc49908d909fe54c88110da209fa36eca970bba0eb2109c16502c6173a0bcc5b702f214ba108ca8b0d0a17641cf40c58422084c14640c1818203140fb46db8f961b6635c87c48daf098c0eb46d38d9e27242da46c389ea140c50446c188760e040c480a508111afe052809f0b5905660ad8159154d1af62278b390b991aee2548a908d731bdc37a820a8d6f160c13246b58306104a359ca970bae289c1d646958c722a2c3e686850bb224bc1cf40cd819a1a521d6ca9710220eb2358ca990b7a171440686cf041d06962e281a509b9178e36785ea83db201c2f141e783ce07b41d946af8836105454c8a1d14151ab61358a8a8d5709c413385cc804f2a4401383ae84eb0b64062869084c7098c13a8aa68d530a6414a46a7806603140184203840a080c0fb46a583ba07841d946a3848e094c2e646a1883e10740fb469f83ba0784106469781a61a561fa83cc887f10fc54d45078a0e2a62348c03500611a3e31885b087c70f8c49b8a968d070ba417581f68d03259c4b4820a8cff391472384891c5e384c70e43ad952e249c272424d925a09343ec83ac821b2a2c0898ac5021919f654581510116043a33dce8f1d410d467428e6106a118b671f8e4e8c2f386471846159c3238aa309cdf11c0d18466e38dda8aaf371c6f045538aae154a307cd291a7d18366948d448c17153c68945ab99fe344a2b4ccff1a310cf619e8cee85e70bcc66545559962332a1a7c2f319890c0e6588cc4858b0b142b48df2858b0a4c2aa8ddc85270a4c1628303069e3642149c2931b910b162d482c50c2e355a2d4c5a90c2a35022d4c5a30c2634aa2d1c54f0c2234522a7c54f0c1e34022a7c33d0c1a33c219ec31f0c16336a18fc2f3063e331a143c21900260cf414342f385fe0bcc659454d87fe2522040c219017e021c0ff8080886f22442e982190e6a17d421b44a1843a25a43a084a08a971fc42d54531929e16a213dca670b4505de13d817688b714c422d425d84ba18b2144c25d187e0a242a78c5685ff097417f854b1881125624a854c8c37125430d45598ab2186a33ccead1d7919de7558ebc8cdf3ab475d466d9d563aea334ce8b1d35199e7458e988ccb39641ad46639c72392a330ce371c95197e71c8e488caf38dc72446539c1e389a328cde71bf9193e6f48dfe8c9b0cec6e942919a960a42325cd4d052119266908d348c8f347c69a46459a4234da005c00b19cd18be0058ce48c5b30fc17f425d8c5a097460a462d982230aa168cf0f05a10d3678682d086173c3c78942fb9e1a3c4a12bc257199d0b0e12b8ccc8017095c0058cd084fb0b0c65a42578c5a0bec1a6830b04ae09f463f462d858632e2311c2c3196d0b4678882d0884f3c0c213454d9de6153230dcef10a9915ee777857a8c333bb42bd44959d9212522accec70929154676185588a7b3b0429e435b9cce0d6a1acce6506b1121673184850aa239ba242c4851cf515a66ec85558526371219dcd9706750ca66ca83288613364c18445539b1e0c0a149c34f0aa615546c682931b3915562aa8daa8aa7154c6dc42919aba0a4217acd5b05e90b266ac82c88aaf3554162434f8c2e0d3c2ab8d530ad2358a2abc5571ae1185e69e86159a4e184e688861199fa183e676860d99ae182e661831f85e632ba17fcc5505110bce2a7860b063e0bfc63b8c5305e5182e64f8ca08a9f30f42a5cc11184d0a065d2828086bb2e8c14042d186ba0b442a58f1c85a30b44792435d86ba153c2a58f1a8a9f0b447914495892a3b742a78ed2892b125477345598ab23b6c2a78ed08ab31254772453d8a7a3b642a78ece8a7b1254771435b86b61544739435b890a39fa1acc3590aa239c21acc4851cf90d461a885511cd90d462428e7886770cec1a882931b490d462aa8db28677154c6e0432986520cec1498da2867715546d843298aa636fa184c30906520a4c6d043298aaa36ba184c5531b790c0e18183090526367a184c5551b590c0e2a98dba85230a4418185691ad50c0e2ab8d7885eb0d6c17a85691ad10bd62ab8d7685930d6416485691acd0b262ab8d74858b0d4416285691ac90b162ab8d7285870b0c19d825718f60c22161cc9f19490a26144832906060bd463c4289993e328a140c2c90a7a0a04162828905861562304c6d31525106e20d8a9a89373b5424d8ed68be325a436487330b8d134e2fc8a8d014a17c42694169843a06040b44561953613d42b04539800214e204ec219016a02740404563952a297c2b146078432021c19b80808c0b086421b43e984320fa2223ca1d12ce282a17bc1a5036a0bdc2234603870e2bd41c4407380e601a41c2460180d601d41c245ff87162b241c245fd922a2cb448e45fb95261d84590875e8823104454a40b3843e02ca21dc43b153517be3ae8a928bd71d6c54945e78ec22a4a2f2c0070fed0dae1b58a968bc700043fe45e192fa2a62124c24914a1043e0878a8a8bb7192c54545d58c922a2a2e7c64d151517363df8a948b971eec54a45c991662a5a14ac0010529104e10e816886d30da454b436d86da2a5a1b7c36f152d0dce1b98a968447088c209437186e22a5a256c219010104260848a8a8227044c545410b8216))) (q (ReplayFast.packedGroup 6 0x230e4988914916322c454c48bd951a028c1c348bb9522228645088b99522014424c8313009610a2356c7cd0bbe176a046c08d0d5922b65478483115922d63f78003041922ce3e586b90b9522c62f08b330b7922be00183a1041922b601e81bc898f131c25e87f31536060c54848ab830610ea453ca1d142907b64b381ec914b2a440ea8abf03ad228e315892f1229228602c80a883db20cc0f647bd952a09c439d86bc8e872a6410586810f79190e31586430e86044a44fc04f061d220e4418a92913709cc1464899862a0c642778ac10b32225e31c8a8c87ef2a2c2c583f68e8718ac31c87431515224601681d6911f18240e047d18f961f440df488d88ee09c41d748838e621522035c13100d604b2304c609153121e632083e4817b02f431e8a8c8353217c0b181a9041d17d631985f490eb2a3409d8099026521b619880c707e61efa282c6850a0921a60de807f037d169e546858f1646169a433c13f02822a9a354c33305661aa206ec0dd0419214e5478a990da2274c2df48518a561484505484f84aa0bfc3e18c3886d32a5c1b48aff06d51c36548817f03ba0752332c221041d188e2dc8b2f0b49126e34081ec86bb126c7548679104e1c3213ec35d19822a445478cad0eaa09f46648cdc8b1b126c38643e387c619921a8c58d07c60d4229ec49b0a7912161f184848aa70d7431142938e4a154a140c35d0e4a0a041498de086131c9418443298e4a0ca2326c7250c990b0e1ae82c290970d7413e42f385020d74179425786ba095a305c35d0502182a2d1c35d0502168a162c28106ba1c941628e06869f0a041ae834e8b530d7414085a8867b0d74140833c863f0d74140831e85ff0d7414082fe84ab0d7414082548a9f0d74140854f1a31156624d8558892b126c24a461b8936186a2a8c49b0aa119a62c686688ccf1634333435987c60d621adc3e31cb60d6a424c58d1d0d211e2c68e88908b24e42dd4841951604f401c8112907b0ffc4a182b5070120ee54987230f1e098202aca8d07fa04cc098809f00aa07da087c1111576043a41cc883110a082a41bc49303060a32418c49908d9139649584e4811b0234549482f8e7628fc50446c38e761b0a416cc510d1a313a415ca971c2a12243b047b9952a1cec54a84b90fca2ce43dc462f8d0218bc105482984ce08f2413ceb91d3e3a8a2bfca8f0afe20963eb85be90473abc3f78eb087373abc75889bf138a0e6a410c28106ba330419e481f890620762378b0908e1206e41a8819924e245240bc48308e520560c381d690270c8c6ef880f9b86372a402cdf51bee0c8c6e186109007109c30c84670ff11dfe3bf8b3b0ef91cae3958a9290031e3c2f687808fff115c54d47fd87e60cc41c047fb87fe0c3a3fbc7cb152518be54c8a1b10121372005c35d0c5e1fec65f875d0fee002a3fdc2c300151d763aa8caa8b1b3a0420d8e8286bb31cc54c860918e90a06140875d151616341ae43e39cbe39741f1893b15151fe678a82d08fef09f412b47f58c6617cc2d84737952a02e4136873687bb13ac1ee47f395360ad43f8c491087509a61348a9a8fdf27244e3820e8fd70f6c1f08aa68fd324c41ea85fc89ab2a5405c84d48fc302942fc83848fb30ffc4a1838a8da71b4c54c47c9855a0e442ff47c398a2050c62747c19532203442f81b50b691efe1ea83cc8f7b201c26e416b82d6046c10540c98192031c48a47bb856a0fcc1c547b58c6618dc105473d924e1cf23d8c0550f5b00cc01847ab92620f5448d47a995160f6c0ad810e8b6716cc0a585ac8f472a6410786b1101a06d442f426b84d6177c1b846e7947e140c1c5468795161a1c2c386e70f432c742e746f18bda1bc23cdc6890d162aa2373c6e7151513962ef84e48bc71e6458e85e280932a3434285ed0b6500960128049006111e624984788c0b17cc302440795161f5c2c584068bc72a4c3c685e28f332a4c3c686cf0a5d1e5e4e88a988f2b2a4402b8a91093a061c14641998b6e06642f74037806e00c2041c09501051e2654a824704751de61368a8c8eef10ec22182ad011e0832390c72110bd1dce192820c83e3334c0f88cd48ee33304181476b95261e3c2ee825c8ecf17b420447619c3a0a267178e4084bb2a4c2f58b310bdd095612e825505111d7e045869e8ebb0d7401f82808eb7372c6ef475999a61c5c66a4041821e042c300804104191d5e75789c91d611d5666981e519a91d4e71d83a71c791d4654786cb0e2e17023a7ce911d451d2e052877c8e8b33ec6814743827a2a323a0c26d0475136e71d84db1c79064e3c181930ef91cfe255817b09c91cf6409816285bb0b8c16e81f68e7307f40ff81f68e6f2a54123823a8e4b362421c8d8a87c739741f18e5e848b092c1228aa68e331e2c38c4721963621720a8cc51189e05440ab820c8e3b171c105471b833614ba38cc79115511c567198e448107020c256471385c21b7a388ca9504da08da353c0570d4d05862df81610b811c3e7538eb68e1b15642a884270c320bec233834c89ab2a5412384d48e171e3c107470984de2a9a383cd031a2d1c1638f85c28e0321645a3885a8dff175c2d846f3892611b2378c78f0f051bbe545858710b2084c0b28b1d09fd15f62e985b08a1713740cd85bc82cf162442c81670a1509962be82648ddb06840ca87848dd716bc592858e8dd3) (q (ReplayFast.packedGroup 6 0x285e54b89270955284e241847091572a6c35082b51155256e09d814712b519961d088ed0cc90fa605283e8827b2a2c09e810c93f7011c08649e9872a026430149e7859234b46a149e5866607da4f1c33513bd0e0e1c08aff07052786415848493bf0ecc3e4838701320832272c4e5152d0b264c982c88527264c14942f593260bd2325c9930c950a464c98290858b264c16249dd87820f141c049db952e08341d9829b06e1276630f892f123d1996332820c93af1e343c7820e854b0ccc152829493ab2a5413382368ebf0dcc1b7829b0ebd274627084e3131d272654d82b50ac201f421d410d951600e408648818672220454b48d187fe1f6403689368437222446842178436085c146406780c2019c1c049c180b60a324ddc18911c22a42036c38b00da0e024dcc4f50a0628424dbc91716b6246a43bca1f10ee28321dac87d07691d1669885670aea1d124daca8d00b204da4d9ca1d152526c622a87ff04191c7e669871f19a926be7468e90916b1ffc45a49ab928626aa4d6cdeb1bda045c3b949ab8f6a082c41a891a8b6f2a4c2eb87350b6d26a6002820e916b115445a49a795361fc424889a580fa11124d1c8df0b311fc63f88a9a93432a6c0c388e09243297c490499f86322b0418a47338e661cd4105499d9bd613ac6f6499b893a266602c830e878f0f1c54d499783122a4454d849d08750f1e24e83c6932b262450449939aa2094c6a7425784ae3304664471d9c06380419c8881152d1a66340871c8d271a4c34c820e91870f5446149918bf216ca1b2ca8b03ee03041b243c7953613dc1e3400d91e200322f0ca990bc22d242e246358c6218d4105498f83c6077c553425d9526287c394825c931b388475b8e331d4e39144b688ea891b2a54246823a92070964481494d866a25344818a96931718743e245739c82390c2b98e290c29262619c887d152d227640386e28e27227426e40d7882e106406b41ef90fa1c4a0f4c1e903de0eca4c3c58310b526164448943122522de1ff89430766180a252ca95094a2b5411e471394361c92324c5270e25109654d84f5084a09a2124ca210491191632486451a46349468d8aeb1a1d222e54c8a1d09b9211e19c83310b311f76493887d123d1f6e5498a1d02f105d62e781750bb51c965058b4314251b5e31d85ca8cd337ac4378dec8ccf2a441c9838f0d4a1b5a1adc35b0cd10c261ad866685930b2418442c38586338212bc25719c519a642386688677211c74b432986521c9419d8dd48eef0ca46e843598652373a06cce5706b1035e06b80d88c4302f43108a8c8c7b02f431e8a8c84a71ddc54987dd04a62a2a3bbca8f0fb62a4a31dc0bd0c762a3224dc777153502a645c80a88203040424d462f8c5e2a62429c935116d188e3118a948f7b120c42947b184da1ef23d6c731088d1a4605b87b08bc7178c549468f8e5e175c347428785b61a42006c00d050d1aa602987ac85af0b5c20b86a88beb222c2fa41ed912607b2484ceaf1d62148c484490f921e2a5235ac4190d69260e24b826f0b2d1af635e8a948b8f1cb436286f50b8d15562a9855493030cc41f982b5071125fe2958a0e8f770cc43dd497d943e283a4bdca3f141d25e620b841903ed25d63988a0a916f177c4088a27116d25ce20a8a9a92df2a4c2ef87d70a9125b672a83588063015c01840d981b207da4b5c6c90b8d044639488d08213044456881088a332a4c28c85b692cb0fe41e640d58196033c0fb40bd817a0354545496390221b8a099ca8d02662afc09a43e387c6199a4b0c2b515351eb605b87ac80b7016c54848499c8212164248e510909257e4df8eb092bb249c2b5468d828e1a34546495b95160e7c58b84fe92b31f943e249499292100a4abc49315352556010801f18a2313c0a88147151620b454647f99d1a3a4475486790ab2109c3fc84670c32209e413855092a71f94546462d8a8a2d042e5432d9bd60cb46f643518c5a0d424a7ca8d07fa016409a494d91020cd454b494b9146130641a84c092930164548494791ca2a42292c52514c62a5249ec6250ba61c9c224410f821e2a2a28ccb3b0a3124e64fe8a030bf924de058820c9267343c2ba8d171a592096547858b1049110e54d849308822bd4221468381ae1a0a427ca8b184a213a494cdeb1bda045c1828325041a0ecc04a86028a831504548492582fe075a272ca1f09c9221e2728a968d9b2a6436684dc8ab7221c445820a8893222c2fb85b087930f242ad4141827e0504224837a924318e448645679a66159c6878d169223249c43e881b097e082a487c23d15a208da486c88912861662189c31515e20c4a40cc87d1031242e0fb84fb006124262298aa6920f2a2c497858b0b9d241643e89039256245247fc0cb11ed23e65478247037d117e22f83ae918f010c023810883f7231c48c41f983f207ec55348f7813e12b2478c0b5016e07da477ce451d6e3954753835911d7211c74a48e9856a17fa473c2a90715239624c828c8f9f1f3c4e685ba918f24541ff88c691232a442498891106d238654d84930875110e54d84930885115622a8a9a91bf190431f820a91bb04b4567812e91b724c4493836e91b32a5432088b291af1cec468ca3f1429233e15b85fe91970e1c5788384918f0b9c45c48c5952e0dcc562836c88672a5435c8432916703ec07b88b31529) (ReplayFast.packedGroup 6 0x96e549872d0f9a096a557c247155d2af612a8302957737e44d9467b9d263a8c75c8551092a0bec33d834c905320a454a4ab9807a0f5c085415998a20564627467b91e614f475a8e8d0cf52ade6e188aa826b027c09a49859c6a3912455c5571382375c30845c9924e285c59085c88feb3abc45a8eb08e3b0cec38e475f952e0f7c3af40138026003c455400d80260054006464b81ee1fd2194c64b06510a4614883288c9b192c326442785221932185c42706150bee21382fa8ca726143294a65930a388a4d9c9851c410b0e16189b284af095c4d942f59a920bd24caccdf1329140e2818a9a91a3250c468480b90162a5a46ec8dd152d055e5328a9a82272a2c01c8157022529ee20d852b08e9040607d8100906f29ec54a472790fe1c9a302c5d30c091b963728a9686ff0dfc54541e98c7607a2152c29705490f9e1f38a9a8d2720dc548416f8c1205ba15fc05b057d0af602d82bc850f0a1c41542a398a2313c3498150852b0a8c14a4ab586f604c2559cd390591263639187c48e1f34b4306458d8cda37e42c6898513191ab63568a8a8ad319b438743998732214a259c4b30ad1119e4758e911d4e3a8c75b8eb30aa2119a558c70b08110a2614480d8950f04f41d941c183862aec0e0427d84fa26524e0cdf7138129ee30e87e5150d1d862ba8d2c8af72a44660875505890d767228ddf12da37d41ad876106b9103e2ff838b0fc20ffc2074467892a14f4213857b0616119c16848ed87fa29ea405c80b11da285a3fac0fd0fe92abe13682408d1f17cc3474221844226b215cc2b9151923de04388f6955b2aac5138a988d2700143494aab838a182426e40a381462a323b0c9c10ec2121202fc05f02152a9619d8ea68583016c160415f82be176a551ca9509f60a2a550ca95018e0a2a1d2cddf15090e7671d8e3d073a0e945534a9f866204641c54a9d9a8e0bd2544ceaf13623ac2543c7230f9a1732515ccdd13290a7e14f8a2a89b7115c26d884894f70d2c53d47278bae1c9a542cdf513812a0e01e88f8857309cc15c4a8187fe0f0426c4a7f924e17f253ec03f007a215a3fac62512051c9e39387f483f338ec71e83a1074a0e740fc4a7b813e0e02538c3e312da29c253cc4b31a091d4e25985aa8a230cc41d985108cd337ac6f6866910d62aa2332ce3b1c7a1d4c33248f38af6119a332c8f30cc929de6fa89c11c39201640289c083a700140e94a759c5e2122288c38b070e0aa428842c99a860b2206ec38b00da0372539cc2315162a3461c882d0c1516a604a84ac852716a41494a718cda23ac387c70f0b1929be2c3885891bb204450d873e90433abc0c88eb0850f387c717857310423902099c099026502de02980b7050d1fe63fc81f68147028c46e4a6d8646370a527c6110c25292646e8a8c92eb287c4ba45479526289c2a34a45948a2a4a4a6c343129929165138a418da21462457c65707c5057e0af839e84b7177c513825a8dcb177c37243a18ea6083471d83a11c7920166eb8dcd1bbe201226dce3b1c7a1d4c45784da93af094c11e49af843e083a121ca950486097c11e46058e4e18124c9ca950486097c11d48218912384a3fcc3490a71186630c84668e37187c4a1891a86bb1c6c19d89af06b91c7638d87f8817b290405e88208b1b1c6c2c646138e3a184a140ca41017a264c14046538e3a194a243c71d090d0bce05e82f28c1702f4520860a8b4702f452085a2869f02f41a745a9817a29042d4433d817a290419e4255817a0952259ca410965153e52080bd0a9d002e520800b19ee3432213c71b084d119e38d846693831c7470549b3948233d24caca4119e5261638e8e0c8dcb24d4372470b8f1a1c2a162ca410e3a02f46eb82c490071c6c30d8802832326c410f87ee8317062c0c884dc912308d4524889105ce12ba448ca5f14922a6405c8a8d018e02fc118822d046a18ec26b849105de11b42ce8a45152e29b44d9873b0a0213d4281821d092226545078967112a0f944488189082627040eb81a7149d224644087e5130a1e5c248877d0f0a02944eb88f51122060c548489189220ad420983e701121244448828d061a1f7454b83b3108e0e224ebc91713ae060c54849d788260f9c30480890f8222dc00189d7152529b611a8a49092202fc236859d0fe6060c5484a6b87661f82534c3b3152d299e4d8843c94cb14044d04a5b8d92222a52ac4ed09fa263a132c59504c9183630682c894a30ad42ce81830fe1293e54786b90d6d293650e8974932b297c39d89b8926f220443e8370808b283c5af8994805700ac02284a2808f01d4023893694970fec0044a498832105c27d4a47811e02240e24a4590320b9c2574a439022285a4bec87d12f91c6e54d8efd0a063bfa2b3cd1d0acd07a6138822d0b99079e0f381e902310dfe1cf8b1906fd06860d0871a948333a43958cea947b120c2374a3b91d63a9a01dc3df0075183e30782928103028419b8080860318a44978835122d00ee01d83008d3b0e24566838a8d373144627869d0d362aa218fc0bd151a30ec3e1831e946f1e5c238484f87fa016424c82d3061d0bfe17386de859702f417f884e817b303460782cb017a2a32519c92704b217f2518c3591bc528ae0fb80a107010d5e1ab838a94531cb4397820a9443148450942ff85fe09544168c3a9433160441a892f10b9)))) (q (q (ReplayFast.packedGroup 6 0xb9c42e460d8b461832099ca8d027604ca0e0c1c1151d1d465468c3b0f860d3a389c61b1006186453182fa862f0c4457d83168d672a5c43f86b286570cac11341f1882a23820f5ccd319aa2a440f881ea8dd3220419885fc8daf078402880268bbb2a4c50e85ea8baf0ff454645d589ea0ad4476859c8b6f1c64432828e812f2a4c04b82d3124e0b9c3e58a990da2289c4e786e90f822b122a6c6391319151e4e7885688bf027c2ce42ab855611121eeca8b126a162c2ea432f87fa0a720ceca1b0339068e435854c833b1a045054197865e1dca091c197041d046e49384c10bf9037e3a883ae816f09c458a409794be2a6454987cb0da2289c04b88830b6e068c20d89670d722a644e78a991526025c398896f15161f2c44185dd144e1b442db87ad151a016452f8499016e1a0454d84a70dae0f74138845f02c216fc0ce820f0246046c00280df15690f7632087c483471cc454c8a270da2273c05bc7131415025e549872310722a645498a270da21f2c2a385d70d72202404b841b161d025e04b87ad15261f2c54c85470bbe2a2c24c883908da145c28785d7144e1ae440486d108e61e5c26e8a8d0dea05e40d18a9b07ba02dc09a43dd951a01641ee8a98826b2a6c546805909320ff42b0895f15f21fe40a08134907320e420a8a9a90732a644e78a930e462a4c3e58a99144e1b440bc87ad151a016452f8499102216d455385b9148a117c0b08b0488bf09c423981b308bd1eb654c8a93144e1b443e58a5f0b6e2b344ba86f70dea1ae441c87ac92eb2a4c52f8acd15321f2c43e87ad12ea25a431a898c959b2a4c3e58a99144e1b442db8acd0dee1bd44e7862e959b2a4c52f8aef0a421b7c20a8a9a931b1f944c64aa78a421b7a519c9bd0f351dae3f2873b0ed51afe35f86069317121c32b40df87fe0fe406f497b931e075a4b1c69f03b5253e34881f68e1301ac05446cd8eb21c7c10746cb84be1c222b8c0590ae117ee4398943160504c647881308b3709cc2cd41a99022286c42b81a90b061a0436645c1926a258a0ceca930d9617040ce85fa85e3177c2a3409785e2025c17382e114be21f440c86410c7e1c9454c409785e2025c20d87fb152523464e786d107d51fee3988a5f076913be2938470812f25ec24c894f08da1bd437b8b3914be0bc454d82b5131620e431c84b9045e2a6431c8a9b056a1cec24c8a1b159a283c10c85030fe6269c0c1859907fe1fec27788b900ae025c468498b951a01641fe830e812f025c0fb497b87e62a6c15a897b13362a324bdc94f0c921bdc17886f51072297c3dc863115321c9650d8724929f25ec4c5474b951a0ff402c8af306f62bfc4a782710e95262e54683fd00b20a7454d497b8e761f9415087cb15251dae3e9898a8e7b0144195831a8e5b2a644e786c712d20faa37fc73b12f511360fb8057079d07ae0f5820c8823114c2268aa684f320d413c42f185e20b9c16984108cd7131c2ce42878cda297c1434411924e2a4c3e58a99144e1b444e787c10e7a2b12178c411151a0ff402c8a45161a2a4c21c84991532289c33586f70dea11cc12c8a9b056a0c6c391876b05e20f72335ca930e46104454683fd00b229142908a6315261f2c57585b90dae2a2c13888750151104652285210a3e298c549863908221bdc37a825914661664260872f0dfe19ac35e44118c722914290851f14c62a4c3e58aed08221cb439784c101be28cc33886b6948b12c454d472184e60f3a1eeca93144e249c3e58723148a1e642eb84c116020f743904b17928618e42cc4b1583120a32589c7cb15251dc63b889c98eba28aa4afca9b09ea2722051ca8d00b209cc051486f9d7e15422a6c86f1551152e2a5854c862b257c75740ad814e02b418a44f189e22a9a588ca9b09ea1fca009c3ff09322a6c009829c961f273c26e4b0b80b601642d64b078142232a582c7ef0ac128a63e58a290b95004e54d805700a213d415a8013139213bc1a488d09607249c260891a858f120c16347718aaa1dc44ca42838fca0a0a55aca8d00f62ad2580c92709822a0257fca8d15e62ad257cca9b09ea004a579c0a7015a0c6a560c0a7015a0c4233fc73b0d022b02233c0a7015a267a18ec31b01320c72051ca8d07fa028a143ce29050e19fc24280d908cd2bc60288321062509d602b8274879b0fcc1e64aef8e621f2c576c5cb165616e236bc2350dad2bae3e6862b0b95146628c8a9285eb34b417a4ae78f1e14d2570c255059630ec41b8c248d5b011c30146279516189c3564adf8b0e173a18fca5f12f90bae5458c25063d0ba617582e895bb37e43294adb94e62b66307857515252b5e549860b0aea183a541ca83151d2b563cb848310af204442b4ad3935a087c4ce4ad180ba042a567cd0312650e966eb832307492b3634081ee8e4b1a043924acb813e180a185c5ed0f0d0b4618582d08e7f0a1455742e985d21cfa0ccc19915252a8603188ca8e7f2a541428aa08c1b15d430644ab8e7e06a42554aaf81722aba4b2c0bb12c908863bb8de2840b08844ce409d840a02720ccc5df0f9a06624a8cb270f0d066e3cb84830b7a13740cd81a88a97152c4a84ac98f2e120c0e84ac7814a0e22562c7230e1617ea28cc5df0f9a146209aca8d016a04d21a6c7230e161d8a17dc2fb06992b0652f8a1b04352afe49982c88d5b2a2c49a85810d59) (q (ReplayFast.packedGroup 6 0x3426484bd0a422a5428f8b0d0a4a01b4501804f01ca18e405784b904a6004c57c895f0ad624c41ff8a9b00260ad441e859d00ce017402040e593ee01cc0068521152a1cc400084bd161a028c5468499153609a457c895f056a062447888ed0b3a1d2a036c3ff00e6003429084c9097a2c34292805509322a5431c84b912be2a543e58253087201b401c81e1153206fc50e80e4838b25841c04055893201cc00084c9097a143c28b8b0d151a028c02a8499161a257a02ac17d152e21f450f8a9b04d22be42b082b511d206244788141070203744058055014a000c3858271081105f600084c9099604fc263859d012505ce09f859c81cb1e5c432406d815e08341ff806d056a2a6a057c0af014e1f62039c00d0872148454a8001099212f428f8b0d0a4a2a2c3158a9100e6013c5018889125e039417382e5122e0ffc0be8521152a1cc43e6847704e22a4424c84c9097a143c28b8059002205cc29c417d906e2a32072c49908e62a643cb8ac901c905ce03d859e826b0744072c88b0d920f9203cc49905a6205a027c92f15222a54315842f0ad60ffc54c804f151a004a039ca9710fa1392006c00d03d200341aa800d026a2a4449885210002132425a850f0a2e2c34292892706d60dcc0468087098e079c0be81f7151a00cc018805701ca2a5431c839309321cc421481d500e61ee423e81c51532182403c8a1d0bd60ecc0b7800302e61c2c22d84590ac10d564978a8a83d3249c54b41359262132425a892f124e2a2c1b580870cd50036548800d10fa2a5c25e8889099204d454683fd070e131c290849900b205f454585390d3e1a94473417d952e000426484cb01260b940f441358a4a14840068a95152218e443e8a9713f2280c26484bd161a2a6c13480d1056a06242e4867f072a1f82080ca9109320e9c09a400d8a3e2c34292800d123215ac0808a8d1522004a09aca9102fa0eca080c00d0a3e149448c856b15320ffc2908001099212f40278a8b0d220404008883d15350406292800d0ad6143c28b8b0d0d222a4409a404f952a1cc43e6804f152211dc02c827101521b941c38a3f127a1fe2006c521152a18ac5458639151a00343488001020207dc26341018a422a5431c8a8d0c562a2c31e84c909962a6450e835f06aa02341d6400d8a422a5428f8639151a18ac545863d0992132c29282e709b21aa40068521152a0b9431c8a8d00020042006c00d0c7e1904398821d11be2a6408088cd0ff100362ce800d095a2a5c0468a1f075a2a623fcca1d0d022852354c2e50a422a5431c8a8d000200442908a9505ce2a0426484bd07020ad454d4011813e0042333c7310f9615221afc09f00190d5604f84ac83d3132c09f801083872a6c0ee81e10d3e0ab44b2413f813e0032049c8f10d5223dc0fb4011898e07da000cb0d00020042048c6090da2070a039c7d103d1004600b8011002a1fe2027c0f701f215ba000c521152a2a4c0278a970002132425a84bd0a3e143c28b8b0d0a4a024404982971532287409f8a93009e2a5c14b80930122148426484bd0a3e14941af8072827f04fc00f86670c5618f431c88df15162a344b4837b021e0d542ff888911ad199e54b8395152a199c48687d911961664052809b13f217244dd4667951a0ff454d899b152104fe54c82970126024421c8a950002199c0498091152a227c31c863f027e2a3244fca910932226454680130b32280c4fc867e8ccf236c3338a1d0c72237c54689690bfe222446b46678cce0ff454d89a70922227c1064667951a1f642cc89171406225441a820b15221b2424c888d111505f60be866691330ff44cc488d8f2e11ca33fca99143a2a5439888e1087e26840c4880109721f9445a87850e8e178229cca950e621f34446448b952a1f1c3ef85cc827f0d5454c809308720004320862b0c7a237c3408a8b0d92222c3cb810f027e2a4408c848b08e501ce54a80730a722a6a039ca8d0c7224343ec80731196166405289f915221a7c24c867f0fca2c2a33fc1d50312009c2e4c7e50efd14e61fe899b15210e9e54884990dad0d864df8a9b09221112027c5390126024421c851f10fa132425e8521152a2c34292804f113218e454685ff06c202bc54985c9074e0ff433f4899924e21f448c83ff071602bc54a887d124e24641ff806d0cff2a6c4d38491053a08340178898809f148454a851f124e21f429c8093012210e426484bd161a149458b8a8d1536269c2488467009e190431f867f1531013e48c83fd061e013c460820d01320e341b085c91525252624988168a73132429c417982f20684107459b9522126402c859a90c725242e645b795ee0c42147c5b710c60a3a29cc4210a7108fe54a84fb047d25ee4bd8a908ee3154c5488cc119921dc2520cd031a3a1d1211fca95048e08fa1c3c01f003202641d98386873f2a4c3eb8a4086af2a2c2ef892b073d0d4e1a98356844b094c39582250b9502ce1ca8099027602ca4c6c52112fd25d615a806c80eb2a3404c860300ea04ba4b2c0dd087d1d861658553199228ac682854f0ec22a4a044c17f0382022421e40c18832105c06042b395360acc20b815691033adc389c5510e2521fe52f887d141521ae1ea89648e5f1cbc2d84865951e078401c8aaa9073122c23e84709007122c238479b894e2a6a2e7c79b0b9d1eb620b84a68ee7) (ReplayFast.packedGroup 6 0x1ada3afc189030e1df23a5ca8f0d7216fa3a3c2e5106116ee49a8a23139a1f542dd45e98926105423a418b831613740c785ca8ba3106423641db84e601640ed400d95160dec006820c8a8b2a44249881489e3151442f44e989d213c2012c02503ed16c62e885e90b610b2617082c88e43007c00c898910fa29a446546ff8b9a2a44138805905191b5e2c587d30ca91b1620a8a9a8a5b23c406a869115150b0e1618cd304ae212c6568cab15c6335215dca9514be14b201fca8b007e0aea09ac135153118363068a92889b1134548433d867a1d82057c33d015d059e0b38a8e86eb1fdc1ba435586aa2a62361c889131221f41c38a968d57297c40c46a98e422a42353c6d715210a0e1418a8c8d232bac54a42c785a60b1a33fcab9151519d65218a96899f28445ac8a0a867f133c54a409d867e0272059c08b016519ae4a887848c5b18b454a42e385c61a9a333c2e50d21196e00e801903d518d6011801f03d5188e44a857c8baf00fc08545cf84e6225c35543198cb60dfa017c319005e0c3a257ca0b1536106c25745c994162a6c20d84a68b6f2d7c50441c585ce07122d0c2e7093211b22cfca950d7228a22bbc731143a284229fca93143a178a287c50f15250fe602883ae83632a44136853e80d72a341fc805900d506b60d881ad0215151658c885a8a1f17642bb44e5951621142e744d988720dc2016c1d7005a0a32267c545167a113a264c39506dd131e04388fe897b127402c85b7133512d65478483150511be1ff83f30b310c5e02888c7062d119e54c86d1143a069222dca9514be1cc446c8a2888b3297c44486ff16be20ba21dca1d1419102650d887e875b035438843a795261cc454986d10f961f6a04ec08701390dd6046888286bf2a341fe812e86ab1b4450e85c485930fcc14e42ab94c62a52154c4891c8907ee54b833305320dc20f8ca8d0c6a169a0f4c9d3153107163cb846e83530ffc1fa891682fb1674258417b934a10ea0b4c2770231051e54b88df1012286c2498415000219041f2863f0d0220cc1d68a17124e05ec0cd8474827f237c09f81ed056e07c209fc64107ca18fc3408b2f0d8504b631f86410d022cbc361410181f603dc07c89aa81cb2a2c497868680e70dec0a082aa8003000454785210a4a2a540398a8d0c721ee2058c375016101ce0398a90815f1d84164407380022a3c2908a9500e6025c54b40ab952e249c54c8a1b139e290c46e81a880e702bc0008a8f0a42147c2928073043202ac0728073099604fa072ca8b0b4215ba055c0730996148454a862b027e2a2a039c4c700022a3c2908a95012e149428f8521096a132400080af025a05f40808a0515322a54547814712d2259c46f8a9b0f6201cc249859d113202ac158816880e72a3c3d88147152a2a2c49780e5013201ca0beca9900022a3c3688a92825b00045478521152a05f404b8a97025a05f44b48a98825b04b43638a9882fb148454a851f015e14941ff859911be05f44b38a9882fb147c2908a95015e14941ff85990c7e2c0454b812d00022a3c54c86d1152505a647881f700a62ad2096c101151a148454a8001151e149431c87b8820304042908001151e2a54549808d0cce2a62080c521152a00045478b13153204045458521152a04b40598a930e621e4c50e852e825b148454a8001151e04b437a86f7139e2a4405784c9096a12f428f850f0a2e14945498a1d00b2044454d84930f9205a43d884a300f6079c10688db03f505a631f8742828f2a5431c85990cea1af2096c521152a04b43988a92825b14843118a950a4a172c31f8001151e273c2df8583015e2a4c50e810f0eea171c3a1410f8e62229a080c521152a04043988a928203148454a851f0c5614940008a8f0b421f4c0578477152209c44a5859907fe19d403980a50afa2a4a072ca910c5610bc48a83ff05ce2282058c8b9076501ce02c8a95025a2924097863d15161f4c49789070ad6051c03940af8a422a540008a8f1126225435c89ef140e280c2928a9311b21f2c1f286230d8a171c3b2852e80030004549404b8096133a055c467118a02c4055899e80e7173413880a880bb0e4415487d880ab2a4424987c90a7e004a027caa9138a1582009ca910d3e08340bf88a480231b44445400d8116043a000ca9100e6003421c8521152a000426484b5097a132c28f850f0a2e2c342928013009e0044057887d1406224c44a8a9702fa2a3431c805505ce119448b89310972094c3e5805d0932079c0df80390766257a02ec36f010e19aa02aca8d01ca2a5c24c8473152a2a3431c847d0f2e2a6444586090d92082c2608215122e015408081691196017446d40e5952a18e425c40af8022004c0398521152a1cc428f8525015e039450f8a8d02fa2a5a02ec05d03ed05ce352875e80ab2a5454684990e621f94239879711161d1c3c281890fe5004602780130a422a5428f852513f2004417389130c72175c02a401193f2013c00980730002132425e85210a3e14940728a8d0d220ff400881c481cb2a5431c8598809f149428f852100262a5451f8889009e1662057ca99142a25a44b389a280db16744a7401380261484292806d0996003421c8073002622244f68a9b12862a3402c83ff0932230457c829d02e6285a036ca950e62086c50e8a98809f222439886410c7e1fe454c40138932))) (q (ReplayFast.packedGroup 6 0xb2c18140ff830e1c5a00bc0ff026d003e007801704050eae54b808b07560f6c1b84519890611ca09cc13b013204e2156ca91030e226a101c2851566080c1564505999228aa261c933156512b605285f30bee2a341fe838288bb021c256442b8a022a6a022c5031312130c022402d805a126c0eb440f911e2a4c5138518864b080441443018bfe103c54642cd9516141422e424f8a4e207a0a9c1190766093c0a9810c84632a6c24e8af8845b346c698402f805e0372091c9bd13862aa208fc2cb0aa62a6c66482f3197e054424e817a80c32a4447c8a9b11222a2c54c8235046208b431d86f309260b9c1778475024608d447c8a9b1522124c23a86f305ce047c546889115160124118822d0c76018447c823515362a4417086f280c3297c49784bf09761ba43b58a8f0a820c0442288b700c20e42091ca970b822a3c180868314be241208fca9115362244545863b01a6048c08f8a9682cf0b9c254412394be20bc482411f95321b7c02483ff153623e454880d30926297c39d8891151608d4116863b02ce259c4b486f308ea0bbc09182e70f2e140c49788a30eda12ec1f281d10b0210e44bb88590d721b7c02483ff13d22bd411681b10a86004c3018325023e0b34215828c8d732a3c3e9874a82cf2a6436f804907fe2a6c47c8a9101a6124c4488235045a18ec5498a5f143a233c091ca5f15222a2c379847505de0b9c3cb892f114612fc25d89890d86015454786b90fa61b8c2c58167101a05d409148f980921b7c54c841b153623e4281873b09ea0ea450e8a9291f30ffc54d82b500ce00a247bc383152d00a620c89790b3a00a414e44318362004a216c42d08620a32466c3ed071e1a7243fc7df0f891db64c4833500891dae35c876a89cb24c448c84bf112a1db21bbc71f06ed11c606b88c0879f177c32a430190fe2a4209ac97900520f3a024ca9b119a04d454d88cd01ae012209aca8d019e032c4bc40499536224431d8a8b14be1f94466841b046a10545848419082e03540248135153623dc547823505a6207a09ac92f0b320c0448b83e505ce11c43cb8a93151624bc52f8a990f9a039450e85770d9204d43588a2f1472069441f820f137a139247bca9b11222a2c52f873b119a1dac37a86f707ca1abc54948e787be2a5c498887d123113c628284f091c3297c43e859891bb12641698a1291b70b4c50948d78d4a232a467c73b137123365488649046a18ec52f82ff122e24bc5458891153521fe0c181d7034e104a278c7cd10fd06d60da84f08e2f1c5c54845bf8b7e2a3a460c4911181231e17084b091830b8423648b98f9a20523d7ca9100b22a440c18717893a0a3236fc6df1516031c05c8a8d12410a5e547858b0b850a5614b82948dbf1ebc11a863b0e2e1b7c5484717925e297c444856a83cb079438b8a8e914f016c0c48946914332ac0d98cac913f20341074899893e0022441cdd7135a19423d7c7af1525220648b8b5712291ebe398872f94be22243d746eb8dd62a32288c3f30a210c6654587cd14be22542e9872f0632166243fc5d906fd209654786b9139e1b4441241d392aa1d640e981ea90cf174c2ed407d811e01f40ec4845952207841fc45f58ba617d22dfc58b0b7d1c764e785b488a325b4242835b0e3905060a0844b08a2219a41dc9b913bd132654b808b099106fe106869f007223e20b2c1710b1e0594107417382e606fa418c189088520be173880a88b7224c44a8a950d72116a40bc0010bd11ede50e8a988f5f1abc54d479f92922a6a3c9c89511261ae2354cea70cde220225bc41b096d014e54880530d511af62908525152a18e435e476d8f6a130448b46e195221a940ec46b7817618ec48942db9536124420a8560806f0b6c01b45bd85ce124423943dd95161b843eb85df16520f722a3c5830a8d0e6607b84c10d6d0e462ce86de86f716742364035818600d401841d99522075c56181d886ef1d644d781ea86731cec4ac42b7850a137a156ca9319f22b3a128c2ad07220e120f6c5bd0f2e11c20b6c681149905a63cb84d6828f13d419a87c8827f0cd4505412d86ee0e62059c681143a133a006c3d5001901c63d787b7153201c454b80b30a4218fc320819c816702cc0388a9715321ebc3db812d1436282c4b4896711bd04b654d8415016601c454b8a990f5e1e7c31c862b0b422a345458aaf1526081c1048a27025a1e64408892709561e5c2f440b380e22a5c43e4071953201c40598639151900464e78010816705b43d7879f0f661edc320868110f2051c43c88890c562a2c09f826d06722a6c3d7879f13de2a4c3648055016614ba0a3ca93143a1b242f8853b0eda14ba059c793016504fe54d84f50a0605b43db86410d0214ec549412d89060df423c40e996922172038ca99102e2a6c3d7879f0f661edc31f864100e21a045498a1d0ff225ac364882e80e319041f2812d027e05fc249841511be19041f2863f0d02051c0f68071143a2a4a038c2b70c722a343158a8b165e18f446b8445066a1f24467837b07661a94543804d007201c4128824f026e03a40b4482f8eda14ba40bca990f6e18fc3208681149a2a4a40aca930bb220ea0cec87d0339202e1fe82b51335202649388568fef0b8425847db812e0b1c54747d58a1e083a3dcca8d04e217e42d6401180222a623b2c4850ec3122472046b78dee) (q (ReplayFast.packedGroup 6 0x2a6454b862b04e2016c21486a504d60dbc21c8507012a1f3429082610ba614bc364896105c2226a04ac0950d21039e22c8a98810b00dc39782d30f3d00de3e68085006e2a5c31580e70d4a09ac21c80951531039e138805b085102de497862b04e2016c04683d90caa039c07a865d026d0256497812b04c202342e9836f0a0e14a429781850df2130437d885d04f6057415e4075951a01d420083ef131d021654d87e5109e2a3201bca9704e2016c54d836d016e016c13886911536128c3158a9706da09ac14c829b0d3e021421688f90d26124c01b828d03ee10d404a40b78c5609ac21c805b092602dc3f28a8d153228742f8892f0c561f3413085e3102a174c260885d035213ac15a831082cf148410181670351021602d82710d222a5c315836d04d62a6450e805b04e2128c14d869f05321f3434987bd009200dc3f281f7151a021447f852f0a5208cc112860908f20bb40de4049809203542f745a9806e16a40fb45ef8ce22a321b6ca910d4a128a135c7cd06da09ac28385ee85e730e45458c2315220bcc416875512d629e4660834e85e72a2c611882d05e51aa655d88130eed15ce71988ef0e25036630b85731c8e036418486a886db0dcc462836d1516023449d87cd0bb514262488508877f0b9c1ff83bf122526ee1738931077224524dbc22d19f629024dac49908d922ee17088ba9367372c2d543cf8f9a0f3a45cc8b915251c7638e8a98935f2a3413689b4921b187c48649ab94be12e2278c4f1151526966e685569347052442d499f93ae143a4cdc3ad151915ce2b987609333060c4cac33713c925d617382e1122d255e20d895705dd01ee24e807a8e832a5405c87408f031e0c05b8780913f3abc4e28eb090bf13d44ba473b85c2202a2dfc5bf0ca51c6e55e87528dd71ddc2dfcdd71bbd16be01a81f68813187c49789b6868f24bc38d4345951e273c2df4343882a124c3c7878d0b4217a41778797125e0a3c42c885f0b0e227a1a0c5af0dd62b1a157ca9309320b841988a970e762a4c198834715320abc1988341068a0d1c1708a930e522a6c15a834308110abe15786e515151cee5478097152a19242778a99083607a436883ea88132a6c54c80450d5e1fc40c186e500da2a2a1a1ca630ed60d0c1988a9715321cec20442cb85962654660830281a72a54069826d046d25de549857513cd01ae5468a9100d622ea03dca9100b209b403d4973951a30e4416834e92d728ac3ae825492cb1d4c3ae80bc8a2307840ee851080ff12d403f88ac92c71674405484f856a213a452ca9103ce22923e9ca9104da1f4a4b0c4c1080923b627a82b511d9256627a82b511ed255627a83fd056a0e0a47bc95d08de23da4a7c4f504a115c62b88b0a8a130ad41fe859d0a1207da482c5ad02560cfa153c059054d01360f381d7075e05fc02683b291cf162c497885887eb0ffc1fa859889732a5431c84b891cb124c4b1405f80ca017a12ac255132a330455e48798aa629e44828caa8cff002c2aa8645045a19fa039c0731535054e0a98a8a85e7184c17947779bf626ca363cdfb14c9194e6fd86528be71ddc2f9469d8eee37921acc3590be516ae1ac8de485870b0c684425784ae341a2aac2571a11002e12b800a817b02f42d54553817a3412165c2cb0aa91396165855284ab09542aa44c38d3a130a1eac3d509c918c652f894e8c1b1b1c2f043198c620c6219ec33d0c190ba657e82e885e30bc4549450d8a1a2a6a3a5c2e10e951f3e4728a908c6721e454845b18c6616c2192c32515291ee651287ce8023004454c42d584da1ee201ac2d500690e6607c8398898f0cdc263472191121c82084c1091515008e0118a90913309c405281270b5d13fe27f8a8a8ee3156c58b461188361bcc54d41f59a7233041618d0f03ea2b8414887710c211d1653088dc8cff2a7414846118c222a72309c2550aa508b66878575045918466848d1b0e8907e65468c3b0f860bca0facd0f0016191c322857519f6341a0f9c1f903e607d41ce45a38c262b5c30844978b462b62202c92f0c56220213bc277080a2262004c497080200222b9c6170ae50ae654680590571042e545803d0cfe239c0854951925a294c48b494f883625cc0f7494b9c5220aa286c4f50a19251e2dc8b2f0b4924ce13d82be8ec3385454b86170ec121fe39187c710fd246620d82ee82eb2a2c2c5817486ef3abc75889c708aa0ddc54789058eaa2a42467c50309ea2832458c63d0c5608da26fc001082a137a1e3c9c11bae1842156ca9100b2127415642b195360ac41e346c795321b1c45888070415025604a8384913701841e6488f951617641fb487980b210a2011c023003e006c249801290db25cc58845c7952a116c2e388788f432a6c4bc87f28e97149c43644ff8f4213fa07dca8f01f603dc4e785830e9520be17d852b05a1093e16c824e905318ec030844e8fa72a4402c89468a532a4c3eb85288f37375c2f9865114da0d62354c8eb0d511df627d876d83ee167401980308ed7106c3cd42af952a149c39b41db855e076a261c3890bfe0294281877c83b70b7c18741a7834e076a139c27309851b0e54883af004e130e13684c28d7323745868078897724bc25d45b1912a16c2341c2cd1519193e52d8a988be7193c6eb8de2840713d44f1400f801e1d1c2e080150405170624c837a8607) (ReplayFast.packedGroup 6 0x205c0368a8c82872a5c101406d828601b2101c1df082a168451f8723151624845018a5f12ce25a454688df155e0ff446181fb0c5a173409583c9041608640be41fb92d2259c46f876b05be2a34391881714be124c545805b04a607ec340812b089e09c41e48429149205f429681af15a107ee2fb84490e921e020f1c15d1345077e02d82c883bb1fbc35841d39b9619442438a310d52195c719835c831b0b8443541458bc206940bc412f95361c8c2548075125e0b9c2f48797028a1f340ef8a3f153618ac097872309520b9c03a892f1102297452b893d03a617a43cb81450f9a0634097872303a62a6c31584a905ce24bc4408a5d14ae2a641a1866b0f0606242fc81dc831b169409582bd04f61bec0c6820b0df2227454c41df846217545468a99102a2a644978a1d0a7e24e43d1418d831a19ac1a18a9883bb1f4c54641d3953613dc20a82b51341072e5478cab0eb21c6a0e1ca5f07ca24520dec6ab0d8a16820dcc05b031207520d3c9cb0e3106664978a5f097612fc36c418b80b606243e74185878e38720c0ccc912d5041608284f082cf385454b80a91c660aa43318a70828b057453741438302069c209406d813a01b2079c70b01e504de2ba82f4825f1c8c004412d84b6066409640f585c226d2079c535041d03c654286c681df18ec36f85ca81cf088435440a99b9602a2070ca7903a6154a05bca79096502b60a681490b8502a634e86ea80df162c433859e802f25e44a4400980de0024547862b002e197449788330dae174c4128a98802f01bc1738009151e18ac138805b151a24bc41983fd01521f343d28017153102a60568a8d07fa10cc05485d30132256c1af40ad80c21c22037c06f00122a3c3e68a99002e1e9c50e86d114be18ac3e688b308b602540b685d30afa1dbc3b1406f8fca002403787cd0f4a2a6400bc017151d01be0048a8f0c561f3454c86d1125e162c4e780fb068a170c3d3814d016e038428f8881122e072c03780ad10c1038603a8a9a816f1b8c056c6d1100e2034219870b0ba6179a053c2d907a21a5a03ac4150ab901be0ae81b90a960b02035c5d307d229242ed40178da20d12004c05b00120b9c0348a9a8013297c004892b0c56005c4c4894d122a0f141e18a1f0b91005e00485df00ea005c33889d904b2096c54c4017801224ac31582710f9a016c54681a900d60c7c3fd87dd1536140c46a841b002e070c251406b8c56002449585df00ea2a340d482710f9a016c035806f1532096c12c406f923e005c45d406b8d7218ac004892b00d6177c03a8a8d03521f3402d864b122a245c481887b002e01bc54c8a27102216ec364834d0ec600143e080f50d3e1e5c2b6840e80eb1f34095858101ce1a42037c62b0f9a162c073859e80d7052c0a483ce802f2a3413880991492100c346835680132a5c0048a5f13120cc43158847114619c41738a8d10162a6a004c2710012005c1db83b9077a1f94035401780b6005c1738a9b00d30cbc4a9404987c628c43368abb0ae5005e004893b152e01bc352862b14be1f3402d8271122e19c400b806900ea2a341ff888103ba078405380e1009204bc34f80a5000a1c2c54d849313be140c3c040a7801224ec3158a5f122e220405680090ce22a341ff806f152e03c40538a9a815b002449d8a9700de18ac52f805b04e2245c3388a8d07fe22040ee81e1015a03cc54d849313be10b423a40ad8ce22a341ff8a9700de029c54d40758c56297c03a842a814f07740f08a5513bd01d6440891707fe19c445e401781de005a037c27100b610a2034c14b15bd00260048a5e806f0df451e4009952e016c01b8107001201a403786a50a0e2a6c3f28a8d1532025422c850311d101be138842880d3002401b8107152e18ac3e6806900de1a9434f8373014e2a6450e80950a0628fc2ff87e5151901be138805b0851002624c800880d32a5c1ca806906dd00263e6827100b60ebc54c8037029201bc28380090d3e00142f187d480132a5c037827100b60ebc3f284e303be078c546804913a213a428b800880df1f34315827100b60ebc54b86a5125e0dbc1b980690d3e2b0405683ff12e901a6046827100b61324034806f06fe19741af4049951a02640a283ef025d00de54b87cd006e01d405b8049025604dc352836f0a0e2a643b48094826f09c402d842880931f3402480b7125e00dc54b82710d22039c2e9874d026e1a941b88a9908721ee407a885d143220cc4538698826f09c402d842881eb1f9c14740498f9a02dc03a8037152e1edc07a81e103ba1a944ed81fb153201240958769012901263488a9b04e2016c34980490b521da411989570aed03d6138805b085102562bb8a0f112a1a02042c2b507fa12f203ac037152e18ac3e68075010a24bc05b8507012a1a941b8843902861e9c09b85d30e9a2a6c4978a990f7218ac3e68493082a03d428f8961080a062c173888c828724bc54c87b90d22148454d80f58fce0d0a03aca9700b6021427184e1012a03d43d38a9b04e213d403a805512a503d604a81dd03c224bc315869101ea2a6a09bc12b15320d9c32a87030d92052c32e86f9058214c437e40f582ce254a073c92f0c5609c402d83d90caa19745468143017204da04ac27100b610a2042c7cd016e2a5c138805b06de1a942144075906e01d201bc03701ce00dc04287cd016e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe54b8a8f007a05ca014ca1d0e621722013c7310052297c02d8027151e1f2c2e780ff153500e639886af01a1009e00787310052297c2158a1d00b6116454d80d1093a106c3fd8a0b152e2624013402980522a6c02d82c8805300a43f2800f143a1cc452f8a9b018a3094272800b1a1e15d4323800f005200e446e8dc30e621f9431c845914be2a2c3518075016a224c44a86db195a0b2c2aa822d0c9a287403b8e150912077c75f8dd718722a6c24e87551d3e38a47268ee900b63304386830314f2345c17a8359090e00fc095859510fe071c0838ee9145e28e43348651090e195c5188abb1c6639144b6835b1d3e15a474688ea820f3a340b3870f0c1631441518659032500fe2ba8c2509ca1cc43f288930c72297c44a86db195a0b2c2aa822d1a1e0c0c53c8d1705ea002c323864d1312116403a848915360ad47148e4d143a3ba4545809507ca140c01f860b0e1e074c08b8ad307661b543f08578818b2a3c3e5854d044a1bd404a83e50a061724357816d0432294205aca9b056a127452f8a1d0e622a2c15e8a0f095e1abc28182e5137605ec13484450306266406e859d010e0c5a03bc87d12ba12ba03aca970d6621f4034c81b033900fe62882a30cb21b542bc4039801e297c54d8459005218e472687e50aea343c3988ee9184a13943398dd71016021475f88e105ce370c54b8e15122611a442388930db632b41658555045a139400586470c9a0b2c54d83fd13d2122415a849d0eaa38a402d8cc10e1a0c0c4d68a791a2e0bd40e986c304e61a940c584c280532a2c546802900722a2c54682af020d00e654782af012e047a014ca8d001e2874398805b14be116454d83fd093a0ad4062800f14be2a6c24e8a8d07fa28743988a8b00b6076c01c80b5005223c40c183c90fe620a4281812b012900e60078459151a297c54d8085151600fc54b84891c2a3afc61284e50016343c2ba864703f201a42aa822d1b86193440582e707fa016c24e82b50622375c3aa8e291c9a30ec77481331982008c3a88197135a220c53c8039090e345c0a4865705ea01dc0e98cad0d86273c1ba80750359031654787cb0da2202c07d809503b6025c1728503152e0e0c04f80c50a11047e0c68a96820f063454b803f8c6200fa062c1830f4101de6e18a8b152e122470a87551c521f0c2ba8d0f184a3304305870f1b9602a47198e4508a2252c55b8cf9052501d64988858807338a454b84891c2a3094272800b1a1e15d43238a8b03f201a42aa822d0c9a194424386571536124c75f87551d3e2a34660875114f2345c17a8a31157638cc722896d08a20d6c4a58a851bbe372c36181e1104215a474688ea801f00e4007849900b60312034c9c90595003e54d8069118e2484034803900ee01d46e18c2509ca002c68785750c8e10543a384b105be0a1469c842719f2095c1168a9d06b238542438e29152e122432b8335056a13d46eb8a31118e393424c87e51d7e1cac5458e9f029a21b4118895f187206242ce892902ba018c7468abb0322253c1f18e330006196c0a8811f104628ac027800f0c1e2014527828680ef01a425882e7118e18e43554073935207aa034ca8b0146016c0398069153501ce54d8a8f0f961b4407d8a8d082a01cc24c8a5f028625a44b3868111be08643d8869306f501ce546814c80db370c55b85570d8d01a601c8a8d096217a42408a8b082a199c16f8285007e2a5c03485a109321cac02d8a5f028613144448a3f12d2259c13b88df07fa230c0fd86ff0b9a008c0c1827100e604c2034ca970932175427a833500ee09dc45288e8807f126404b806900da041c01f89330b25077e49687b8828b37b4334828f0289071e410882303c206e40ae4191866a0ecc465415d8f1e0c2a0a6ca9b11da08c44b1414b82fe23920a2ca350f01049638781d2821f18d415140ad8fc216ca036c811124e05740a4806d11ba2152036c8dd0ee628da034c7db0b4205a44044027804e085c46b403980722a6a027cd0f0ea633041a740398072080c0ef84150b42249c40880970fb6078c42b8107007e164c13d82bf0c7206f201cc49d143a1c8c20a80ad082a034410181df082a1684163806d152e297c15a849d143a13d43918a8b08da096401c86090d9e1b2435a85c100d217540438a8d0c721a8c13589f907ca1bc4095810704ca0a6201cc723066a127420a846d04b2080c2d082c714be13d415a8a1d00b6171401c83610006052c0ae814d02922164496892304b6013c08787e7025604941328261067d043e20a84f5056a0d8452f83350e461034027810f0fce0f9410e89970baa1c340e38a6b151900e639181a50b8a1c2c2f5808d028a094c52f8415056a127427a886d0ac208c40c4819100d200e4321821a815b2a3c3e589cf0da20e9c0568799041e203414d8560857b0ff444b846e85371fbc2da4299841e0bdc358426b8c72297c19a8a8b0fd21664237895f0fb20c5c1d94261955e2a3212dc7c70fbe1e2c2f2425994be10544fb842512ce280c4b482310312237c2e080690aca2562112c12b024a1f12034c05b0fca01a42ea8a8c84371b043c289f908dd01b603681df00b62a3c36887cb01f624845468143151e297c4b389690d02237c10c87b10d2605f2101c7970bd101b603681438e46287452f821a80db10542498a9703be2a2c0a182b11242) (q (ReplayFast.packedGroup 6 0x202c3d7845f054d013e27e859680731f2c004883509820f9415e860500d500263e58731125e06640e18009073100b61fe8059027100a604f82a6801b1cc40068a9b0052297c016841b082a1abc2e38a990ef615da016c00d01a100a652f8a99001a2a6c398806f005a013c31c8029030e124c20a850c805301d401c8989143a2a3c0c3850109260ad406886a70136233421e841b1362178430486c907ca08543d080a111960ec41c186a507660fec0e0844b090200a201cca9b00720032027c00d014601ba016ca8f001a2a6c03782b30a020ad40688419022d00a6131898f0a89003600687cb1356003454c86d1143a297c39888d90f9601dc04a80290c7e05b4340813f00d2171a014c00d00ee01bc546804f153228743988a5f11b2025428187cb0da2016c4e78a9b099a116c1fa87430d5e00a410c82e7005a2a3409980990276218c35b402d892600b40c1859c80ef053454640698eea16e2027c00d14c60004546804f152e1f2c54d873111b22a6450e86d1012a140c15a83fd00b20e0c04f805b0d26258a02dc2710f62251c31f813e809f025c006403f8a0613d418f400d94be2a3c01f800d11b900fe0068e9f0aea343c656884b0016191c54d87311a7238a46e18427007e393402d827d0c7215541168a9d06b201a4656873100b609f40378a8f007e18e40a487e5001a2a6c0de8d390aea343c425800b0c8e370c2138555045a2a741ac8e15090e38a454b84890cae393474683e31d7e0cd420a84f5106e309474f875509260ad44af886d0242062461c821b19f21e3468182a3157e013c6e580a90c1e38cc55b8e45105625b424288eb1d4e19e433d83510af61852034cee91d7e2a64746807502e6122455f8dcb0b5616fc01083e300d238540548e331c8a25b447585691d5e3ac43ab845715a6375c0e940698c721cc443e807700d1016e01f8e4d1a7215d46878cad1096002c3238dc3084e2a3c3aa8e291876049c12a8a790aaa159c55f8a9d0be6372c2d585bf0042016c54b8e15091202a47198e4501823ba475f8451105622ac3078cf90ea50306546800d1536105425382310ba9016e54c8a8d007e003439886310b42206431f8641029a067201fc03f00de2a6c0068a97066223041f982e101821efa01fca990c62003407a402f8d9e1bb42da400d951e0034241806f007a052c531802f09721f4454d849300021cc402d8a970d4a18e40a48869115a0ad403c841b08321abc54c8577131200fc37380ed07f605bc15d81770a65016e398887d05a61abc28c402f951e01bc0068a63029620dc54d82d9005e2a5c16b894908320f5c01e82750c7205241b2402f801a0b645318a8f15361cc44a4887d0d5d003669c8cad1096298c398814b04fa19fc2aa822d153a370c1ac8837184a1f940008ee91536124c2ba8d0f1c52158c0178a971c2a122424386571d7e04f454d8a8f14c600040a587e5106e01bc31c814909261cc42b1802f15fa0f0428d851307960f1454c8dc31a7232b413e8173157e372c54b84891c5238544258555045a2a740548e330cfe0d642438657001a28741dd8ee91a1e0ad4009890119820634086870d00b62c2c20d80a51372277202dca8f1d1a2a6475f87e51d3e1d5465684930b2211f461c8dc3184a375c1648ddf00b62c2c2d38171014a19f410287f50c062a141c98e1d02b2168c06c418d856a287439886e7130202540528904827b39340b98abf1b9602a47198e4508a220ac455860f151e1d546568cc1060633e43a940db856a140c373899904d1004e15a86af141e140c37389a70219003650e8a970e6204f40068493056a016418d80230026043441d80db0986106c418417399f2340a017c6390002298c398897d10fa0ed403b89270a061abc0c78b01122215ac15a89a7088a0f14017414b95362a344278d39195a212c61d82550cfe15541168a9d1b860d640008ee914c63a7c5478755153638a40938a79157e372c34e85bf0042052c54b8e15091202a47198e451d7e2a64746830902e62a6c39d8a8c82e739344b6845111d620ac75386790e263adc7578eb10eae115c5698a851bae377a0a5ca630e622a340008a9b10fa0ed454c844712d2237c4ae880a80d72a343d8892f0b16016403541478e461f9435e41279876330455e4121866a13d402c83fd028e255447483870242049c0a58a8682a3295c0ef41498e461f94351413f9532273c37a86f70e8501be5458a5f00de20dc546406f8e622a6c52f813f151618ac3e688d9125e01bc39d84be827f297c5458a8f0e621f3423b82711536124c2a0892f0c5605243d7813e829320dc546413f87fa016415a849310160c444b189750ad6027c43189890d5904c633680e70ae501ce3ac871f00e5041649f8923122d040e545861d0206041208bc3f305c60a7a05dc3e30596340c68b8dc3152e122470a8e9f153638a466083030ea61c3c6e580a91c663914228896d105623ac55b85691d5e3ac43ab84550ffe0a8c08b80ba821b0ad424e81530e7a0eca05dcc390525008671486610cae38cc2448e1301510036010801f00322a2c05d800c805700ac086409b81360e54465412b814a1ff2094c12913bd041e15a849d00b209b4083402585ba009208fc49d00b20ff44f487c90d3e14e408bc3fd13d210c2083c28d06da062426140c5931204fa03bc8850d1d) (ReplayFast.packedGroup 6 0x26e43f282c9056a04ac58540619c9a375c3cd84870cae0f8c02a8d0f0aea29cc74f8ebf0e1e04c202ac267030e11343708b0680330034547801300122a6c249826d082a1cc454c8a1d0836297c1da89b90d5e2a5c4c481b100aa008c2a1809902520e1421a828c8027002454d8419001a105c54680d504da00a2004c0611536297c54c8a1d0e62006436887cb0026002431c83390dee04fc04a82190a060ad43f881830b810026006800915362244546826d00d1018654d8a99143a006436887cb0026018452f8639067204fc10c823102f901860a68a8c80132a6c24980611532006400985a105de2874545862b0da2273c2c5888f125e0024377896909420a640ca85e080c31924006401980262a6c24982ef003100e63cb8474803303440068a9b0072224452f8013151e16843988071153201ac3558a970032011405081830fe50066656884b0016343c2ba86471b86006401c806b00de30e412a8555045a19340098a8f0b42003403886ab152e122470a8e4d1bae1f9454d8891048e297c3988a99143a124c74f8e8d1c5201dc656884b0016343c2ba86471b86006401c806b00de30e412a8555045a19340098a8f0b42003403886ab152e122470a8e4d15360ad454c8dd70fca054439884930eaa38a420483ff128a330455e8ebf14f2345c17a809b00c22a6a04dcee900e901de01380771dd23afc3798475090211f404d83ff060a245c0b8858f1bd624c4328867d090e1fd432b83e30ad223ac4b68e451c662aec51882f51a2e33e4681409b984a30e454b8a9b09261d5404d84fd09da056467c8a97091238a470a884b0016343c2ba86471b8609542aa822d0c9a154c68b82f506b2121c32b80ba81372a6c15a89a70716260c0a9407795360ad40b4849309ea08c428682db12be06240ae800303ba280c4fb876b02fa159447b4003800603740c883ff014a16ca03accf9117214fc3a9899d024901be0098a8f0b42003403886ab152e091c52f8a99029a01bc4c488a3016901be5478013153600341fe85a100e21aac54b87e50e62041a035c649001900e60688cad1096002c61182cb0aaa19146e1822d0c9a15d46878a8f0032297c01c82f31a2e0bd41ac87e500261684545892f15320074374800d00e2039434a882302a22a6c2498e9f0eaa3a3471482b500d61924006406b9c9a1aac2048e1507fe251466084871d7e29cc38781671dd2018627a83430d8100e600c87e500262a3c2d08a5f151624bc54c801d0dd21cc454d800d00e206a4083401d952e21f43724019801a2a6c546826d00c201a2009c0d11536124c54c800d0a4228743988527045e14ac00987cb0da2006431c854d00ea04fc37b8219112a02542cc850307fe0ad43f989a70706060c2ce830f0162015c06d40199532003429585210a4e004c00c82350a2a1474117806e803328743988a8b07ee18ac49785d3007212fc07c84a10db61dd404a401380d6003429385210e622a642958a8f00e201d454d8493143a08d428a851d045e0ad403787e500320b9c41a880b111a025428187f3134e10fc0c4818302ba028400e8895057a1814009401d8e62287441a80950a061f94340816d03ba211447e83b301590066006822f0a3a145411a806b00de1f9429385210e622a642958a8f00e201d42448cad10961d542ba8d0f15363a7c50e8e4d1dd208cc7468e290d56385475f80791b86006428184ed012a1bc403b87cd0f3a309413282cb10461554116801d1872330404d4077801a149c29585210e622a6450e80190a06025454d89b912d2259c4bf804509da2a3c03c822f0a3a145411a806b00de1f9415a807100ea124c0a8823304521f14112811d0a8221141d9801d00ee1f3c4bd83db07da0e241a080a502b62c2c3c1822311ea25143c8878b060e068c44688588093212c00586470c9a0b2c56982a30ca2154c2438d170cae0bd4024409b9096002c323864d0596375c1818a791a2e0bd43cd8a31090e195c1f1866d0e263adc75388eb12da39147198abb0d520cb438781590c1501de3f2807103061d7c0528607116e1db42ce840907aa07c414a867d041900763d780768033003454780710a4e14ac117851d0a2a08d4035806f020a1f9454d82b50a421cc454c80750926287411987f3134e10fc0c4818302ba01dc050809b001a08d454785270a421cc454c852b00e201d454d87f3030602840c482b5087e269c117851d0a2a01bc24982290f8e1f343ce85f10146030400c801d00a227ec0df84650625026e04d8219097611a444a859d07fe004a060c7e5056a0ecc06e87e1057a27d43af40a38a4e14ac08281510a42287439888510aee0f94206826513960772050c333066e1db204dc7e50a421cc4295852700ea08bc0508681044a21141d9809a81431f94290873102ba149c295807502a228741178577147221141d987d90fc216cc3c381a703b9026e3ec87e10b5901de263896280df2a6c2498a8d005226bc0c1814107cd01ae547800d00e22a6c2498a990a42287439885270a560ad403582e7106a202c4468095151a140c08180e5063210fc34081dc80d72a6c15a800d0a4e1484038852b151624bc3988a9900ea124c0a88a1d046a08bc48a891713121504034884507fe251445b87e501ca0ecc05280790dce1e0c04a828f0e16203450c4029951a00a44b14069951a))) (q (ReplayFast.packedGroup 6 0x2404d8a8e8007243c1458aa304e218f416f82cf02ba000c3b5805c815b13ec11c40a789a2107c20e8aa2814b11ec40140a381860b94018409d9286264200ac49f0139002604a8001152a2a6c27a80090462148420a88c70b821bcc3a3801506960b9c49382b7127209fa004ca9b082a0022050c1e707f20eca04ec26f1495011e54b81190fd60dc2004c0091531010e08c83ed064e088a004ca9b00022a5424e800905ce011a004c0d10e522a6c27a8269031212742b0895f056a000454a8a1d152e0cd405080950a42137c3a589cf121e138c138826f04be0574004809d12ae010a004c6d109ba00241aa40478a4211b2004c4390011010e24e83ff12861f641a980dd10be0d8c0288311032e011c02188e70211028654d8001152a2ba4103820902f9027650189fd12d2259c3da89128127024c165409b8a42081c104839108421df2004c009116902663f187ed155100de54a8209040e148401b837d144200f4210890b039e08fa04bca8902aa242204ac001151a2a5413680b907461484388820909a20e42000c0011531020e1f1808281271d7428240838e2a19b44b6806b14760b4475b808281131c541f1896d0cda28ec0358eb705f6020e2a8806080f70cec754407791d619ba03ace330cc101c67198e468017002c323406f80161912035cee90ab101a6774861a80c33ba430c405d83ba2a6202dc50314cd015619880a6809f123c027405384aa038201fc0ff152100ae3128622805301ec54840278e6a16c2011c2cb0aa5006628587a2801b121c32f400987561042000c001000a002428f845880132a6c0028001118e1162000c001000a2a34490400180020ab454d400194be001422c8001151a2c5c0028723151a1f942fc80188003001422c8a9b082a0024333800d000a116400486670e4600a452f81f51a72001422c80090d72370c75f8a9b0046105474f84991bae01643e187231a1e33043aa81511c9a009c656827d109615541168a9d06b228c451f80011112050c49085a11146259c4b48c3b1d1a309446f8ad7015e122c48a86ab0b323734402806d124638544a0839b0b7e387471a82a90cc625b418488eb0cda3a9c75b8551092a0b44479853d1d663a8c74884850ec2293c6f68ad3028a19a41478123117e0922014ca97144e20444398a1711c62a6c11883fd069200fc4b182b5013e0e32013ca9b00121c8c002845914be1f2c3688a1d102e06cc02d8632801b148400682df0de5006654d886d11921d7a004c00508b22a3c04b8a97004e0064004402780022a3c3e586d101f6001401386f50ab6297c3b8800900b22a6c35d802b14be00145478a9b0f961b4407d86f50ab61c8c1e4817d043200a2015c0530f6609b41df802a80a71c8c5478a5f0f961b4407d80050b9a18fc014ca3f0ff1009e52f8005151e1f2c39180ef139e1b440b0800900b22a6c24c8027151e00243e58a5f000a1c8c077854d00b22a6c13886930051009e2dc87d304da01ec06f818909a6009a00cca9b00a60062024ca8f0b121c1200cc59b013a0062015c717149206240528027947e1dfa00cca9b0d420ac40fb401383d211ca007c17f13b500260028a8d128600240a3812f001d0036290873e80132a3431c8282800b002454d8013000a1f943e5873114be0a843c986ae800b32b44258005184a0b2c2aa8019001a002454d84150e62106c52f83b5152e224420b8419151e1db4040822d001619142ba8d0f0056004c54c8a1d13721abc4c487e5004e0ad40248cf91a06345c17a832900e2091c043824100c620f40858dc300aa393474f84891c2a3ba47468e291bae1e6c24388af0102343c15a8e4d0aea12244c482471c52090467c80631a061c8441e83811a2e0ff417a817114623afc0304049810e2a3c123889100e2124c115826f04be181c35f88990fb2044c3d483930d4a0ecc2798088805700640068a9b1122002420a873114be1abc4c48233082e1064547876d0106106c1da8a97010e08bc00282470926375c2a0802b009201a46e140498032003454d88910466002420a87310836297c1da8a97082e1064547876d0c0e0294656884b000a30941658555010208b468786af1312020c235809318723afc230822f00aa393454c8a1d1d3e004c3f28575091238544dc824700e23ba474684931c52150401581bf1512017402486bf031615e2034c3df13b50156004841b153610543988a5f076a2a5c006874b003100160048a9b082a1cc420d8a5f076a2a5c24486af1312385454c8a1d13720034656884b00162a3c3aa8ee9082e10647148cc104fa15543228005001a002454d84150e62297c20d83b5152e1d2c00c40059c9a375c08f80551872343c1168abd0aea29e475f8d17026e0ca40348013001a2a6c0048419082e2a3c20d841514be2a6450e873113720ed454b86af131201c402a87e5003222443b6811f056a124c117823308c221142a0845d01060ecc05281bf0fb20c042d9800503162ac2034c8dd1b8601d2030c7f5040a163200cccad1096308c165855500262a2c41680191872154c2b3800b0c8a2a3c3aa800d00e2002454d84150e62297c3578cc10a9e04dc194841b076a2a5c24489891c2a2a6450e89b91dd23a3420b84191c52040c072882300c2002454d84150e62106c52f83b5152e004c547800d00e21abc4808a99143a) (q (ReplayFast.packedGroup 6 0x5fc0ea40a184be0282070ca93143a00fc3958a910c92106c51f83a881bb2b943ca873881b3192c06a40d781ae282205ac889147e03bc2db80b4805728743988a5f125e2224070816d085e283c469802a81072b24340403f952200fc0418a93000a116454c403f807e2a4a06bcb5f141d035643e80e10e49033e2938470819732ac54780a9157603e405740238046345a013c889151624bc54c8a1d01ca10dc48683470202294c52c82e71066009c26087330d920ea42f08a2d1536124451b864f034a20fc1078a3309fd0306394883509820f940158a0f0a0612b2033c61f0ef222c201fca9901062a5401f8067011328740604067810600fc5458a9911122a545488a1d0e5228fc1d48a9b08361dac17f80f505be0d1c546809501a900fe54d8a950112017454a8a910112099c54589d5116208f412985011522061c5458a99125e287415682b5093a2a34072821101962a4454a8267030e076401f82b50a0206ac26b881d026a0c3403340cb951e273c05689a080bb1404548818715162a644978a1d021a0ab454680e500ba2a2c548810d15320ab454682670f2a0ad40778501030e00744978a1d01d21b8425f80cb106a1ccc067846102ad033e17385010b7a12dc4bc80c5160d017654787d7139e05d4068805d01ed032e49786e90fb21022056c43d00bb106c02e40899522124c69d8dc31846139466080930aaa01bc213822d153a0d6475f808315162a5454c801d1d1a0ad404480ef0a4e145428e8e4d015a2a545488493151600740368029012a0ff40d883b301a6258a056ca8f195602b4014809500b20ff413680a101a6167418740ad95161f5c74f801d125e370c6118a8d187220b430f80e507ba08440118e1510462afc05640899a76370c61184e515223304049855500de109c1168a9d06b23afc54a8a991d1a020c0448a9109263afc041872915162a5454c801d143a3a3469d80d70042025406a82df0f5902265478cab0112393406c80950e22032c06789790b81036654587d71d3e00742448e29125e370c6118a8d187220b430f80e507ba08440118e1510462afc06c40d3866e2b2a036ca910eaa2a542938e4d01de3a7c69d8dc31846139466080930aaa01bc213822d153a0d64545801d151a30e406f882d0c3e039443c8dd7023a2afc5188dcb01ba377c036803681132a6454789cf0da22a2c2c587d7125e287446080d308362a342338117059900867268a910eaa3a7c6e18c2309ca3304049855500de109c1168a9d06b22a2c00e84891c522a3461c80df105a187c0728879023a375c55f8a311b9603746ef802100da022206bc243056a2a5446083f305c2106c06b8839103a0ea411b84810a0609bc54f411d9042208c02888450f1e0624138876681ef2a6c15a849d087903a654881870a0203da041c0e90106297a089c49903d9042e545892f153210dc1a380e504220b9c260820f146e203432740e981d22a4408540e995162a4c08980e8822f2a3c54c85e1139e067a074c11d0106045c04189eb023a2a2c5008525152a1294129850f152627f449780e90e222a4208bc525022e2a42074ca991516188406780cb01d1045e54a87110b42033c06584f881d303a427c8169022d0476549808313fe2a2c546860513e627f450089eb0a4a047408f8a99125e187c26086870d92083c0d28a9b082a071208fca8b1526020c29289eb140227cc546811d13fa24bc30f8687022e05a420a8a9a823b1bc4138899e822f2a64358820f101a06d200cc1630031035606a8a9480db2a34687877700da385456d83dd1959044e394853f1531035606a826d046d0446714848905110436310861f0571020e041810c804f2a2c49780270d0a130427f86c9108620fc445410d9522042e54d818710d903a60748a8a82132874444893d0222038434040839532043454a8a910a42042c549810d152204240418a9a82172a3438880cf019613e41c880951535020e5458a1d152a1484497841504060bfc49c8729151624bc30f80e50bfa27e4436808302150436545810915262a443918005111224f451f80e10ff22a62074c5870dde084c074410b80ba0b6a084c51f0fee2a6a083ca8b0ba6102a081c6170ec903fe244898481f7122432f40519522078402881d481f31d644ce40ad815202b207bc51103b103be29582aa81db095c03740e181f203dc314856e81bf308c4b98a8a81bb2b742df8323101d036e70a8abb006d036624380a90042022203dce9100f6036403582fb104e018206cc6771d3d030639480b48177224c22340b5911228fc4bf40b1947e21da056c487006f38a42448036814f2a5c045839506e1028e0bf805a80770c8401d40438fd6010a04dc061105d025613687ae8107062440040378cae020a019ca9b02fe115c1f34009851e0972001c00300022a540048a8f0a4200dc01980a2806f1084211809a8007000454a852105fe00040048a8f152a091c19287290006287c43e8037012a2a6c27a85e90952124c3cb82e915322044493816314fa24e42fe886500322ab44f9821f0bda1e3c24d81c90f0100de54a8037151d026e0568a94806f00dc25a890f039a0bba001c001152a148454d84f50002002454780a704620ad413482db134e062454c8009151e000454a82b5048e0c9439484f5152e0cd426a8095143a080c0018001152a) (ReplayFast.packedGroup 6 0x13c3d784990e820dec125803f01a5022e1ef808b072a1edc49b8a0e80bb28fc02e40838e5228fc44480b512ae017203bc1ef01de2372034ca3b00ee01a2030c4891c5203c4067896d06b629dc030406b87c619b4067806b12da02b441740619c5e212404480ef00c101a60418069013502be53a808880c32a9433b806b00c20b42044caa50cee01ac17d806180c20224746874e815b018451d8082813b024c161404d816e25da010c9a5030900160108a9b000a0b4c25880050a4a2a2c0268a8d0a4220dc5494095867a125c6e6828081272a44309818081133ae443740699d6e01a2041ceb710dd01ee6e6869c80d73afc0354075890e01d2037cadd0cad01b6329865680cf0f1c70f40658bae2a2a02bc09d151901564b28a90809b2a6c0108085152100165498a91153201940778a8b009a1cc40028a9b0042287426784930836259c169894908e62a3c3cb86d100ae1cc437b805480af15fc02b4065809a1cc40028a9b00421cbc1698a91092611b2026ca99000a013454d84911526222451f80ef0042246402ec7290875015e3998054809b2a6c0108a91010a00140268a8b121a2a3202ac7d70166174c2a44053947e1ca406b404d95262a540028021147e2a4429382d90c2214ec54c402585a6120c40f84b710a100165488025000a2a4a012c025152500ae7578eb10eae136a014c44b044d009654c802b01de2a545488a9b0042124c2af82ef082e0094014802515362a44249802b004203bc026872b151625ba026c8db151d00a64cd80ef15360f74547802105a6207a012ca9b1522124c010802b01de2a5417784170abe00941d68a9100522a3c5458025152a00ac07780670042255c4e7846715162a3454786d10fae28743948ae701ca162c08b820e80532a6c5488493004200ac07788da804b2a5c54d8a910926008401580ef152a255c50e872b16b6233c01282b505a60ff402c8029063a0e0a012cd3b184613945488cc101261554037805519560c0c5478a8b1872014c2b38a9d05222a6c54a802b092600840778957009a2a3441686d10fae39343958a970912385417784171d7e287471489cf01ba119c6878abf15ce17cc366848715ae195c6e6869d0dd6033c01283a513c1015654d8021152200ac077849311b501363958a97004203bc50e8a8b049e0b6402a8a8f146e2a343eb86d108ce0d5447d817903421614166403780b60d52015c72915222a6c01080851a76308c2728a911982024c2aa806f00562a3c3aa8cad060629e42b38a9d05222a6c0108a95049e39342498ebf1d3e2a2c5468c39105a187c0578dd70f360394110832311b601e402e8add15323a3420d801d023a0ed406d402b95362a4454a802b004234ec0428036807f01345484037951624bc7268a911536124c75f8c2309ca3304049855500de3a7c5468c3901be20b41ee84070c3e21e46eb8a971c2a17640728567056a2a7454c8e8d07e20a443cd8a1d1046121c01b80e7157e14040c380ad01a100ae54587d70b16124c010824f05b2149c30886f30ba213bc1f8846700220d54357841705fa21340cf8989019a1a0a012c96d06b60092013ca1d0d020ea2012ce8d00f50086010803f1526009c5458a8f0fae1cac1788a98804300940138a930042189c54587cd0bbe24d401f872b153218ac0af8a27025900965498021000a2a42010c03f152a00840ff81fd0b3a00942958a9b15221eb406e4025804e00fc100887d15322a4c50f8a910e561724044805d1535008654a80571536009c54c881100ca2a4424c8a95152600fc3958a8b004202c449e808314f500865498a8b1532009c012887d10a6019475f801d1d1a2a542958a91093234ec0108397012a0ff4069859d0055009654c8a931516009400e4065952a2a6c01f8a8b0e562a4c0138065040e0824290817c80cb2a4450f8a9910222a6c15a8065143e0b84293887d0b91019606c80d510fa221c07e80c0804f009c032803f099501960368065152a2a2c06582e705c2101452f40cb95221264013803f08da1342036c06515262a540028a9080cb009c02bc03f0412081c57484d10b3a26d4548402b80b20ff414e402795362a445458a9300ae2a640158a95143a00fc395802704da18cc0368a91153200ac54a826d0c66025424c8a1d0e56032c0448a3f02120ea420d8a7b072206ac032823a81972a5c1fe86a501a6258a036ca8f0b16273c36887d7052e01240f280f3101a0bdc38e402795162a445498a9900ae00ac54a8d3b1846139466080930aaa01bc24c8a1d1d1a24bc7268e15152e370c5468c3901be20b430f80e510f2375c2b3864d153a0d64518848701962a2c02b8a9115262a640158a9509323a34013808900ba3afc03640279522015c5468499007e009c07081fd03fe03742ce87ac81c32a445498a991d1a001469d8ebf0041032e547858b049a1f5c48381751d7e041c34586891046032c74f80fb07c619b4035882f00c2154475b8a3b12da033c444890d02022964340860d0246022408540cf9c52122438a402b80560012013ca8b0c3e2a644978a93007e1cac44481010bea1a0401340579532015c22c8a93000a2a4202bca971536009654a8a93007e0384293833105c2033c1e683d30922174415a83f3143a1cac54886490836105c1d485030f760e0400a806303ce25e401280570766)))) (q (q (ReplayFast.packedGroup 6 0x32ac54d8009001a393424984730086370c17c847b15360b5c01a83df056a124c0288cc106460f7c70a848900061ca454d84931d3e00b461c850309da011404581590082000469d861304aa15544db8a9d0cfe1b447148003143a1ca42ba8d0f011a0e7c2ee8cf9184a1e3c38380bd00e6279c307809500f601842f9806c80830dc4023804103ce097c49240518fe605ec0c1899503ee021c1b4837101d60102021c02d187232ac54d80090006000469d8e9f1a1e15d42448a99001a184c12a8555136e2a7467c803280830dc40508046807f21f439687270235008e54c8a8f0da2002454d83f11956000c0068a1d0e52124c00086f3103a174420d841709f60ea400883eb0a0610e400a803f1b860f7c05280350b5e11fc4ca808706d60dc4075838f048a008a01fce151536000469d802d1872184c12a8555136e2a7424485751a1e3a7c0018cf90065008e365823a801b1ca4444805d016a106c379400980062a6450e8e8d15360ad42448575005a30e43098d0f00161ca472684931d3e2a340008d3b05ce0b4c1728dc3084e00242ce8979043a060c3f984410a060ea44b387b5001a010c67c8257045a2a741ac80230a562634024810507ca38540198cad049a273c2c18cc101261c1c4f3804b1d621d5c44f8315023a271c4b8809902c6078c027402385a6370c2ba802d1872184c687800b000234ec21380090b3a2a6c0218cf904ae08b454e8359048e00347148a8d043a2a640018729143a0b944bc81830fe6140c1d4896709da13f424982b508820b9c74684891c9a3a7c23a803901c612040ac80411c2a249c3938811007e29f410586d303a232b45238dd715a63094518806f004602f41f189e70c1e1d6c52780f100ce033c08880ae80832a6c172800912f216740c187f309da010c24084fd09260ad422080e305a6370c2ba802d1872184c687800b000234ec2138cf904ae08b454e8359001a000c74684891c9a3a7c01988a10082006c00f8a890096279c3838cc10125010624482d31b8615d40168c390c26343c00580011a76109c12b822d153a0d647468a9b09263a7c0018cc100a2075c0ea80930766097c3658307061a1c1c3f5822313ce053c020804a809f216c47a81648087003454d80090b3a08742ba802d1872184c68780011a760b4c6e182e70006122474f8a8d151e32ac12a8555136e2a7401f8e1519f200ca01fca990da2273c49387270a8e18ba006c02d151a00242ce821d1532000c3948a1d15360b944bc81830fe6140c1d489670f6a13b427e8493056a11042ba8c390c26343c00580011a760b4c6e1842705ce3a342448e4d1d3e22244a185f9068e02d448d8951184a11d4493892301c638546608cf9001a01f404782710ae20752006c09d01261c1c11682f513ce0d6401f80a9090200340ac83e3069e0154307802101fe25b4034889f062a047404c8056807f30e4309800b084e0d6465582551d1a1c1c4f380a9001a0f8c01f400999f20022013cc3919820272004c0011536000c54c8009004e00b454682e7009238542ba8c390c26343c0058d3b05a6370c2138e8d0912393474f8257045a2a741ac8cc101261c1c4f3804b1d5e3ac43ab845715a6122471482e7009238541698dc30c26002c2138359131639344d980611bae1d6a020c25f1d5e3ac429180971512114c02140338c26002c213835904aa3a3454c8e4d0e0e279c02c40279112014a004c337010e02fc10c82e700062a6450e8a9b056a12243948493005a2a34000852b16b62964004841b08c60ea4467805d002a01ac123828b1326018c4658251107a0e54352840901221784020801b0145002605f80010a56296419b821915360ad4244849308ea00e4004852b1536124c23a82d31b8615d40168c390c26343c00580011a76109c67c8257045a2a741ac800316b60cdc043821905ce2a6450e8e8d056a12243948e4d1d3e2a3451f894300ba0d1c0138969184a18dc2fd87ab19823854049870713ce02a400683e3009e2a3c01f86d10066269c38e837909b1002602f800880830e3c1c982b5076601041f087eb08220caa035ca99151e273c004405f85161e244c9848108fa018c13781190712232c1f684ed09e500261698dc30aea00b461c86131a1e002c0008d3b084e33e412b822d153a0d641738e8d1532393474f8a9b00062a3c65582550e0e279c02f8a990da21cb4004862e80bf385402cc04b1d5e3ac43ab845715a638a412a870713ce26cc309800b084e0d640378e4d00c2375c3ad404f817e091c145878900be09c416a81af03720b3a01fcc3901261c1c4f38e8d15322a34655803f0c1e008407f896d011201a4081875706ee0a8c162403f987232ac55e81cb007d012e714898b015201aa021c25f00861b2a024c87d14fd00fe61c8a8d0ea6043c02a402d807e000c394802d00021cdc05a8a98807f000c394802d147e22241368001151e2a6404180b500ba035c4b487411536106c5298a5904a614dc37982ff051e2a3c54c89cf0da2287431987af0b3a012410c870b0e8620344c34009924e09342c182790e0222a4004402d84da0ff4001872900022a6450e8a9b0f5e0ad401685030706027c4b1402d84da0ff402782b50f5e18cc3e980b9005a016424c83a9083625a404d8515131a00fc1f280d3042a16740fb831b054a012a04dc26d07fa) (q (ReplayFast.packedGroup 5 0x124c7268cf90bfa003405f80c312f200e42e084ab03061b4c221400f85ce130451b876b0c9d003652c8a531b8634ec00e8c2509ca03b421382570d66002c65682cb14822a741ac8a8f1d1a2a5c50f887d0cea1b7449388111d3e2a6c39485751c26123411d8d0f04e21c1c4f380a9001a106c02e83a9003238a451789cb00ea1a6c1f180bd0c1e0084717807112da01a40158088801b2a5c4088a1f08ea00e40cd84ab13e200ba005ca9710fa1cb426080aa80131d2c54d80090a0202040c382670f2a1e82004c0030e522a6c24982b515322874004800d001e091c0058dc307be00d40128949007a1d1400b887d1312106c4dc80bf010e0ea408a860115e2276c03f817f07e200da005c00f048e00240018a99143a2a6c15a8729092600b454680010016004420d8419082e0ea427d801b1c2a21f44938727102201dc4288113146e1e24327886504e2130400a80188037000c54c8a9b000234ec0168c390c26002c65682550aaa26dc54e8009001a12242ba8d0f1d3e33e40194015843e05740c4805a8023002454c80030e5200b454689b50a56004470a887d0e4e0ed44b4811a80232a6c0048a99000234ec0168c390c26002c65682550aaa26dc54e8003001a12242ba8d0f1d3e33e4019400b801e000c54d8a990012003450e8729005a2a3400080110a5600fc70a8003005a000454d87291532287400483f11d1a0ad472684931a76005420d83a906aa009c1168a9d0016006c00f80a2801700b461c8cc101262a6c001800d0aea343c0008d3b0016279c67c8706801715d40168c390c26343c00580011a76109c1ac80031d3e008a00aca9b056a124c00a817b153615d40168c390c26343c00580011a76109c660809d045a2a741ac80930012000c54c800d1d1a393474f802313ce33e43834023891238a44c589b300961d5c56980611bae1d6a00ac575005a30e43098d0f0016000469d8427198202741168a9d06b2024c0078a9b0926002403c800315321ca450e800d002214ac05d83f1049a3a342448e4d1d3e2a3428189b9131a25a444a87b5041613040828583002a012c4f38cf90e0d00565468eaf1d621d5c44f8315023a271c4b8809903c6013c13c401189261bcc40e876b0ba220e43d6848103760ea427d8aa30062140c4c98979132a005408c8aa0801f000c54d8a990012003450e82b50e5215d468784931d3e00b461c8613151a000469d8a8f19560fc412a8555136e2a74011852b007e010420d84610832105c1d4801106aa031421c80431b860f7c01d85af014e021c007805a808738542448cf900650106001802d151a2a3c011852b007e385454c85150a3a) (ReplayFast.packedGroup 3 0x1ca40048a9710fa287c00380031532002454b895711a1001e0128a8e80072a640018a9b09263a7c0048a9710fa393467c8729143e384c0008d3b1b8600742738811124e1acc36e8675184a0234272825701da109c746800b151e32b412387550596290454e8359001a14ac28e8515016a21444c680bb033a38a44b48a39145e20d440d811b019224740b58a8d05d621041ff81b710122b5442e826d009a21d44e589cd01521fd45548075000e0f8c034896d0e2a07cc1d08665073a21c4014400d80122a643598a9710222a6c249800f0002000c0048a990d662a5c43e8a1f00162a3c39b8c39151a091c49388111536))) (q (ReplayFast.packedGroup 2 0x91c0078007083600641708a36800f124c29385910de62b541dc806480071ca40048a97143e21f454d800300222a640048a97143e1ca4368887d000e21444b48a9b0a561abc249800d05ce004c54b8a1f0d6620d43a1400d8012000c0038a9b0a560032008c025151d003654b8049010a2a32003c0031536) (q (ReplayFast.packedGroup 1 0x2a440048a971532000c293800712ae2a6c12788d1151d001e54d849300122a5c54c88110006031c2938a1f10fa007427389270d661b74046800b151e) (ReplayFast.packedGroup 0 0x549800500062a540008a908007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044008006000008040000000000000000810008080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044008006000008040000000000000000810008080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044008006000008040000000000000000810008080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 87, 100, 107, 174, 183, 205, 206, 219, 230, 234, 243] 0x8044008006000008040000000000000000810008080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

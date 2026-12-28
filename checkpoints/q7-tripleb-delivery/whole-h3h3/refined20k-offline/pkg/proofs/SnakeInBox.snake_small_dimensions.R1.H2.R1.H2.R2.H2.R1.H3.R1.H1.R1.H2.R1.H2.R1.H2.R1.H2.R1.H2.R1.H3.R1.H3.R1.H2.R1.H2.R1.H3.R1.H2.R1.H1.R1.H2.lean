import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1478de)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc576)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436851) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2b7)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15b6af292)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1816fb2a8)) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1696cb594)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe619431823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x156ea6290)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0x10316d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a6ed2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3584)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x104147) (leaf 0x114a27)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69853)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc78881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1e22c456831)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16f6d729e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1546a128e)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1776e72a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1a432845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63746d89b)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4294)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1857032aa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a452825) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1498e2)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17def42a6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1686c929a)) (leaf 0x17a2d452835)) (.fork (leaf 0xd619431843) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x160eba296)) (leaf 0x1762d459833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11718f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1508f0)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1d432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e195) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x79072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15369f28e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1722d459895)) (.fork (leaf 0x1021842e859) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224446889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3346588d)) (.fork (leaf 0xee1d439863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2bb)) (leaf 0x1161bf)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14a8e4)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15587a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xf21d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0x13224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4f01e)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x157ea8290)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x19222424809))) (.fork (.fork (leaf 0x104131) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x153876)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1141df)) (.fork (leaf 0x1722844c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4586)) (leaf 0x1722d44a835)) (.fork (leaf 0xce19431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f636c6989b)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f478881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1762d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x11318f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1161a5) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19a32462845)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17e2844f89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15623445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x73066)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1488e0)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152874)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x164ec2582)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc31853) (leaf 0x121812))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15e6b5294)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b899)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde19c23827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x10d1ab) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14f86e)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15a6ad292)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x168eca592)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x104169) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109153) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b434865) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152e9e28e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1518f2)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd296)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1021842f821) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14224446889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c436831) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2b9)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe21a433865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(start h 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14a864)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x181efc2a8)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14e86c)) (leaf 0x16a2944a835)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1576a7290)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17aeee2a4)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644a889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4298)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c698cb)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15eeb656a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239471865)) (.fork (leaf 0x17627c4d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16fed829e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x72064)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 49 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148860)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1776e75cc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432845) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1422644b889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10a175) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15deb4566)) (leaf 0x1822c456831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e234466851)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16ced229c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x159eac292)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x168eca29a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xd619431823) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c631461883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235462895)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da344668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0x115195) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153ea028e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2744888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x176ee65ca)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be36c6789f)) (.fork (leaf 0x10d197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d42a835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c868)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e851) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xd219c32849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 46 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15d6b3294)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x15224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5602c)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149862)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1538f6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14d8ea)) (leaf 0x17a2d452895)) (.fork (leaf 0xe61ac32863) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a625449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b8e6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646a859)) (.fork (leaf 0x11518f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150870)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x13623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1566a5290)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1528f4)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39857) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xd619c32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5568)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1887092ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x10f1ab) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14f8ee)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1922a444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15aeae292)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1548f8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb29a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xe619431843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23746d89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1b435863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x161ebc296)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10aa13) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da334658c5)) (.fork (leaf 0x1021c436869) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2b5)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x173ee02a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d44ab424f993a1c72125c3290495093622784f4849723f45f9424997ea2be466e8afc848f1a6c32f424587ba31b41ef42439016203c6024241a08e132c824423fa11a160c847423d969a13d211dc98d1942262a11bc21d0ac108d684e811b213d08ce4a1894d130d08ae3fd8cb70ff908a64c989951809089e4888bf4842b2f9c3e68cb70f95084e24b8c6d093108464c28ccd1305083647c8b851591082e15f8bea81df03bc5f7420985762faa0ffc9cd020d055e0ab876f17e507f61628bea83f711740bd41f982160784480898a83ef044441d875f0eb107d6411882903b907ce5f582d1044a0b020f8cbe90efa1fea0f7c40f081604220edc79503b507b65bf8b9d03c907ae43381e083d3227c4538c0483cf261c664898a83cb335c5bc41e3955e2ac408341e1932e264408541df8c12265c4ae41dd94360772077c0ef13de077650f810a83b71df4558875883b32fa44028cb50ffd075e1db83b50209075622e8aad17e503be5f789eb01de27ba0e9c3b1075e04120e8d0bb219505b60b68f10839b05b478741cb82da3c320e3c16d1e1506fe0b68f08823f047c70f41bd823e38720ddc11f1c3506e608f8e18836f047c70b413d827a38420d9c13d1c1d06c609e8e0c835f04f470541a5827a38220a0c1411be1068e0a08dee833f05046f6419d828237aa0cdc1411bd106560058de0831705746c4418782ba361a0c2c15d1b09060e0ae8d828303026c6b14145828a354a0bfc1451aa105660ac8d4482c705646a141379a6a058c09b8d2682fb058c691417b97ea2e9c4878af682f32fa44028ca1100505de3bd880282eb20243b287d282e71ccc39a8c0482e32fcc4798b09159905be7938f29122105b678280011e0d05ae4d289a91809057e08789b713a22fbc044808082b7356c6ae80978cea025c5f741419bca04446f3413d9c0a381c09cc1390efe05b45fa413982d62fa209acdf3188637d2099ce211c4604860ca81a317ce1e6c5f4411f9c26045470a409d9ba2373c6d18c3b1b49002e0058dcb1b71002e0b7809d02ba362c09d8d7d02b635a40a28d590266048409a8139027a047c00590c9218e33a2005c00b19ed047e08f8d04827b04f468741398272347209ac1351a5904860908d3c826705046a5409d82ba04ec04d814502b2367c6d08d8f1b1235e46bd8d6d1aca354c6a2815f026e04cc6928d271a42345404e8d1282bf34d4698815e82df057409d809b1b6a36dc6d18da502ca366c6c48d7b1ac6356c6128d5c82cb36946d18d8d186a363a0b1c1631a2204346894163826634520afc70117c905766bf81131b0104ee04d815b1acd026e0ae815f027604dc0998d371a7234c46928d271a42345404d8d1282bf05646a3415d828a35520adc15b02b205046a4415b828a355a0accd3f000635020a2cd4d021e353a0a0c121027634ea090c135024234aa09ac139026a346a09cc13d0272343209ec13d0282431c8628ce68283002c67a413d823e340a09dc121026e34a2090c1350242346209ac139026a342a09cc139027643148618ce48277002c6794139823e340209bc1210266345a090c1350242342209ac135026e430c8608ce2826f002c6784135823e33fa099c1211a0e04cc09a90bf217a337a09ac00b19d904ce08f8cfa8243048409990c1217e3382099c00b19dd048667e811f97be33e2005cbdb19d500260048c95001504760048c930015046e0048c91001504660048c8f0015045e0048c830015001e0048c6b001500160028c15000d04560028c13000d044e0028c11000d000e0028c0f000d00060008c0d000504460008c0b0005043e0008c09000504360008c070005042e5f08bdd180104265ef8bdb17fd041e5ee8be117f904165ed8bdf17f5040e0058bd9001104060058bd7001103fe0058bd5001103f60058bd1001103ee5d8800a81f32a6c00540f7924a001a07ac923000d03ce490800681e3247c00340ef923a001a076c919000d03a648a800681cf244c00340dd91b2000a06dc8d700050366468800a81ab233400540d18f16001a067c787000d03363c2800681971e0c00340c58f02001a061c697000d03063498006817f1a3c00340bb8d1a001a05cc68b000d02de3448006816b196400140b38c9a001a058c64b000d02be3248006815b191c00340ab8c86001a053c641000d028e31e8006814318ec003409d8be6000a04dc5f1000501fe00385ef000901f600385ed000901ee00385eb000901e600385e9000901de00385e7000901d600385e5000901ce00185e3000101c600185e1000101be00185df000101b600185dd000101ae00185db000101a600185d90001019e00485d30015019629d800880c7110c004406186ba001202fc3530009017618e800080b70c6c00040598632000202bc3170001015618a800080a70c440004051861e0002027c30d000101360bc8004809705d40024047826a000201fc0bb000900f605b8004806f02d4002403581660012019c0b1000900c60568004805f02ac002402d80fe0002015c07b000100a60368004804f01ac002402580d20012011c061000900860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6e40d7819d1bf1058e0998e2682b7060c18c815b02fe058c0be832887ab11a45fa845d154e2fca1e9d06d032a41ba18acaab0ec620ec1bd42ff95222f9206ccbe517d222cc38c80d90ff90bf600089331212238a17dcbeb032604f2076cbe9101203b20a4c001062904fe0888455029204fa0a6c289029a0bfc17e42a7821e02940404251821e0bea0a7cbf30992053a0fdc2a717d1076e22781fa82eb05d45f341858222076a07ac0f101ea061412842c197d60a6c62982c084d72ac413540bd822602f21e8c7ff17d10f3e4028be8879b12d45fa43cb8faa2f9a1e4c3d917dd0f1e00088e2878b2b2c5f943c396022fd21e0cafb17e9046e08d8bb2877f2bdc5fa43bd95fe2fd208ec11d0b9503960728be287771b945f143b98dc62f8a1d9c9ed17dd0c7e000831e876327bc5f743af8006193a1d2c111027d0e8e1eb8bee87430f6c5f7439f87ba2fba1cec3df17dd0e6608a8792872f043c04040df81be2f8a070c0e117c5038e0718be28073043401c439394b22fc21b2c00506c90e4625b8bf4871f12fc5fa438d897a2fd21c5c4bb17e9073e0e78be6871313f45fb438789ee2fda1c2c4fb17ed0dfe27c8bf686f704443ac437989fe2fda1bbcacd17e50dd65678bf286e71f445f343718fa62f9a1b7c7cd17cd0db65688bf286d72b1c5f9436385822faa161c2c317d50d8638d8be486bf043c32f435d8e3e2f921adc71517c90d6638e8be486af1c5c5f2419f8e322f920c2cccf12b90116022860f17cd05660cf81851bb2376c04e8be51b7236fc6d4815906ab36346c786bf17e106160c28db885473f341518fce839307245f3435386ce0da408243519cb2204472d420d841a2fca1a7c45b02090d2e086892d0c4617ea0bbcbe9101205da19dcbe903b2032c406810a86530ca46994185830a370a0ccc19921250ce60cc909082b7056c6af4319863235ba19bc7fd17d10cd612c8c4504b90cce5fb8509032a113c27e43319f9a28847e7432f97d218945a182ba865b207c107810b000a0422195ceeb02823ba2189cebd1d323a82184cf7b13323df217bc001074e0c520cacb470a462fd20c3c349097d06063388a7302cb0784189810a82bb2e0c5bf8c0482af287450c8c0482ab2fac0c982cf058505060a088bd17c9050617b8bea827b2fac16a829a815702ac0588956827712e45fa41358a620c2208fc10d0bf5034e0aa815717cd026e7bd83a51ef9002e09a832b023e04f40a28e030282061c0c0800b013604ec0ae8de11bc605940ca8d8f1b1a37446e78d5b1aba034c3628be2832b358c6bd81951b1e37446b686f117c906566c48d751b0e36746d88db91b8d06060c08d97032a02746d64187832a02740c38db11b92002c6f1432b826638b209ace431c820cac71781351c610cae0a28dff036606f40d1c1331c5505160d1832b030a37240a281871b650cae6ef81851b8636e20c2c1451b5e36b40b28159826e364a0a2c1370302366209bc18506560cb40a28159065204da196c15b1ac10cae18c8d7086532f9469786291a61001e77b80071df10c8e79a80051e6d0c765f88f43126e3d1218dcbe51ffe2a44800423f847e2fcc8328b3920c508fe831821320c906660cc908f171242320cccbf3047d062e855811d2159002685980092169061e0c08d9d03160c6409d8d788303061c0cc815b0301066618c8d7482b7356c0ad8be3012a3572099ce21033238840998beb0f42388a0cccbe71c4606645fb416f9e5205bc5fa834d1e4d0c666b580a91ad90c5e0898108862b0d041b3831e81db1dec40040e797e603b40738ac6862723c44b0431192b6258430480e7021509e609c80a904f102ce5f487ff019602cc08540bb97ca02ec0618716861f0c34434822881972fa415d80cb0ffd0c36435886f03c10a060b0828086172e245f94309869212d2183c7cf17cd048609087a117d50c164dd8bf0819f2fa406280cf0ff90c0e5f2871901720c06392810a85ff309c12d42fd8512053412e428d8af60a3412c42fb843602020a1c2890432050c12e42f997e6142422c849285e7131c264810885df031c064810485db11c4237810485d7268c4d6810a85cf2fbc47c8a61136e2e1416e40b997ca1c6405c871485bb27ac5f742db8ade115c2b042d995922fca140c28905010b5e145810885a7411c5869048859307741fe82c59476290408542bf97e232bc52c42bd84ae308412d42138a162fda0a7c14f04250aee3fd8be885732fdc27e8c7509ed08de2cf8236856f2efc5f841d583aa0a5215ac82d105230120ffc9cf03fd0ace4978106856342542d49096847f4234847823f171a2fba157c803193a2002151ca311456042a01dc03b05450ab672f8e7485573ab41478eae854f1e540f842a397ca2f8c5f88a8704e50a8628f8294853f27cc5f74211921e2d14108429d977e2fc214dc2bd17d50a6657d8cc915fd0a5e5fb84f5190e13e2126cbf70a3e093214ac4f517ed046683b811920f109ce5f88a6904e50a4e63182bc852324ac52c42859f9a10447e74283a08e412458d8b1d021509fe08588f113e509ee7cf8fb484ef402c08b900c84e34264138427397e21a844958cd714b108d611a90a284e308d48504245848a2fba137cb07160a3012135c7950efa07da134cb171809099e5d18b9d1809094e57e8bf4849f093c38d425181e2)) (q (ReplayFast.packedGroup 6 0x41a27dca6b07250d861b080a306b513e64878b0284272ce410944f797ce2cdc3b682148427084c5f9422b84562fa204ccbe910121dec19b40838132020a27ac72f0e5a3012255c0b7095513b65fb81930a120e1a24dc1e10936042a258c1e1096113ae09c8178895f12bc4b044e9832a261a25ec99709790e6e1cd810882eb2f9c404876502ea326c1e5449f97d60bc424f44e79012042a102c80b07a1058e820841d0932413c8288241206a40ea05bc0bf016e0d5a09bce59040a396a04ec137013a058a272c0450c160382271c18b008a056a270cf591edd137e72c88271cb503968238b2d20910096072802501c1080672c82011cb5107e7e6841f1f9d101e2d3834907f6320420344dda05240ea26dce59103e396a26ac5710ac10b167e682c51f9d030614f80c105b9134e1a383cc898b23ac1e3422f845a08bc08242238442088c08244bf930e331c4c444bd8c122cfc24744bb9cb2205c72d44b997ea40dc1208415207e413c24c44b79e26092c78a442b9fe610ac7fa44b59e2623ec78a4497898a125a259c8f915a50dee3ad837a8963042c0b288f1095f326c4af44ad8c4a2f92255c0bb076112a65f48809079e0cdc090823c894f37446e784a5824e04b408444a382422f9a1cbcfc51fb1020e041839689433f647f5449f834208221a2c345063d12760f0810b1202263224dc8f312b9077e59b81de8933108418c82350656068c1388008892f130c60144958f2a1e6408344939d1a3a82247c95b19822572245c6250421121633889f481a30b64068836c86bb0d74654819e84ff23e4056c959015a2582077cbef01de0774338827e88f72fdc0c9847997ee142415c447797ca1c8c340836088db11b45fb44758d060d7a239cbe314e2182c5f18673114a0eea236c1a10a520a52166cbeb059a0ba41b1430b8b0a0c2a222cbef0ce21112220cbf308761102235c94d128e0db2234c76b165a0daa098c1950a3e260a097c131025e300a22ec18f020911465f48b43101e0f4214cc0b9033e02c421d40e985322fd2059c983130e03a4059444d8c06047a225c14101520d6a224c28b013e09f2223cbef0cd62e64222cbef11f210ba221c10b03c2240c4c6444197e60db41ba88f30ed6042a078c37501e20b62137ca5d14ce09ba21fcaa3154a041a21ec8ed078d10ee5848b0b0215025e04b8be2869f11641a74439868e0c7a21bc325063d10d604983c884a302940438250885710ac5398bee88672aa4555810688632aa448383c6885f2fbc53082dc88472fd42628593071d0f865fa85a702ce0f321efcfa91f850f767d48fbc87b73e047cb43d9800e3daa1ebcf551ed50c767aa8f70837f06fc18e432d9d663b22194ceb31d9d06de0db8e9c86473a2474e431b9d123a8a0d2c1a51ce906be71a8e50826704cc725417f9c6a392a0b7c00706463db2003c16f02fe06bc0038f1a82df05bc7ab417f863605fc1ef8ee08637091c1ee8eca848f08fc1ed8eb4847f06dc1ec8e9e836f06dc1eb8e8a836f06941948e76834b066c0db8e60833704cc0d28e4c8267066c0998e368103043c0638089045e02020e8c817040e0cb20d9c9cb0cce043c41e8683048d04de09b81b282c704dc6df8163047e375a0cdc137033607446e041998636066208cc11907c1108618d83e0883b411482a441ba086415220bd04520a510568219052882740848194411a04240c2206cfef0395102e7e58fde87fb3f247ef43f99f963f721fbcfc91fb90fd67cf8fb687e73ddc7c643f19ef23e321f7cf791f1d0fb60dd8f6082db3b540b643eb9dae05b21f4cea91d7d0f9e7558ec087cb3a0474a400b801639b20dec00b1cd506ce6df819a826f06cc09b8d94836736446d54009a14a00220d1d0a5215105160a28e5482fb0514729400b828a002c72b415982fa38e20a2c3e5034606f40d98159028a38021f2c17d1c7d0f8e0be8e3a8013429c0044235a13608d20ccd08b03310f8684481988673421c19c432ba10a0ce208cd06102310c6e82f81188633416c18c41cda0b207320e5cffd0395071e7fd81c684ef3fe413b831b200909de13b9010864705bc7a941bb9e4606ea0dccf1f037106c678e81b0863b3c640d7416f800e0c741918f1702de3caa191c3231e710c7618e8f4682db3b9c0b6419d9dca06720c1cee3030506fe76f817e800f0f7c0df80071dba0cac7764007800e3bea1efcec707bb3ac41edce9b07b33a1c1ebce73065339740dbce49034b04cc719419b9baa058a099c23f026606dc0d28df71ba6066a099c1331c4908fe6de81d19b22369a0adcd2102b5062e68f815a80130744004818b2161002600490b883a3074411f818b215d08fe00490b68233046483a823f20d5046608c907e86330c64839823f20d10c6608c907c839b0734838823f20cd073608c907a8397072c18d9008839709dc80a41c7838e0c6c80341c784ee404a0ddc1bb038e05bc79941c786463d020ddc31d1e9d06e60dc81bb02de3cc20ddc3231e7d06e618e8f4c836306c40dc816f1e5d06e61918f3c83630c747a541af835e06c40b78f2c83630c8c79d41af863a3d220b6c16d035e0cac77a41af800e3c0a0cec1cd033a0cac779419d800e3c020c1c1cb03060cac7784183800e3bfa0bfc1c702fe0cac777417f800e3bf20bec17d037605646fd81b082fb04cc714416382c6) (ReplayFast.packedGroup 6 0x17362c082548b970c2c5c382548a33133c28c810887ab0f545fb449f97d614b4619849e8b9339644178e5a8b8f0aac75b45c5a04640a22a7c5190a9d170e5f88a6112560afa1cdca830b81026e7bd8f7d01360e6a2e0cbf109fa041c498839286e30f2c64d83708b7b2fc453085ae8b77187440683d08b6f2efc5f8454f899e153a025c04b071d16d628f84c08b631a0c1ad404180822fd22d7cbf114fe0a422d6c83b107a041a175cf7b05d63df225acedb05c23b620a2c4b5028a0eb47274145828a399a1d6ce591cb6391c62d8e44860b3e4c7c883ad060a2fba298cbf30eda23e41e2c36b19b20b621c8c7310e6e042a01bc21908ce0722019cbf3078a330c1ba402f806600dc01780bc826b2fd409a8531069232141c845ab9fb2071c2ad429397d2050425683d084172fac149820a8b4b2fac16782230535168e01f85a19faa3f5c1988fb907b916665f582d105de0a6a2cbcbe710121d9c1b8459581260952293c3ad17de26dc5f8409797e62e1421d8533012e1d9c293457f84b6309c12e411d8afe04721f3c3e71d323a922a3cbf3170e0b62163c2d1044a0b1a209cbe9168a07ea208c4110b7e2fda208cbbf05350f4e1e984128397072c20941b1839610420c1c183036105f60be8e66896b051473444138a8e104a0ddc547205d06e60dc84b503763d8a2c9c1b91ebd16460dc8f5c85cb1afc5f242e185c22f9c17288ad17c514be5c2852e88c301dc230403588fa120401a455f97d60b4411183628a8b0d4c082834f0abd14ce2998bf2837b06f45f9420f935e19ac107443597de160421a45138f32144a181c077060514ee5fb8b4d168a15141bc4453925214ea218c9c9086110de2298347086d163e4e2820e8a572734295434b8c060d2a2c6c459074e0c940a4420984122faa1d9c3b317dd0e161c28bf6835f06fc0d7458b8b7e2fda2c4c46508ce04122c3c19317cd16165f8893714c20e4a2c1cba703c9071e7f581c68577189415d446197e610ec3b583c4879f02bc05183ce86f71ddc1bd445f88be1184082457d87a610422a5c2d317e900c60cd81a5055a0804722402f805e00c412c42779faa00fe2a58fe704ed00f65919048806f00dc01f8258806700cc01e825889cf20342734535803e00742538be30a6a2f92250c4a1038d15ee120828317e915e67bd8c771ef90ace49882b28aef2a1c31289868ae716f45f58bc517e115be5f28a8706b506460c681910209125e24b812502560bca01ac2f304aa00d412d456d9d423ada12fc5810126097a2b5ca8717c90b5e14482d68ad315d42b0456797e61d9c16c45658752167c16d4209858630cc1044563842e0a32127c24f17c9157e1a083a7086d1576232843886971e641a5453d9d5a14f4757455b8a8e40b2173c09305cd15665fa85210719133e2678b0d17e910be0498095085d155e069836a8803100463783fe8aab0c9c084454d8a9a2fca1e0cbf5078632d41e0409797e62e14550854c812b025404b454f8a1e000c084454d878a32c41b6441980061064084453792160f1a108ca7f042114ae55484b889ff051c16f8254897324bc21e417b968a05ea24ccbf3020e10cc27f43c994d629841e440f3820e078c485892f078d02b64b080ad01e6042a107c6b508e908165f488b30409081e72c8e5b040e083c08443018e460c02026c255009a0962215c625033d103604e8db887472fbc20683a2883b2fbc04985370b02103663c83c883172d0c4ca84be82c710340c58162881b2fcc0c59041083a14ac24c43e3831612e20ccc18b03310f4e215840c839b062c0e64277885609da0dfc3d307c5056e25a81be800f0f4c25a815b000e3dc20d8c4b50361091e1e9815b048e3b3a0dcc4b503710fb625a83ec82fb0f4c0be415987a605620a2c3d3028905be1e984b502b605ba1ecc15b07a612d41ec41b787a6056c0db423f87a6056c11f413382b60f4c09944b782b60f4c1238ec8834b0f4c0ad81a483370f4c0ad819a813b0f4c0ad809c87cb002c1f244218316108208cc18b02310c660c58318882712dc2094411896e10420e3c42b038d072e2158ff10395152e25b901c8a8f12dc80f424b91f6092c5f741c982ce0e92013c1c9004e073a2a2c44f17e9150e0908be703262fda2a0c1a9035604121c2c38518ae0de229fc2ab1d750c0e5f280790c320c0a29ec87110da042a1a6cbe705aa064c0e44227869a089a29dc90909890ece1d98cc1076114e63128b45130514de5f780930b020e8a160cbeb05a20b0229acdd10e56373a299caa108760dd2297c433020e23bc56941bd886606f4083452d97d6068417882c28a57413c82882d3206e40ea293c8f702151496823850f2091148e0ad83d303360ab40d283511c8d14761c38c8b06fd146e494892d020d146658684d117e906f65f98b8511de0b62005c3d3037a146c72284e30a32002a28dc17d0015138e1008e2e896f2fdc80b83d520310f4e6f980d31be9062e1e98bf682b7056c2718be30c1a062a25ac4b5096e2fba215cff51fe610ac53a8be28a3305640a245138d72187c226451186a238c2024cbf50692010628f83cc80772f9c020850902a6072201cc049007600e209ac13517e9143e5968b2b0215142e213842918050bfe17f8a83080911a62348bf28a071ae430f811e8a032fcc3b584ff91da0b6227ec6b50d72))) (q (q (ReplayFast.packedGroup 6 0x67c05c863e805f0b5c017810887772fcc59b87611556083212bc2bd04ae02541dd455997ea05a42ac420384060422095c12b02110ad650c81dd0c120ad2242c9af09090c6608d8c0482af20940ab4307a0ae0c6215ac2b5060d00f601e90468cf32fcc3b38b0b06ed00be046802e8c7f2c14583863e8adb2984159839285133a342b6862c82a30a240a882bc8cef2f145f84453955e114a0ceceb7033919862c88660832b06545fb46759f120fd21eecfa307b9073e5f3850917ce0b3c0e7466f91f22562336c8f912c516ae7b283090c2d073e0a981ce869b2f9c284815306990f6e8128bf307f23f1c2be83da8b4b2f9c5f582d5032600ec2d2422384461662256c4ad0add0c3e5f8830e85bb29c416e43db8b560f6a334c59f03ae15822b5ca650ad5199e0a0815489172a3424545f5921e2a3429c41839d32060a14fc625017102de05d80b70765030606080ad053d12fe54385388973164c7b941b5836a0ae2242ca1f090912760f0849d0c3a12fa21fc43f0972041a01bc18f006d08de2ba83a9046d0c3e172830e8ad71a842fa430f8ad60e4a0d1cbf5174e0c3a004c1a3001117a61558e3102b205147428e911d323a9475d8e4f033a17a4306817f013a36e21c8cdd10722373a332c09d02fd19867b9865f9f12183a12cc575012609622e1cbf114fe170a324ce851d1a0c6c324465d9f8e3f62303c31d0c860c220e8c1d11cb1175e2eb904a8a9f411c2a790488b9f18641e843eb802a00342e741b987d606e20b6c16d03710fb61f583ec846b05b41f641a3846a068a1fac60707e918de3038fb28c1f181c7d8417d82fa183a0a2c1450c1d0676769819c8c1b39943064629843a18da2f6c22f0bd90f1e55183c68b7716ec5f345fb8c522fba158c2b117e1136610985fa88c301ec230429385e20a4a1bdc79506f510de1d38436836f04fc26c81c882b706dc0ad465b8c32067a25bcdd11b9e194c25340bd896e056a048c0910179179675b832889433f1c25042479d3217920c1c247030519664cb861d131d0cb6156831a836f06dc155832c8caf1a0c12746119f0e184232ac22d0391058e0e3803f0396058a327c1e10aed19066e88dcf0c82129a255c4ab149202e226cc0d306e9135e327815a862f411c824828309b2135c18b4653800a0e42181c303021519460dd903e8c9f0ce4196464d921214e209ecbeb05de04f2325cf6f0c8519261558eb6825304a424b46479da20672322ce630c1906360c6813e83a3074472d46439f0a1842320c115072118fe0b9843a8c7b05fc156463b926e2fc231cc2ad1d1d0ce6156832284e30ce413846378b3e117a31acf5b1edd18ce7e086319f0a18447d6462f9f8209da316cecd030518ae1568e8f1d41117e22f84d48c5323e45c280c08c4f411c22590488b7720243b383728abb0ed42ae430d8b762fa20f5c30d03d5188e5cb8b931809185e1eb8304878703341e1461597d21894209461382ee2fa4085861906750f2e5f388090eca0f2a291ce450a462fa22faca870725148e09985228b8b2fac10b852c8a470ab4288803088333f347e7841f08320b121e3c8ef12120f1a01bc147006d02be0a383a48147028c05783d087c7044c08542cb97d60b2c17482c287b30f64182435597e226bc53f839286570cac13842b18d422a0c1c94163856206ec0b183e30b8900c62fa8355006112d62fa83550a450f6e15883e2860b0c141ed40078bea0d5425a8006848f0d542fa824687eb0c141fa427b860a09ea0b7c3550bea05ba1ecc3550bea0f620dbc3550bea06da11fc3550bea08fa099c355026512de1aa85f5096d06961aa85f50349066e1aa819a813b0d5404e42ad8bea0ab21f2c5f507c9002e2fa800b1d023a5a11ac2b1046909c615882708c230c147cd460f8bea39f2306c5f51cf1181e1828f9c8a332a343108982861f243c1e141eb861e07ac114450f86021bba129cbf50ef62c2c129444b8a32044c2874281861618041d1427d82c20a24140844b04f90e5630085ca8047008c1ca460583de2fba300cb8501262fba2ffc7630a8d02ce31280b9016517f65fb835304990ca619481828b9b052c2e645fb8616123447c836c8bf30d1c1ff451391f2144a2fbc1530b9915e67b2857886273a9c18945f59cde087c738453f9d323a9429f45d7a0763f542eb45f38ab640fa2f8c933126a041a22ecbf316120db20cbc19708b917be196815a810302941d580808bdb041417781d7054d17ae16b810901220972202cbf316121532201c403185e10122f4ce8505563a342b645e79ba2373c39d873918091036206835586aa2f922f2ce8f1d42171a2f1c625151a263a2f0ca87131d177e2c88f728bbb0bbc17d455597ee115c2dc847a8a272fbc530829e877b24c4289412f825e067a129c25319960ef21b2c55503de042417983648bb7060c75b8ecc8bb30e9c08245d7807e40a219bc817066d0b765f7867305b904fe0b3813e830712d40c1415b896a056a0cec4b503390fae25a83ea82db12d40b6416f896a05ba1ecc4b507b117561a4823a85bb2fbc5c582dc89d3147c27443fb950e02ca1a0c227068e0d0429c8bf4805b2efc5f8402b805600b41fd45d399ae0e4a139cbf1150e09ca1ddcbe314e2182c1dd45d1971626c45bc45cf82a60b3c111808b04a9123e1988fb882cb07840b28609091d) (ReplayFast.packedGroup 6 0xf9a19ecbf5089e0cf233ec9b717e10dc61b88be682f71df40bd430d97d22d141868177021519ee5f38bf305f200ec08244cf88a6041a046c21d09a9007e00f801905a20b5c0468217066912762a0820888c32ed45f8444197e62e1c55084410216330c23042fd92561272145d04720922cac2678e591cb6006c17e862717ce207c1008be881230a2c20780908acb15cc2b24203925627341014679977e2f042e28bf6871f2fdc2dc838e8c2315d42b984630ac10f5e32186110af20f5a337cb37093518765f987610a9a23b4083444383c2079c5a2861d08850a465f88a87052111e623185b90cb50d3e1a784788cc7195c5f2416197ea0584264813a827f08bc09f81048cb7089422e464b97ea18b62c48048851b024c14645178b7e002222ec3a908b90dfe28b837e8c43064c105460597d239141a885c08bff14fc3234527939e149a25ac4b506451776173825c8bab17fc5f943f180b201441e4433d97ea0cf4263838a87df0fbc1f885791ee510ae2158be48a8f243c2a345c9950e24242f8898282ff10340bf45c78b8e18b22e0ce4f0c8905462c0815085cf025417345b785d20bd460143c5878a2fca2acc559071604ec09c85b68b7b085c16883628b6f065415d45af9d32056a2b4cea51d75155e45988bf1809154e7b283090c9514a65f882e5135e16f21bbc37717e50a065c282808a4710b4204840285fb172417e451b85da08da28ccbbf17e1054e7238be917ce38c40a945158cf62f9222ec59b0ad10dde069855719b60dda0b8cbf3154223cc0b8845d01a6172a281cbe5087618fc32d41db8c36076a26fcbbf17e1134e498850288eb2fc453485ae86df034c0a3836e86bb04b406f423f86ba2f920a9c201047d009e0a9802685770aec5f441f5939611d2093c127011e037a0abc1f502ad13160a581c889872cdc1b544a386f2128c14a44738172067c058810a88db134c5fa442997ea1454261838a823b10a408e43e397ca1aec54380b887872fdc0c9852281772f9431280ba877324ac5f8439f97c611cc452867319560ee21a5c6030cdd0ca65f3860b09ed07665f48619101a076218ccbf706a611b217fcbf706a60a5217ec4df07c604da14bc21305710136049804c81b32cdc06c42498a120c620edc99703cd075617f839e835b089c2ea411f8a36131206cc2fd17e503162db8935121e29fc5d389c300da01a40358be509fa09cc2e0862117722ed45e08be314ba030c1948bf717ca18845f5890f021a14644c78995129e251c4a6811f035a078406c81d517ee243c5d38249018a11ec22783c303b507565f3834b03aa2fa41b3826883ab0a5c0ea8678807f00fc1428fd486532fdc5f58b4517d2085c24f426997d608bc24f40c597e62c2c58180c506ed09261ea8aa108f62fca061cbe506521a04061835881b3260c294813117d21dec06c82690491024604f80908a932fdc2338294829f2fcc284814e8a4f198c33e835e8a1b2fd41a483e0896b10342864031896a00c45f3401d803a006429389b70c0a1002298c07d00f60e445f242d987aa115c23185530a922fcc5fa8b8511f22fc44db82d908e2154c23785730a622efc5f845318bba2faa16ccbe70a622cdc16c842f01a609541688bbf17d5111e2b982da82fb05f472c814502b238c47178c591cb50ad615a8be6848f0acc22341a5834a091a290c1a50a4118f63458bf28a6f2efc5f842039546080a289caa30a6d0b7616e8bee8473144c5f74083876e08e4063808282930ed40a445678ace2fba229c9bd08a5006e00d8019026d0086010801d026d180602a805b079913fe1858b870c0213fa291cb4506662fd21bccbf7052a31441bc444197e62a845c384408a1b148c31e449789ce05e21c7c541052900be5f18025005d0be65f9858117e60c9417c438b97ea0e3c625838a823b143408e4129932e0eba091c4970252048c179468d97e61db45c380f08d171db45c383748d130de41c286778cee2faa0a6c217059e0532343c213070d193e0c987a717d51926495864e827b11bc2388553027918f67228be917ce38bc1a8863c8097012c1e6459585a215d41128594809b08942ba804c8bc7289c5178c04873701b4034806b07362fc229bc8ed0a6d170e1de826b020d087e10f823103c9151e5a285e28a43091c31640ad97de29845f98b85166e144c2fd80ac889b3f5c01f42ff804a07ba17ec76d0a8d03ce0f1810703fe0bf2030c9c301e5017e030805f05fd0efe0ca851f0a520efc3be8be885f32fcc0a982f882cb24ac0b2414988de0522092cbe3011e109c09280de888f041c27e844c848f10340df8e4f0c8a091a21ecbe70f2e05d21d9c5c317e1022604a808907650dfe282837e817b3a6405e4329951a1a0450b431997ee113c290838885bf3d442d5420797de26e42234203921210f209bce591cb6081c5f3835117d204dc101403b97ce0b7c01d42ad921e2a344c1415d82ba0c62074cb6116ce03a211fc40d037e393c322817f055a1924742823f05560ca2298c53117e519be59b866e87732f8c538860b077100be0a8802e8b8726bc2e1468597e623dc202467f84f60fda225c025089515b65f889af150615b22b3c9af171e287428940ef971603ba056c8f9170a19bc05686030866159a15aca1d056914c65cc8530841b2cdc3b6820c8a632fcc59b85308cf7)) (q (ReplayFast.packedGroup 6 0x39426884b6854f00f40428c04814f3d9425c80a684db3a840d7826d0c710a9618483d8851f02f416f42899d5e0a3c75640a78612197a050c0a70142255a13ad047209200f42928b2909e909c61d481ef0801049e0938be284db008425b425b91e62b4a12bc32d030109361eb8fac845f393c1a1418f9d32063a10dc6390c6d085632183f481df2fbc4d880ee80533d64014418f8c72063a0fec639065904de21281368053172401441cd84e2415c0e6419780ee01ec03f8440813724a404d403b97ce04140cb803a837f3a6415584d680c323ac03041a785560a220c7cea103030aac2ed416f83562fac5df416397ee004c007818f069d03be0778bee82bf1cac0968be2826b3d642de412389862fca079c3a9088d03765f388950879036e7ad831c80e701cc09180db026a114c1808bee80e701b4038807301e62fc206dc0dd01b615cc5f983c7046e2fba09acbf1177e2faa091c45717e6080c5f841218756176208bc21b054d038e0df83390a6a0742052cbeb03fa315c1b1409b91da10c2044c121034e2f9c3278be8810b411c5949048810706443028e3080730d4433283388057391430740298cbe164c2bc8f6e804f2f9c167802680472efc5f8401d85c2225414d401997ca00645f1827280332fc400e802917ea0d24227855d00320bcc001851f0b4e012409c813517d2108c214802b17de29844db802317e200ac5f78a610d222fd42278029003a147c01c8bf50692113c014801d0a3e0e142148423085a141c2db8bf118ae2efc26240398b7e0a52011c3850046189428482130a0e11f4240827312562efc1878be717822ee4251824d0072050417a827504c209b42db82a502f20cbc254812305920af408b80e31016188c0c083b080730c3c2624035835600e2015c01d00522fd41a4844f0aba0064179851f0a1a163404082ef0a8200e42a2401d87022fd428f844f0a1a0d24014835317ca2fc431d85a7003a031c0158be31386022200ecbf50b4e04d4722800b0692147c227850d0aba0064014836706a602941b4822f1b72183c20683e70ad22f947f08bf1021e3d440b0809b067a04dc265804902722fa401a814104c23a641918ead07da058c253808102be2fbc7d1801d1d8a415c3238bc10b2211ec13d8be71c5e0ef433286391d42176c7ac85c90cbe09cc6d2815b0c0e3eb47e3840b010a02940eb85ed16ca020a042d081010a05bc742859902420c540bc825b101210620b1cbe304e500d65f28034813f2fc43508a690ba5022653482b0810b0f7c7ed85a102c5020e2038088806b2fc41b3836904e62f8c00e8bc10abd00a65f58bbf17e1008e014802280332fc400c8beb177d00765df8bf0803300645df8bf080332fd45f28bf1013e00642d3851f0692113c2ae850d02c20eb400e80830b1a07bc10b85bf042a14245f3847f08fa00642a08081010a0eac1d082a7073e0aa401a4215852a0bfc31d808107562f8c53482b107fd020e5fa8f511d8a169c09a8e45001636e4307840d07ce08d45f483ad0a122f9c1a88e2f0cca18e418986470b223e8c13d8bf10692113c2ae848308fe120423e821317ca3f8482b809f0032147c286833d003a095c00f8215071e147c04182dc871f42046d285bf1ea214d420f85211eb2172412d8e9902b50c06118856485bb0d4c1c7421597de29845f386a10c160b744528673042a23c437787650601095e5f186a1042e095a1d6cbf50b4e36e45f28349089e157428f850d00920e141a983cb17ea169c04f8bf1003a043c09a8e450c1e10347628f5120ae14d4265813917d2007c041808121022fbc7d18bc108f60e245f38e2f0a860d441de86650c720c4c32383ad1b4a14847ac83150b923d447628bf50b4e04d472285350a423d64005860f081a0f9c11a86650c720c4c323859104f63f8420f825b1d32056a1e5cbe304e50c5618a876d166e14ba1d6cbe717de2984350860b05ba19cc45283cb11e2143a12dcf510c0e0c747d6859307b5095e5f7839f05ae095c12d43a3811e0e8a12bc2e104ad06460c886450c1a0eb40bf440597e623cc20243438c8a138c04e404188ca0d0c020455d97ea147c1c544b3966e12ca0e9c1d30ab90c8e191853e8237046c5168a29021515762ce821d0c210ca64528328871f2fdc2ae838e8d2f05fc19c469591f229844b0469394fe271450b42fd94fe0bf231bce9905563a840ce4135826a2fd230eca870681027604e86450c1a0eb4332460f8ad2393c30686051c6219922ffc3e50bfd05b618d832307ce14fc0b645939f16183a1facf8b0c6d0c167c583f482df05bc18243ef8b260fba2e4c5931ee916462c883ee8b7b16447ba417d82fa3a42206c17d1d25002e0be800a828b05147484323828a3a4a18dc145001500c6018831a837f00c419141af80623a3a0c8c40d035d040e20681be813b02740d740ff80f61a4a07ec0ff01fa040c114892b095d04fe0c8813e869f0d3c5fb45278c3a00ca0d2c0730b91047e039811e830706940c1417b956205ea1bfc37f17ed13162de8bea85c71ad429342198432131206cc0d917e50476171811c803b270c00e4513925e2704289469389ce1d943eb45ff87ce17fa348c92b19ae0c3a310c2d50c4105b6323816c8bff17fc0b6468f9d320aac1f44569813a06fa0b4ce99055615a209ac16902691a2e0a2800b1d26) (ReplayFast.packedGroup 6 0x36940418e4517ea2fc4543862512562fbc5f9814f0036008425d84db06a207e45f3811303260ccc19f89990aed053e5fa85a717de02045f98241089e40dc1848f651ea23b14005823507e606447d290251fc2053c0c985411c5e10dc1a3817f09de0e2c0b083f5098e191c25382bd0bbe057c265414f97e6090422783091eca3d44762800b046a0fcc0c88bf112563e945f790251fc214fc32382bd0bbe132c270818f02fe38bc0a7833301790a0e7dc82850cfe04640e38417057a191c0f6819317ce38bc1a88282862f3ee4142862e850705fc1fa41ed8b02085c04982d1125608641058325074e0f2418741db97e60c045f7415f89c236e429040bd8aee26646dc815f0265009e1848f651ea23b142718e45001608d41f9819117e22a1c5f4862512563e945f7902517e63f8410881db1f720a14180867f004e138c5f4862517e22fbc0408bf306022a1c49581e7132a264c5a2864d0a722bb457a80bd17d20ef40f6822a817b2f9c0c9818d0cf5009e81a80bd17ce064c284853f0c8e0af420b81c7004e0c5c08c40bd86123d947a88e45001608d41f98fa517d218945f882111f722fbc142867f150e24ac0ed81911fc20e1429f82270c8e0a0c05e41ed8b5a07b21f3c5bf17e22efc5f98bef0b1a02042a083e708b608b410482d104bd0f9e5f98bef0b1a02042a082ef05a2082a12fc3e70296098412f4219843216620b1c2d5032611ec0b1820b08b20bba0e4c44f0b1a02042d383490a8217f415c822d02ce072424085b48a2339145f48be71c5e0d440bf8338817b0af405e81188a1f00ac7228be917ce38bc1a886650c55141e0e3811997ee15f408c44e397ee16fc1b88bf7042e127a056cbef136e0eec15980ac82bf37446e7853502be0cfa1ffcfb917ee19fc01483fe883b036c1eb438592562a1c20e41e3974e174410781e283df07bc1c244d7968a1922268c1e10bc109b66dc809d04da2f9220ccb870831133e27e829089970ec42be863107fa04621b2cf65056218d412b83b106c9106e41e89cb16f10d962be8364865f150410541198be60cbc08c434f850a3ee410a8417038e072c318834e87ff15f41ff4365882a0d920ddc32d03750ffe20a841706cb09240e384cb0a2d0d3e7e0827707b20e3a08cc44702320d920ddc38f037640d412083fe83db07b42ab41bb83760d3a1c7c6510836092400481d5088e0c1c1c784dc899712a40ea434f8492111c1a742f185e2055428c44c3968a15da254c5f3088d0e3e1c790248017064400544a388fe002a241c40d001506460c8840c88ff08bc20644658f7a1f0c078418183fa0602224c39704ae0cc4224441f9eca18d423242af855e2fa209bc27b0cfe00a47e68fcf083e04dc0c7424d81b60932182c313091e0c1223ec86b162e0e6223bc241206a13720bbc0ed193a05da23ac03703a503ce01f8651088e066428b81cd20961374079902281f703ec2ab44658612085222ac309040111267d2863087630a14189418383fa0ec205ec417038d001e0c180bd1eb6001a0c8c1030322020a117c02b0ad208ba183d051060d04668278118888f413c183443d9eb61722124d0570491066682b8198864719d41914305860a0c8a13dc27b06450fde33a83f687f319d41fc4313860a0fe20d7c1af06250fd631c831287af0f5c1fa443187ae3eba100c6431f5d040623d810081c7038c100436986d22fd21d5c3ab17ed10b62b58bf0831b08b40c6433d83720cf2212c5ff0679108e4068128884316b41bd410194fe24ac0f08bf70a12064c1c4819505fa26345f4890f02022fd2100cbe91c8e080220ec64d0b8510665508582882f3ee414283968403080434b440f87b6153a205cbe517c609ca203c65f06110da62d3836906a6059c325440180c216b21ffc2d317e50ff612b81c686530ca45f3411b8732046a1c7c38f204500fe1ef803e84af0a1432e41539c6206bc742825702a50fa65f28a8308ed0f9e0a5822107490e061c08bf08253186c09443e58a6a00c21edc5a708910f662c5867687973f041848630878f1a0412743b1855606721d6c68506750ac61588fac83e32fa45a281f1099d02665f48b4501310eae0d4854887430ed41db8540873f050430a433797d21dec19b42578302095c2888030854b3d9415240b397d202cc5f2439d865e106c1699036871f09042a540838206020a19fc33f02110e1608281210bf1023e5f7808f081e0e72193c32708390d960ea8516867f0cfc1b242b582e6042a0c8c2b503210e06350847486e32fc45df43638c8e0af215ac4e30b81055e5f382b50eca055c1b8434f83aa00221a1c41b065e090481a432da0520cb219ecf6506120fca164cf51059106ee0dd8416865f156c20b432d8ab64102195cfc71fb50c8e7e283fc863b3f147ed431b87ca0fa218ac31b07cd002e00583e6849342042104119a10204620ead0810655069604a835e831307545f740ff80fe03fa080c189049103f608080fc80e301c40d2411f80e2047a01ac369006901060208bf485c714745fb4031835e00c20bdc17b17e9089e41e82e28433115410c41af832206ba09dc2270275096e21d825b02150b7613d83f885633d4415842c99eb2154c7d6427597ca2a0c2d8408580161a3a01ec03d010a05cc13a42bd9ea23d94184866082cb29840b242b19eb2154a154d0472092)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c28985330c7a087c304880d003a0b945f28a830b8618fc32b40c1840e02b2030cfb9004e408c1758bf1177e3b145dc8bb517ee006c1ec8f511fc2138c7228be9050a02040608bf5206e037407780790c1220340948609170e2ed466b8b370eda298447c83bb04fe02841b580ab12ae293c52b82b3135226940cf806101f62f92094cfa5010a08d409b81930c4203245f28db90b1211fc29f86470b2219fc0ab82bd0252105c01e8506826f3d4476284e31c8a021411a8e991f722fa41a88e2f065205646d28605032205fc29f821b031e16445f28137026a36e41c8816081df03740609037050a009c8118bf1177e3b1400d8b8717722ed466b8b370eda138c5f483511ea23f84722810b0a4a23cc346836b01ee03d45928b1f0c16180c6d28433010606440058061046a3e945f28db90bce04cc1fa821b031e03ba0abcbf502ae2fda0b0c34f02b6036a0abc369054103be2c883fe81bb03045fa8bf707b2118c32d40c1804e2fc400d8b8717722ed466b8bf7166e1db42718be9154214cc1e2863d0c1220344768b07160a03042718be9101a18240408bbf07b208c41d4859f003a032417685750ac103065f283bd0c3218fc2d683af16f226945708ad70aae08aa013c01b170e2fc45dc8bb519ae2fdc59b83d909c62fa406e802717ea113c08080c117e2138c5f483d901ba006c01380ee81832fbc1038567018208e453088f9092a28640ee80a10156055c0f482430c1226a41d740ef97ee2fd42278b3703920bf44958a7f02ca07840ca8ca1047606b40fc83110716000c5358489090e0e8c1794027970e2efc5fb8b370eda0f642718be915422e9c289825b043e1824406801d004e0b940b18be506e62a0c2e180890d0608240a0836081bb006c5f88b3701ba3ee41758bf1177e3b145fb801b166e138c5f4835107b23d447f08e4506020a14042823501de2fc42718bf700362e1c59b876d17d20f64550825b0c12057c01340efa06e00647b2810302ca0fcc3028fa5081a14fc33f86470bbe0d3c270818f17ca05fc32483c31c5d03765f7816480c3298433589f4804f24ac0f084431486256a00ecb370eda0bec27b837301120072011cb9914c223e4242401b87b2006c013816117ca0f645f990250036008c0138bf7016a2fc403084e317d203747228e2f066226bc5308a8302ea009c5fb83d90036008c05a84e317d20374077417592560c3c1c0817f1b4a05d44d78a6112560c3c1ec808905a2082a0bac4e317d2037476284bb1c5e05643028e45081a0fd43238f5117ee00647b285df090608d42c88bf112560c240ba82e10416063c2708db917ee00645fa844f206e01dc03d857b17d212ec03f8fe11c8a08541fc8119038e197431882011f460b7c0408541068210dc277838b098e19042d7416197ce02d45fb406189c62fa40308be4804f2fdc1ec801b17e2078c5f88bbf17ca006c1ec8bf3204a008c5f88cd71d8a138c5f484bb14c23d447f08e4502c22fc400d8cd709c62fa4135802682c300647b2830912560c3c08186210c0a38bc206848302fe08d41fa83f30c8e177c077818f02c1078e5f38bbf023f2984310892b050503be5f88cd700362984495830f09c62fa41ec802310122dbc5ba823106f6076c475811f095e259c168820b014a0224149402797e2298422981da8047006c01380ef00462fda077cbe717ee02d605a8bf1177d02d631085288047008c2718be90036009c5f88a6117e624ac53f8355016a2fd422780ef17ca006c0138bf3204a138c5f48bf1125629841aa80b503c62fd4120844f0602138c5f48bf1125629841aa80b517ea169c4d7830f0c4238bc53f8ec504be138c5f483511c8a2fc44958083081a05fc1fa86471ea23d942ef8a6106aa02d481b81030d1608d42c88fe11b72063c19f82731b4a2fc44958a6117d20d4472284b10a623a640ad40ef81de2f945fa85a704bd0cfe27083d705be0ec4218832387fa046212fcbe90c4a2fd44cb8609101a12f41d781ad09d20e2437a83cd011213aa05aca7f1256243c5a2845304d62e9c0628659020e077405a869280c309ac5f889af14c20e6c12f826b17e226bc530839b041e01842e141e397e226bc53084e317d20c0400c8be504d60e6c0f1825f907a1002013cbf70a6e2fc400d8a610b7e24ac14183231ea2138c72280851d8a08d45f8892b0b7e3ee400d8a61204a2fcc5f4835119ae040c18786050c42103429f8e2f0c8e05fc2c8818f04be3e8c014827b004e114c13581db17c9009e7f08fa317e2006c530892b19ae0c3c1848fb917e63d4400c8f6509c218c47e0831d038e009a191c62117cd0a0e18789b684bf3b142718e4502061814206853f0c8e3d445f4835117e22984495830f0c4238bc0bf818f026a021411a859106123f84180816108a609ac5f281db899e2fc20b0cbf5206e006412081131eca13820afc21705a2008c2c680810a8208242cc845b04bd0306530892f11d603020a7c02b0925044e7dc8215064604640e38417063a3e8c319402797e62fd41209037204a3f845f8844f0b7e04642cd82d1044a13541d0841080433914717815917d22f9c1a885c10c5605fa00dcbf717e22efc5f28ec509c62fc45f98bef07ce0c247b285bf1f4a40947a88fe11c8a2fa466b8bb501060644005823507e6009c5fa90370482076c1418be904e6) (ReplayFast.packedGroup 6 0x253c2dd862109da063402c82ee819b02ec0f2837b0d061ad45cf81db14ba155c1ad40bd97e2006c00e8061004e00645fb40bb8842041a042cbf5177e2fdc1ec84e317d22dbc5ba82310b3a0dec5f283bd0136189427e8107021e081c34182db0ade0ed40a0849c804f2e1c66b84e317d2202403d8077166e1db4550877b174e144c21d8399004e2de420d85ad1086125430180fe80c3006c00e80e517ee2cdc3b683d917e2138c7228bbf176a2ee45c3808501762f945f8801b003a009c5df811517ee0f642718e4517d201845f8801b003a2ee45da84e317d2202403d80770eda0f643bd843b08fa0e6443380bd02be2fda05ec92b0452130a030cbf5206e00647b2892b020609cc3028da500c23e94066817f1c5e064c19980bc819b0a147dc83091ea23b147228483046a0fcc33f840d17d20d447f083f50c8e177c1a7818f09c102ee5f7806117c902160cb80c1206e01e4042819717ea169c0408bf70a3e0da41d580230b1203240b782d10415021649581030c0a02147d28a6111f20eec106869506d603f45b6834b0932264c0f58b270cd607a443240859eca0c247a88ec5090608d41f9840d050a408c7dc8fe10cfe04640e383970a7e0d8a011cbf517ee147c01182ff08d2150412582f680f3065c23c8bf480c3138c5f4862517e224ac1de801b170e2ee45da8cd7177e00745fb8b370eda0f6453088f9023e1a5414880fd13261ad421984b3019a2c9c0f485570b2e08ac24a89670a55009e5c38bb519ae2fdc59b876d09c62fa45b78b7506020dec5f7820704720acc53084b30d2a0d2c0668b27164203e40838be50a56155c31289670455008e5fa851f030d00765f88bf7003a009c5df83d909c62fa45f2868100461884172821702aa050425640239ea22fc45df8ec509c636e4015856917d2006c3b68b8700f200745f2816d1c8a11fc29f86470b222cdc1de822709321e5421981f7027220ec74c80270d022a0c8118bf700c240dc5fa80231f4a01d4151807d0a7a335c222853117722ed41a883d91fc238bc194850f1b4a176c0ad8029049a0b7412b857d038e021400d807920463f8400e8075004e0a8c5f880231f4a3d445df8ec509c636e4015856917d21db45c38be502da391423f853f0c8e164403e853d1d32143c2ed802905ba15f466b84451c5e14c41a883291b4a056c1268257038e2fdc03090370be60e7459b83bd044e12643ca843303ee04e43408a8317ea2ee45da83d90462118c2ce804905be1894079803d06ae0d640a082e50989021608c81e5071e189c01e85a9007e093c16f82e5006a0204316407997ee2fc400d801d004e01845fa844f00463e9403a82a319ae2e1c2228531177e3b142718be906a20f647f08be51b722a0c03c830117ed01e674c80790c42063427683b905ca0bbc02c805109f610d203ccf511c8a128c11a847f005640dc5fb8be91c5e0ca43328da507ea148432383ef00520b740ad824d04ae071c0e5838f007e006416f406189c62fa4289806117c9009e03c8bf50b4e009c8118bf119ae006c5c3801d088a02041428fb900fa01d429e8531177e3b145fb8b370eda138c5f4835107b23d447f08e4517ca36e41de82270ad200ac23f849908663a6429f816d02220eec2ea879503ee191c7d2824b0272164433f857d010a188417280c905de1624325812108da10e40ca863b0522251c2bb4085a06e2fd41428fb917ee3d447228be91c5e0ca42878da50bb6056c014824d082e3f040e3827708f20e3a03cc02717e2006c5c3801d166e1db42718be9078a23b45f28061844e170a013cbf119ae006c5c3801d088a2efc5da8bf707b2138c180802717e2006c5fb8cd7170e007422284e317d20f645f2822702be0e12013cbf5206e00647b28027032607b2013c3091ea23b1472281030c0a120c11a83f3081a2fc45c38445050a3ee42988be906a238bc194817f1b4a0fd432385df07ee2fc44958309088a2cdc5f483511ea23f847228be51b722a1c29084e1069e3e9453088f90ce21a5407e89f501f228f42ab80ba803b2fc45df8ec517722ed45fb84e317d20d4400d83d91ea23f8472282eb004e408c0608061003a2fd481b80dd00f2021411a80f505aa064c31080c705ca03245f28db90b122a0c1de8391005611fc29f86470b22039c2718be907b22fdc3108be50c322fd406380c90b12064c5c38b370eda2dbc118859d01b208244768141047e0d843418499092a04440fb80a305de04e40ca860106f1039e0738fa501ee06cc34186631b4a0d8401e81330282063c1618135005208b426584e101de3d9207bc4e317d22f9430c83bd101a18245c38b370eda1264219811110761e540fb82ef03ca1f5c09c85a9173e227c020816b05fa0ebc5a1817281eb3d445f88bbf1d8a138c72283d900362fdc01380c100c22ed45dc801d01ba021411a8e9917d220343048079206e408c1758b87166e1db41a88fe11c5e0ca427b837302b2369417080890f321e54302819102fe082c24c853f0436063c172883d0b2204d45f28db915060e44341820f049e0d840ad8fa5007a050406d83d7058608c426540ef8a3e0bfa073cb370eda08341dd81bd0cd62db40fa40dd97e2006c01380c100c22e1c59b876d021623cc34680e706d62da455580f701ea180c24c86930d062f9200ecb87166e1db42718be91542)) (q (ReplayFast.packedGroup 6 0x104407bc92b136e298418740f58b660472079c2210b99008e59b8997004503be226831707b9039e7428569028a00ac29f8e4517d22f9c71783510cca060a072c04306b903767a88028803b38c400e8be681b32fcc5f382f9007503167e085d70189035e2238477060d03560058beb06e100e6722803917d1033652e82a680a3105c02840c583320734004c3d900110146270805081832fa431283fa8177011424d40b597d2139c30982af028209e2048c4f5056901865438be90c4a193429c890300c1023e09d813080c313f4030408594c20a4203dcfa30cbe01ec5f740839f462fbc1ef832b038e0f4c2d1838e80f70c14318811302320cc4250406183ce0264239403997ce38bc01c401d8bb60f9400e85da80632fa440685ce803b060400e803080b30edc12840519f723e8c18e83ca8097111c18382d3206e1372011c6090cd900863328180803b14c40e8401b9c8a199425a853101c5002e0058be707b22fdc00e802309c639140058e3102b22fa401084bb0b82120c206801b01ca00745f38bf707b23d447f08bf1177e335c7628621046a031c17280c917ca36e4541866507ea191c2c8804b09c6002c5f4802117e22efc5fb83d917ce188400e8be5019201440cb85550915014623a8bf48097012c5fb8be509c62fa40cb81630915012e5fa90370b12012c5fb83d917e22efc31080c9018e2fd42c4819302ad012e7b28309125614a42ef84fb1f4a063c20384e10996408c09f84ed064a016421a402397de0ecc2948620804300745fb800b17ce0f640108bef0169008600e8bf7001638c45f3801b07b23d447f08bf109c639145f48bbf19ae2ed45dc8ec50c42031c17280c917ca36e4541802b08fe1994241823500422fd481b85890046012c5fb83d900162f9c5f88bbf0c420324063802117ea16240c9815680973d94184852907020fcc7d28e990a7e369413686470b8e177c15e84e1042e05540a080270856040401e90230995008e5fb83d900162f9c5f88bbf0c420324010847517e900865f8801d0036144c01083d900162f9c5fb8bf1177e188406380c90a362fda010c4190b5a031200ec00b17ce2fc401084e31c8a002c718815917d2007425d85c10906103400d80e51f722f9c5fb819307b23d447f08bf101020a14011876b00fe01ec03b8bf707b22fc42718be916162efc66b8b8715421104310816305ca2f944958a870c4a2d1414881e70466251c569402397ea40dc5df8cd71d8a188411a82e501922f946dc85890cca055c1fa8f650c8e0c2414883f30bbe29841fb8fa5057a105c0e38479023207b4811402197de2fdc1ec8bbf023d00760058be717ee0f645f8801d17de29845df8cd70c420b945f28290803b002c5f38bf7032638c400d83d91ea22fc42718e4517d202045df8cd71d8a188417280c91b7200ac241823500962fdc1ec800b17ce2fc400d8bbf0c422f9406482e5170e02040c984e317d22a8400e90350b120184113802101022fdc0c984e317d208b410f8ae315e6008c5fb81c9077212fa011c0330ec60acc03c84be804308240a08026803b2fc40058bf7177e138c1ec8be70c420b940c98be9042e08240a080271ea22fc400d800b17ee2efc76284e31c8a0f645f386211b7200ac241823508fe007429f86470b223a641698e310cca335c5f48021031e171c0e8826d00463692025cbf50b12055c7b2830907e6012c0138141042e0822025cbf101022fdc0c9862101922fd42c4815712560c3c5308be504e636945358a870b4e40dc6dc847f1d8a19240f08195047a06b402583e1096e0bbc09081af00a2191c047854f03a2148428d802080f303bc5fb406197ee064c0308bf7045a087c57880ef0c91018626b85a717ee147c1a4829705fe06dc0b38b0d0981009e5f28a87053d008e06b809080433d445fb862117ca2fc417282851fc2008481183ff1f4a2984148402197ee2f940b183c30c9100765f8800b17ee2efc1ec8be70c420204064851a8017006c59b8bf1003a018466b8bb5004e008c5f2801b15562dbc00583091eca3d445f88bbf1d8a138c7228cd700c2020c241823507e6103404d801d004e065c81b80c1204603941448bf707b23f845f483bd03b613f42198a610d063e9474c853f0c8e0af42ef84cb09c2176c01082170cce12b2011c63d17ca2c84593809b17e229fc2718be9077a18942d680bb06f61a0c35a81db14ba155c1ad400b97ca00740138197206e2fd45f8801b0182408c5c38bb9176a2efc03080e517ee2cdc2718be906a20f647a88fe11c8a0ef40058bf109c62fa41de801d004e065c00d80c1170e2cdc1ec83d50866043c011400b8c7a083428080bb164e2c847d2810f0366179c6d2808300f2002c7178621010a03242c4400b9d8a002c11a81910a7e191c2c88e9902fe063c09a8029017a056c6dc40bd81b609341d88322810b2fdc28f819305720bfc0e1865480472fd45fb851f0b4e1434011402797ca018400d80bd01362fc453f892b003a009c0428b87176a335c2718be9077a18942d6818b019a018400d80bd01362fc42718be9077a16b45df8cd7125629fc00e802717ea2ee45da83d916d22aac559843309fa076c1038683041e024c27d8a5d09c62fa44958625031629fc5fb844f170e202403b8b370eda093c25680d50aae21ac0ae811b0bc61fa43f982450aee) (ReplayFast.packedGroup 6 0x40dc01f82a9099613842e2801c807f002c7428103028a36e4718853f177e3b1432385df07b23f840cd815309c218c426582570516071c1c7803f037e185a03ec5f50b8a2fa203bc45914c22fbc2c083f109d901d61c98cd680e70b9435d829a80df0b94445829a8063028c018839f09f900ce5fb8bf117ca102c112802b00662fa4037810d077a2f9c0c9847500e901be5fb802b08c608942dc845d17ca01bc5f881ff00e62fbc0428bf080eb03e45f7406f97ee00ac231840b044a16e403a840b044a00ac5fb84630b7201dc088806f0b3a08942dc8bf1035615040e983b508be02b203bc077044a03e203bc45d17dd01d65f3819301f211745f74073881600ac2ce8be517ee0b4411285b917e20b9435d86b505f60a6c5f381a9035615040e983b508be02b2019cbf7081600ac11281a108f203e45f7402b881608945fb85b9013a01d45fa8aa117ee102c168822517ca16e45f88be90c4a2d1401580b100e601dc21d807d0ef60cdc06780e9039e00ca03ecbf117ee16e4205822505a22f945f48625005602c403b807502162fc45fa8be517d22d1403e864880ef2f9454383e301720b9414d407397ea2fa45a28be50c4a07ec49580608057102c0058e851b7215a40a2802b0a7e2fd45f48b4517ca1894722807517ee01cc7dc82d3206a0c542dc8fe1032606a40d5808917ce38bc07381d701da0d44332833d1d3207f419c82ab0a3618a42f28bef1f46408c162867f014e0e5c2be81c7082a17cc22382b1018901d65fa8be517e201dc03a80af17d22d1432440b1828222d410440af881608945fb85b90139028e17286bb0581027628c849e80e72fd403982d1044a2fc42dc809d0146026c5f440a397ca186c5fa890f150e2d1429c817b130a13f42f880b10cc502765fa8ba7121e2fc44e18aa117ca2a1c04e82d1044a16e404d409d97d218941e0817b087613f4061409b853a14b200ece451c6219940158be91d0a0aac00e4039828222d40f9400f87b2003a018c2e50d76029200dc41d0179003e7f08bf1023a3e940058e8505563a6418d811501260b4407990230352088400b800f002604445f28db90ad205140b48031014606e45df8ec50536082413480b305ca05045f483ef004e12b404d811117e2002c0d48be500620b441108115177e0a6c00b800f04d22fa41728209028212b40518e851b7215a40a2816905563a6418d81b901660fbc7628fe1023a3e9404980f32046004c01c81a90146002c5f282ab1d320884742809d04e6369421e801b17e22f945438111040613f42308aa1002e003c15b8ec5041209a42f7814117d214445dc80270a0613fc3da8032803736e400582ab1d323a145f38e3105e2006c2f788891d8900e605a8589006e02bc01c87990bde07fc07d86831f72105c142867f038e06c40dd83171ea2093207dcbe9168a2f94312822b15ea044421f40b5a06a0b4c5f8800b03522f945438fe1022a024c16880f32046088400b800f016a002c0d48be501260b4407990230442005c00781110be21ad414282dd0232071c20b8683177e08241348141095a2fa205ac06509be0a6c104826905ca05040238be881372fd481b858902ce00dc05780390f3217bc21e809d016a1a0c04d8106816b103c03240b3802e003c7628269029e176a051c00b1d0a36e42b4814502d2191c7628518813b0c2432f40659f72105c142867f0a0d011e5a28be50c4a2a842a38299034500c60058e851b7215a40a2816917ca3f8408e8fa505563a6418d811501260b440799023044203ec5f8800b03522f9454382d1022a024c0798221006213fc0a3803705e215fc5fa8be915422d1405186250a320b94104814104ca0a4c1ad80b908ca02d2018c1a917e208841688411008e01940058e85035236e42b4814502d20aac74c831b1c5e0274249819d03722fc45f28a871fc204747d2811501260b4407990230442005c007851905ca3b1410482690bb605045f4803907de03742158625004e17bc21e803116962d1481b8f5108c200f405e403197d218ec5f2902300620f44059852509ce0ae47a8821302e240dc05e40fb97ce38c401b82f1013a3d445fa90351c8a124c13983ed05a617a46d28591003617940148135017a17bc07d8ec4808f002c0d48bf117ca0b4408a809301e6088400b800f07aa119c0238bf50b96028c28c82e5041209a40a08be90c4a009c5a284050675028e5f882d1082101965f881a905a20884208811501462fc400581a917ca2a1c16880930286158c1108017001e011408f851905ca0824134814105ea0ba45f4842b0c4a08f43698295070e019428580df024e04b408480cb0ca5028e0d4868700163a146dc8569028a05a41558e99063638bc04e8493033a06e45f88be5150e3f8408e8fa505a2024c0a180f32046088400b800f0a320b94762820904d2176c0a08be91c8a00e41f7842b0c4a009c1a8823d0b7617bc0518525045612dc175843d0272197c1d2836f0daa369400386310762132c12b857d206a40dc0e3811b03760a9401f411f97e20b44208411d8352088407c411b8a3e152208acbef0352088407c40af8352002c11082d117ce051c05782610bb9025e59b81d9012d01e62c48078804302745f48e4506a20082080cb370b0e0a5a07fc40b17ea119c279859881fb18c418b40fb977e2fc207ccbf105a2))) (q (q (ReplayFast.packedGroup 6 0x102c04982d1005600dc02c81ee80132fcc004407b861201ea004d0230afa105c0e38009061203f2055d0370035028e7f0807a8143102c168800b0922123412a409788160b4411081a9053502162058bef05a2024c01a858114d629a41e48189064a0bba036c17f1d0a038c14485ee80d718242114069881601b4034806b177e2fac30f824709a601141a6402397e62cdc5f78b8514c2034401185fb0215016e270805a80cb0854042401180220192007c011001d020e00880828037004400d407b802201ea03ac01100e902360088112810b0c14042404b86ce010a004c32d073a012c004402d9f720c247b28f5109c200b404681c7012d02761c1837d0799005600a8be681372fac10b83d90a5a2fda04bd02517e60cb41a180d70011025613d848f05b902367dc82df08aa3f040774077a046071c0d8903517ea2fcc81182d300ed022e5fa85a70ab100b67b2841f0c6a00b2042cfa517de0a1416e407d9d32069a03cc4a50dae037a03bc4150952002203acbf7083e0d9202dc65f0022132a009c05b09e203fa006c013001a2faa004c00900220922030c06117c90086010840a80df01e45fb406780ce2faa02fc07d17ed014e5f8805280b303945f1404d8c422faa01cc17717d100d600580f2805b112420b401f8016007a015c00b029900865fa80850715005e3b38b2d02450056717802080130054004400b8016102a00ac1d500232fdc0088beb177e2fc2008cbe508162fc40088017002a15cc11b401797de03da008c0150ae608dc0378bf5002202240c98be7034215cc5f48039002e15041da8bf103562fbc3148074802b00440d481ab08de0b642a882ed05de2fbc045811680230b4404b822500de15cc016859f0022005c00a845708e20b641768bf305de2fbc01582c7006a013412c826304e1005e0638058802b08942b9823717de03e2008c59f17e20b44112857300e6025c0378bf5002a004400b846f076a146c334862917de0c2c5f9867d14c200ac17388f902022a842fd831902920db41e28be90876034c0588003014202ac12e82d700be067a016cbf105a208942b98073012e01bc5fa89c31506026c0168be904120a6c5da8bb916ca2dbc5ba80b10916032406382ed0572084c04682d117e2025c112811100ee16541d28bef04c215b404e825c811b04141a982ff00020ed40218be7077a02540698185020e198c341858f06c2069405f8533011a099419a4095876a122c5f88a83174e270c1688097044a16545f78a6101462fc404a842f0b1e092c2b68345077d028e12a857117e617ec28184d8813b1a0c0d240779506034c0a580f106ea2fcc5858b05160e140c048807680df15cc231821d00de11745f7406f80de2fac5df8bf0812f0354205406f80de2fc4495407797ca2a0c1e3406f97ca01dc20582d117e2089433e857314c20afc1c982e50d6a01bc17d81a903562f9c5f8822508c615cc23c859b03ae135405640858016007c179407797e22a1a03acbf3136e29842fd809680cf029410481a905dd018e24b8be8807f2fac168832e80771ad45f2403381d61cac070401d97e22efc03b8bef0066102c01d803f00ee2fbc0198bf719ae005c00e8074807700ec1778074803b24ac0338be906a2102c00e830e8077019c5f4835117ee102c007803a807f019c5f4807717de00cc1a88be717ee064c031840b00ea00fc1778353008500ce0338be906a22fdc205803b17ce064c031800b07b2396409e8033036a165203bc0f700eb2fdc0338be906a22f9c20583d90c41019e2058bf105a219e2031c40b07b2004c006405d851a142a01dc09300162f9c1678bf305f2160407983eb0075015e1938bee80a7335c148404f966e0592023c0890f2e0a6a021c40b177e2fac1ec819305aa010c1058bef01ed010e5f2804300ba013c0298bbf17d6064c1ec8047070e141407a800b01260b5403b84270a46102403a840304e6071403180de8087017419083d9008e0de40ca8bbf17d6064c1c38505002e005434380f50016024c16a807d17e6004454185c5042e053403b8be900de02c402b807917ea2a840b88253010a027402181c10bd5015e5df8beb00160b541ec80930326011c1c3850501ea01dc03385c517d22a0c03a82730c4a071402b409d884e049409580de810b0fa4181405d87b2011c5df8beb17ca0b5449580170022048418f861d0b8a2fa202bcbeb0016024c16a83d90ac6085c165850b00de02c409780de808f2efc5f583d900fa004400a805700ba162404283d9177e2fac0c9837f17e603d4005809305aa171410b807717ca2fa4037852301622f945418bf51256011a042c011002a16245fa846f177e2fac16a819319ae005c1ec8be512562a1c2e2821717d202740588084813b2fc41ec8be717d6064c168806f05f600741c940858c2a018203acbeb07b2005c00a892b00fa2fcc2058033150e01d41ec8beb0326102c16a820a80fb11642764075803a0b9403a407797d6158c10b85b702a900fe005809305a203cc0078bf2801b003400a8222803b002c0498be707b20bbc03b9023018e03647428a691b4a040c0a28db90a7e2efc76286471fc22f945308fa5199e0b447b2842506120a147a882bd0bbe0b742be803f050a3a1408181451d8a109416e857d06123d9403e8417038e06ec18b863109c2171400e403f97ea) (ReplayFast.packedGroup 6 0x3d9427082150bfe0fbc0328009014240944958e2f0cca2fa45f28625003a2d141568051037e3f840d8802c801b2fd421b854104310026205892b177e2fac168800b0126085c00285f717ce026c5f48be50c4a2a1c5fb8cd707b214ec004800d08162efc5f5808117ee0f6417184370a8100365fa8071006213ec017805280130014003c40b177e2fac1688093006a2fdc1ec821701021634003400592560012003c5410b3100162058bf7177e2fac1688217000a10440d58ec500163a1404d8e4502fa36e429f8647001a00547178665003a06fc21e8bf3001e17fc1f78be720462f945438cd707b2006c0408105000200248248007170a0e547d28f51166e0ddc125828109f63f8401880aa800f102c0048bbf17d62f94168809b17d22a1c5fb8bf3001e085c00284110356006c04081050682000404980a5028200345f3800719ae005c2058009177e2fac5fb8bf3001e0b4410b8005082206ac00d8081020a02940a0800d17ce001c5f2809b17d223cc011803b004e018c18681390021008e5f983bd0866149a00bc54d07aa2aac550808b09fa10ac01384fb0066077c02280170cdd00262058bbf17d6002c5f282d101362fa45438bf717e6003c10b8005082206ac00d8081020a0d040008285014a0c24049800d17ce1894003814108a20bd41ec82cd1d8a3a14722817d1b7214fc32380151c5e199400e81bf087a17fc1f78bb51772008c5fa85891ea2022c06d84cd16522cb4595821506260174014809109ca23e41ab806b0cde3e943408fe1001100a62058bbf17d60b44005821717ee029417a83d9059a0504000802317ea2f9404d8be9150e0d0404084110356162404584cd00ba024c0ef809f0895008e2058bbf17d60b4404d8be917ca18945438bf7176a2ee41ec82170062145200dc00d17ce335c014802308162fcc66b8bf7177e2fac10b82d1000a02940a0800b17ca2a1c04d8be90c4a2fbc5c284ab000e00345f3801b17ea00a4031813907b6153c2d390371d8a3a14722817d1b7214fc32380151c5e199400e81bf087a17fc1f7902307aa01247b286351fc201ea011c02317e623e45f74029881600345f38bef19ae2fdc5df8beb042e0b4400280a502822f94543809b17d218945f98b85095601fc027401b97e62e145f48b4515420eb2002c00501ee2fba002c40b177e2fac168809b17d200345f3801b168a002c5f2800700520abc4078bf31542001445982851fc2335c1878ec51d0a39140be8db90a7e191c00a8e2f0cca00740df843d0bfe0fbc5da8bb91ea203dc1848a5d04de036c7d28267042a0c4c27c80088037102c5df8beb00162f94168809b17d22fcc003800d17ce00144598cd7061e3a147628db91c8a38bc332801d037e00548118bb5177240dc066801a8053102c5df8beb00162fcc00682d101363a147628db91c8a38bc332801d037e005481182d30052102c5df8beb05a2026c5f4877d000e2f945f9800d17ce00143f98039154205045fb800f05de000466b830f05ca189454382170b4e2bd457482790bc2093c12381e108d602fc5b1835e805340d400dc40b177e2fac7f08ec500163a14168809b1c8a05f429f8647087a17fc1f78f5101ee3e9400d400588162efc5f580c917ee003c17780c705ca0b4404d8be917ca18940138005027200445a28613120626442f0400588162efc5f582d101362fa4172802717ca2a1c215809319ae0c3c5358625042e05e403182bb079e20240028b4517ea169c13e8079166e02ea008c40b17ee2efc5f58be505a2026c5fa85a70b1201042368195018100362058bb517722fcc5df8beb00162f94168809b17d20f6410b8bf7032602c45438073085600f401382fb1fc2001c8118ec51d0a39140be8db9045e14fc32385ff19ae01f400783ef05de012c0218f650182161425c8b451ea22fbc7d290370612016a003c40b177e2fac1ec82d1042e2fdc044829b01ee102c66b8bbf17d60f64168821717ee022414d830f006e026c5f48be501622a1c039842b0dae12b40548a6b01923f84006800708162efc5f582d10136002c6dc8e45045e3a14762807c800f001c2058fa51f722fbc1428bbf1d8a2fac0058e8505a2026c722817d0a7e191c2ff83ef0cfe2fdc008840b1f4a2efc7628beb00163a14168809b1c8a05f429f86471ea200a2008c41700ee169c01540078816408c5fb8089177e2fac168809b17d20f6410b800b17ca02c454380730856335c14d830f14d61b5c5da8bb917e600f425680a9006e00445f78309012636940648fe1001a18947628e851c8a05f46dc853f0c8e17fc155801d17ce38bc00a8413166e02640bf83ef1d32003c0308171037e01bc1c8843d206a001c046401188163e945f78bbf17d60f641688217053603245fb800b1fc200347628e85013639140be8db90a7e191c5fa90370b4e16240158157002a10940538010806f102c5df8beb05a2026c5f483d9042e002c5f28bf7011202c4543807308561b5c6d28bb517722fcc01e80271fc20a6c81186251d8a3a14722817d1b7208bc29f86470bfe09d474c807d001e0fbc1778001092a2f9c718804b00da14a4108843d17de3e9481b8074803f102c5fa821705a2002c00f833505e6113c1308265011e0e32017c40b177e2fac005821702a20b4404980350b022984534808500ae0484064802e8057)) (q (ReplayFast.packedGroup 4 0x3615882df0105002620580071f462fbc0028bbf17d6002c5f28a871d8a3a14168809b1c8a05f46dc853f0c8e17fc5fb8cd707b2085c00e863b1ea203dc2c88411012e013427984ef17ce38bc00a80dd012a0034205800717de2efc7628beb00163a14168809b1c8a05f46dc853f0c8e17fc7a885911f462fdc1ec80f7009a005406e80951c5e19945f28be9000a085c208808900d202940a084f30c4a0074087808703e20cd481b826104ca06fc04e85ab049a0022006c54106a6161400080551fc210b41648031071636945fa90370992131c04184a7051d00267f08082800f102c5df8beb17ee0034007840b17ee002400684ef177e2fac10b800b000e004c31d800505a2024c19a82870b022f945438cd700aa0fc404f842900420c3c01280a505ea0172007c0810a81003620580090c7600145df8beb05a2024c01a858119ae0f6410b800c800f102c004863b000a2efc5f582d1012600d42c08cd707b2085c006840b177e2fac168809b17d22d140058be50126085c00285f717ce2fdc004863b0b0218945438cd707b20204003854100e20fc40188392801b0a6c2cc83f1061d0026205800517ee0f645df8beb042e0204006840b177e2fac002800b042e0c246dc82d101363a1476280930bee0054722817d0a7e191c7a88135000e) (q (ReplayFast.packedGroup 3 0x18945438bf707b2085c0008067000e2fbc07b803f010e00140a084110112043c2d283bd03e2007c0018bf5089e29840048bb51772335c29d8689040a032c27484b104522df405b4001800e2fbc07b840b177e2fac1ec8009000a017c5f38bf700020b4404d8be917ca189410b80a5008e05040068b45013200c401386131206102c5df8beb05a2026c5f48be50c4a24ac268400d97ee001400c840b1fc2001c5f78bbf1d8a2fac0058e8505a2026c722817d1b7214fc32385ff07b20024002805f002a0fbc7d180a7012a40dc006840b177e2fac16883d901360024002805f001636e47228e2f0cca3a1400e8ec5037d) (ReplayFast.packedGroup 2 0x5f8840b177e3b145f5800b1d0a0b4404d8e4502fa36e429f86470bfe2fdc5f28be907b2085c00e8625000a001c5f7800100ce05047a8830901ee1644208804d0b4a00fc0448e2f002a0ef408780870cca04d40f88bf5206e09040df80db0006028481280a28007102c5df8beb12560b4404d8be917ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80804000000a0000040000000000000000000000480100000a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80804000000a0000040000000000000000000000480100000a0000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80804000000a0000040000000000000000000000480100000a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 76, 87, 90, 182, 205, 207, 234, 243, 251] 0x80804000000a0000040000000000000000000000480100000a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

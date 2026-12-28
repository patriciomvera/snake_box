import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6a054)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12d82a)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8)) (leaf 0x10e1d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123816)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x104147) (leaf 0x11a804)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ba2744681d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdfdb836e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1962ac45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12e8ac)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbcd722e2)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf25dd256)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c678c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x128820)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7a0d40e815)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xffdf825e)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdedb624c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf85e925a)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61dc3a873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd8daa248)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb9d6c236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf05d9256)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc024e)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfedf625e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xecdd2254)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe0dba372)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15a2744688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c63867)) (.fork (leaf 0x19224444809) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x10a163) (leaf 0xf45e1258)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe65c5388)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcdd94242)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd0d9a244)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1e61ec39833) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12681c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda13425845) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x79072)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf75e725a)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd7da8248)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x20220438841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8d6a236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12b826)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21d42a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf24e)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11318d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x120810)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f8ae)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x10d1a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1161ed)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43a85d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12a824)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe05b9370)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a2444688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfb5ef25c)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12c8a8)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac678cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe5dc4250)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121892)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1541a815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1005f93f0)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd259d338)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdf5b736c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f636c6585b)) (.fork (leaf 0xee1d439853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbbd702de)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf15db256)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe45c124e)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcad8e240)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd5da4346)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xeddd4254)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12789e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15a2744680d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfc5f13e0)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc39863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f45688d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbfd782ee)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xf55e3258)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe6dc638a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xced96242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc214426811) (leaf 0x122894)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdd5b3364)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12d8aa)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c43786d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124898)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb8569236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xeedd63aa)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac5d8ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10f18d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc8589310)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12f82e)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x620bc1682b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x123896)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4d82302)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfadee25c)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12c828)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1288a0)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121812)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x16629c51883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xffdf83ee)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd1d9c336)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b724c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc357f23c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf8dea25a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba56d236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf0dda256)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc5d8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe3dc037e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xca58d240)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4246)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6565234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xed5d3254)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12781e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63b47586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2944682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c53867)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf4de2258)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe6dc6250)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xce595242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd159b244)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb155b2b4)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141dd)) (.fork (leaf 0x1e61cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12689c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf7de825a)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd85a9248)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb956b236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b8a6)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe35bf37c)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x120890)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10915f) (leaf 0x12a8a4)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10213d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3b47586b)) (.fork (leaf 0x15a2444688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfb5ef3dc)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45288d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf3de0258)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6d8cb)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe65c5250)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130830)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x102a03) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x101147) (leaf 0xb355f2bc)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13a2544681d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x143856))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xdfdb824c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19626c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc3d802fe)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12e82c)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2644b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf1ddc256)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe45c1380)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xff5f73ec)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd65a5348)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x139842))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11b806)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119832048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec568ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe25bd24e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf225c)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b44682d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc05792f0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5702e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf5de4258)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac728e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe75c7250)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac47e4325825a190a191c7bd031106c60d889be862b16545298592840f1cfc10343078252063217fc16f03190a5e14b89c085d31f0c0c442e78c12270a153c44f13890a8615382a1030d0b7e4df81530826069a0b2c7f902ca1ffa162c147042d0b0e0c985fd0c4e17d2160c80114e61ffa0d5c1ab137d0afe445888d03110ae63af891f0f010ad64bb89c4855716644dc42a587520a7e239844a852b202414a429d906e20cc4e8429b86ea0d7414cc3190636061a14bc1690fce0a56406818c821716744dc41098212042c0c54293943e19ea146c723119e2292144c7a50f520622142c2171422084a13ec375137105a64e087e302d21f9a13cc311061a061a138c2ad03e509be18b8315030d09b617982f9031509a67268e5c83b30764655426783b232a2131c1d9194d095e0ec8ca4834b06945df4255834a2ef2129c1a5177509460d28bb8849706945db41b383662ec2124c1b3175d091e0d98bac848b06cc5d5424183662ea20dac1b5172508fe0da8b90847706d45c74237836a2e3211ac1b5171508ce0058b8284630794595422f83ca2ca2116c1e5164d08ae0f28b24845306ec58441db83b62be2113c1db15ed07760ee8aea83db077457441b795b607b40db8acc844b07b4564420f936e13c2104c9b309c1081e4da828c840b26c413e413f936204fa101c725138507de4bb81f58e7622f20f9c36d06b907ae2ea85d713a1078608089ba83b3327c0008ca0834f069c4df41bd80e601b20dcc9bd0c922914323408396022c0c2958083138106d65c38193171106ce5d28ba702ab05544df41a59766065c5da40eb96e62dc45a28a05168d038e5ad80e316b9002e0058b6d16b62d740d1800b03c607945b680eb16362cac59e800b03ca06ec5b680eb16de2d4c5aa8b45168e2ce459481f31631068e5978a03166103ae5ae8b5b162227e4589400b83ea03ac0f28b2d03c62c7c0f08b0f03b62bfc0d981a5036a06e40de81a30016396c72c8a8e8017002c54e41a383462aaa0dec1bd156906e60dc8ac2836b06d456941a5834a2b8a0d9c1d915e103ae0f281e30376076c0ee8b4116862cbc5988b2b16362c745888b1316162be457580eb036e06cc5658acd158e2aec0648ab881d72b6c56a8ad701d607aa0fac1e503c606ec5ab8b59168a2d1c0f78b3d16562c740f9cb09160227cc58141ef968e2d1459789ff166107b60f68ab7031e2ae20f6c1b3157507ae2d589ba83cb2c840ca8b2283c706ec0f08b0c8377078c0f281bb036e06cc56e8adf15ae2b2c5668ac71576031455c41e583ba2bb20f1c1db15f507860f081dd03b22bba0f0c1db15f90776572800315cd076e579819115e907660d281bb15c106960da81a515a106d60dc81b5158106e60de81b9156506f60de81d91cb2395c54641d980162a6a0dec1a3155106ee0d281b7159d06960da81a5157d06d60dc81b5156106e60dc81bb1cae395454541bb80162a620dcc1a3154d06de0d281b3157906960da81a5155d06d60da81b71caa394c54441b780162a5a0dac1a3154906ce0d28aad036606d47288e4f150906d60058a928367068c55041a5834a06cc7298e51150d06ce0058a94834b2a8c0d1c9b5153d002e4d88a9080130024521800a83430024520800a833f002451f800a833b002451e800a8337002451b800a800f0024511800a800b00144f08006832f00144ef8006832b00144ee8006800700144ed8006800300044ec8002832700044eb8002832300044ea8002831f00044e98002831b26dc4d989cc831726d44d889ca831326cc4db89c8830f26c44da89c6830b26b400541839356002a0c0c987001505fe49a800a82fb24cc005417b9256002a0bac86b001505be3a8800682db1d34003416b8e96001a0b4c749000d059e3a2800682cb1d0c00341638e82001a0b0c7170005057e38a800282bb1c4c001415b8e1a002a0acc70b0015055e384800a82a3188400341438c3e001a09ec61d000d04ee30d80068273185c00341358be6000a098c5f1000504be2f78002825b17b4001412b8aa6001a094c551000d049e2a78006823f153400341158a96001a087c549000d04362a380068207151400340ff8a16000a07cc507000d03d6282800681e7140c00340ef8a02001a076c4fd000d03a627d800681cb13e400340e189ee001a06ec4cf000503462658002819f132400140cd898a000a064c4c3000503162608002817f001c25f8004816f001c25e8004816b001c25d80048147001c25c8004813f001c25b8004813b001c25a80048137000c25980008133000c2588000812f000c2578000812b000c25680008127000c25580008123000c2548000811f0024252800a811b0e7400440818536001203cc299000901ae149800480d309c4000406784de0002032c26d0001018e0af800480c3056c002405f82ae001202ec12f0001016e095800080b304a40004057824e000202ac09f0009011e04d800480870264002403f812a001201dc091000900e60468004806b01ac000403380d20002017c05d000900a602c8004804f015c002402580aa0012011c029000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xede4dc8561076d0a9615289c480131054004838b0912128a227c9b90b2e292c0854131938a114c51a844e820b04c44de410182020412050c1950141133622989c48897112c4e2445588aa2712265c64b13790cb619689c08993000438c419d833a24da263c8a51385067e0cf8988892f00143a941a18342125a06cc0d9137113162ca89b88987165c4dc44c1832a155225fc7e9138112f63f289c084e7000413944bb8fce270225cc19302650cc619889c0874f066c1d344b7832201b2069c0d31371035606a89b881af035c4dc40db81b626e225ac18f005506a60d489be8967064c2fa426b800e09aa258c8a7138512be45489c2895b191c4de44ab8c8226f2254c6491379129e32189bc894b22ac4e144a1834226a224fc94b138912764a789c4893700244d74499928e271224ac8a11385124e4a889c4890f25344e244859292271207ec0fd1375113622689c4890716f44dd447f8322144a23ec5c11375119e2db89ba847716fc4dd422d8b7226ea0eec5bb1375068e00484a2815308ec0548b7b16fa2dcc5b880eb034602a45bd80eb16e22dcc5be85cd16ba2d845a581dd165e15a459841a3937204445ad8b611696077459780af166102a6233822d16ba2d6c0d1822d16b611f423380a903ba2d34599822b086201fc11381ed088a089456289e7158d11f61168b5b08ce26e45a38b4b015207720d1cb451696068c0ee40a9965e02a4598447b9ac60e8c6b243ab8dda0eaa237c0b30162061a236c9bf02e205340d34445888a2b62116c22d16c90fbe1f78e2088d30fbc70f4467845a2d9a03fc07f160910c62188b1488cb37ec4908dfc85f7344417d8d1288c7311c34e8c4888bb358c4078d6488a30b5403c82d6889332140da8c8286d3315462b8c47189230ec5108c32869b0d6c4fe836485cf26e406a89fb01a50b6616e89e505b1015e02c8057034d014e02984ef13750a7e4848424835f06bc4df4265836a1bfc4df89bb083a01440d34233829e26fa114c80b100e27420f7c7a70f560a7c4e241e5843608520f1c369070e0d920ddc6270c5e06220dac1b504ca26fa0dac705137506ce2a085b6834b0d344e240e3810607fa06fc6310c66062205cc18f09a5020e17389bc8017112422881a50366076c5d181b50452020c00581bb03c607945c18b71170a2cbc0f780df16622cbc5b98b7116022c0c05c85771371037e5848b1d01c62cc45978b7316e22c4458980df0b4226ea071cb2b16322ca459f8b5301c62da2041c083167208cc0758b4e845308cc075822916a62dac0058b8488a310dc5e6444997be2f3a11fc4371795076e11f8449045a2dac0ed822916a911265c0822d16ca2d6c5ae8b7f16e6281c5b8422d83b62d445a781ef03bb06dc59a41db836e020c59d41b7845a112422881db03ba11140db445180fe2c1a224c431162d111622289bb15aa13bc56b444595aa014c56b44439922001c6494441999a0014667443d99b60ac466e4393887a26ec6c983931b2910f66c9885f1b2910e64de89c31be224446f943ef938638741f78e1a846338f40d08e3e845f39140048e468453020c59f82310862078c58d4083845e020c03f8228810710c458c407f9602020c4dc807f160510de5e08635178510ce65f873d198110c6588808b162510b65b88b730bce17840c6442b9a16347c6908d111a2634145178cfc885313642ca4427831a06540c544238f1e108a212c8fd14ea23da1cec9b906ee0db41ce82aa88471e540c64421921223ea20fc3750815106e2ac84d909a5105e2d182aa881b0554045868f0419102e3ac875f06b910264e188a714da22a2203c7e1138110161858301031507ee02a804303f5100e1f789c287ff11444e243fd938a25dc441894687eb21ec43e818887e719144de43ef92ba118c4e243ed937616ec1e681cb8b8e06320e4c1c90396061a1f5c95910e225421f4c6f113790f9e1fc83fb139d096e4e7825b0436084a1eec73b10050f662cd89b887af072c03643d58eae1d740c443d3814e26ea029c053137d0f461da83b3030d0f3e4e087e714da1fa21e6c9bb0b76040c2db43cb8fc627021e4c8a313850bfe40182ff0ff10f1e10e821480bf0834109805f078b087c0c543c3849e1b4a1e0c5e30bca27421dfc8d1119a232c467818d0bba177c4e843bd9bae234c6ec43bb904220940c641ff83f627c40ff43b99092214c4e843b78a3a1652174c7c505d10eae31286710da50e9637686d28747207c40c818c8743180c45641ad941a06b21cfc887110a06221cec52513810e6e5fe8c128733311c1118c48872f1ce41cac803149e1ff2082c105137504be3f589c081ff03fc0978188871f26fc0d88a0f03550c964608a71118904c60988324870717fc2fa437d9c0a0674703437b8bfe062217fc10f05fd0d1639d89770689041e08389ba86f321441604101937627dc080436f929629ac4a8435986be28c41ad408b8116150c4dd43579a6a352a1aacd9f033636821a8ce2706a10d4e519845286770cec7184351867638ba1a7c8cd119627421a6c4551436112a1a5c9bd0c8a04f4321433d92ee0cf21a4c60303190d1619187f8868311840e68450867f1184228433d8e761fe219dce2b033e38b219cca3506c50cde339867103110c8e3df8322866b1b5453586da862b0c544dc433393721bb42ad8594865f)) (q (ReplayFast.packedGroup 6 0x249445e45f7891a26644e245f58dda01f44dc45f393862564208c71f0791002e1188bcf0822002a2f8cdab111236b2118cb9501062e5a03fc9bd00fe137411845ef9c7608ba208c1db015105b620883f682c7058c0b6880082232dcc0888b708bdb05b40b187fa8bd706241cf8611058517a64de8189037617f42d640c98192031423345e589060394233459382ce164a2f1ca4b025d17864dd818d09d60fb22edc9bb0b8a14d4241441388260fda1c0c381108627022e7c5d10b9e2742042c9770b8501be042806e8b5f1fe42d78803021e06322ebc5410ff107b65fb81c517f106de5f282a081d706dc07581ec8bab33c468240d997ee19445fc402981b200a406a45c3852a0e5416087330a6e06322e0c53d031116fe40685370ffd16f66de8dca8b7730ec25dcc1f184d0eee6b183bb1ac9047e095811f0975047608e818a8b73200c08787f8824317dc259411b96e62dc408d8121031516de6ad8d6e80df01bc25b45b3871a26ea2d8ccad040632ba145c28b04e516be397880302da1e2a2d6c4a701de12a22d5cdcf1bb916861c6834c8b3b110c1c9833b088a08941a8824885d70bac176834c8b371a640c6459986c228b41ae4597984e30ea2cac51f08fd164e0b78800860f043c2684165937615043ff8165060e120a2c5c295031a1cbc40145899376171429b84828b0f118422645838a7a11fa2bfc0f503b915e63cd879713a10e764dc85c50a460aaa13ec27d06ea17141ce427b815602b40c34203840609ec4e04577906a20f41a745758e42133a2b9c211141a084a2b6c0ab015a1442092c9230935048e0928123139d158e4ac89c5080607341ff455f8da2297c36b455d93720efc29884db089d15664e189d1069e243425845578dfa1c0c1a74555879a077407c85308aa718f431b84088aa318a43128188829f053c25c454f821a049c241454d8c4a0e0a2a5c9b90a4a171415545498ae226e441c85250b8a1bb4155416b895e05ac1e4454790e621d40c445458c561b72290c8730a41150e0c381c9026514c646788d1031914be4de862d074906b64df81ad035514b63158909120114ae15680ad0a1d148638f84ce8a37096412f89ce8a331bf437083348a2b2704230807506590d061a089c483ab075c0ea81868a27053425c451187620ebc0c3429f8c560a7a287c03102e612d227ac56b08fd0aee15d82bd030d124643f88810311123e39a84c888f336ec6e642579b5e362c12b44419ace35e221ecd3f1aa510e668b8d2c886f33b4680424599da341a113c227048910ce6268c60884f3134633424b849630da1f7cc23186d0c2e6118c3c809b0134609430197aa2fba150cbd517d1096e12584411871092e125843d1849092e0268439182908d650d845f08b6096a026c04d086e2ffa026c04d04962faa0dec191002609bc0de404d848208d45eb402b801e00340c7804d054200aa148c30b0f261e74180842684ff269427a414188f20502134c49105210956247827e836f06dc12a41ed836e2d840f6843316f109060db824104d22d8a1bec37d07dd110e22183ee8a1b37546f0450b9ba63782284cdb51b8d141e6da8dc48a0b360c13345039ac235d2280cd5f1ae913fe6b08d7289fb357c6b944fb9a6a353227ccd0d1a4513de6878d2289e7343c69244f184a633e20eccc6d03b113be63781d889cb311462c44e19886316226fcc4518b511a660d8c2e8017002c605425596c209020dbc255036e2cda12acb33169908be71a822e849338cc117423f9c6a38e2112ce331c7102a60548bf2801702a40058bf483b708945ec40a988d208fc12a82490152076c5d04469844a2f72224c22517b508be71b822e867738a419d43ef9c2e0fba222ce1308d10df66f7837c888737b41be44319bd610c21c9cde90861099e6c8826684c7363c13143559b1a0d541c98d9886ab0d546d24253997a094a128ccbb04a1091e65b8246848b32cc12241d99902076211bcc7f046d08ae63d822a844f31dc1134441984210f6608843997f610de5f3824b846a2f4a120cb7703d908d62198437049609045cc8b75046910de21b8bc488672d7c134cb33169101fe563807e84632b1403f422f84d208bc1188e42845f08bc725426984d210cc1188e40886708bc724437d86fa380c21c8df886fb0df470644318862380421c8df688630df4705426784ce0e4c6ce426786aa36a2131c2630726366a131c3551b4d095e12b83931b2d095e1aa8da284a7094c12b84331995095e2208cd884a710f4673425184a2094c2198cc884a7110466b4251887a3392123c24704a210cc663425188823352123c43d19c50916122824708663312123c44119a5091621e8ce083b307641228449191d09162218c9c846f099c11b8449191908de2218c9a8457098c1158449191508ae2218c98844f095c11384491911089e2218c96844b089412980a9173a091a112c437179107b60f68251048a08dc5cd41ed886e2f1a03fc22b086201fc11381ed044a111226ec4dd007a26e2269cd8906ee361a20dc1bb07aa0624276841a89a311d41ee43d7832202241eb4133832605c40a68132899f00043aa87370e31128e0c885190a2501b60c8807100d9114e1ba839c87d726f448486090c910e0e0c98382878f0fac4e243c1828e0f1a1dfc8cb119a0f041df4415909e216c42c83d306c5) (q (ReplayFast.packedGroup 6 0x29c1b147498ace1d223a9c18904ca13223a8c31d06b509061e2821682231d3c12081108e9f2cbc0578b308e9b1a14684474b8cc2198c0c44241848203ac2e68b5c8e931bb436a474791fa29dc47d44b38c6212ca3a2c8c314e623123a1c17102e60a623a0c60308111cfe4e283a90ce90dce1b58372880b34442028d128def08ac6288c64875b34441d68d1280c7018c0c5422b8dee08aa113c6f7044d08de37b823689df1bdc27741d98dee076239ec37f13811cbe4cc83aa8e5b0c3c1b6840a8e5702cc02584b4806b11d40fa4033806600d410643db82a60f6a394c053034d1c9e4e2895f0f4e127a25dc87d0d55118e62a836908c612ea392c87d053d1c864c1853f0dd11c5e20084088e2b1c5c53e87148e3b2fdc32b8bf88e3334443ce8d128d3716b434d84a88343117c0d047178fb61f5c24a47158fb61f5c1e44713917a29f445f471192b218ea2c5c5bf0b151c3e37086ef13a1194e32989c08e1b00140c6429793820a5c29286168ca7194c14b46219382202431042218442086c4e7470b802e004414c44a38a66128a0a5c21d02960842384c6110965030e06180c105b51c1e4e287c109311c164e186f9921226f2341c9990d050f664dc83d9148a152a37bcc73049e31c2054c0a917ca2fb22ecc49514fa0f222e9c5d30bb20632378c9bd0dca17c22b7c56b0ade0622375c51d08fd1ba63fc8a790ff51b8e42d884f06c9028641682b106b900fe0c583c500f600e601f80430072028236fc8ff14c223d2367c2a30aad1b364bf849a8a8b266437f855b0a891b2e3e082708b6326f426d85b08d8b2144312c85b06bd188639184d28c2f0a540c68733100516c607484ca86e70dcc4e7455786da0d92272c6210c490f664dc85250b8a0f6226fcddb0861131627284df188e312461f8a211865130e3b188f6822b130c08a84c48aab0cd436a848d138906061e481810961142620189590ce9141e1f38616881f26ec2ab855484cf099c207424784ce141a115c22b048d02a60548c06881f103c2844253881e370a128c2510b62094c67d46a784a233da342c25119e9098e6c08262849f26f412786f91371131e04f84c68c4b026434244918922270a2cec0990d4d15d62ad86fd0b920772287c8730ae913d6331851f09e90ace159850e851b0a344e141bd801a06f22b4c09b0ad10eb63c984050f3a16720a7c3ad029d06c60d889be8bfb19842fe8625096514863d685208d831234201893b07fd081610182048bf717ec5fc430184620c0235fc7630ec20622249c9770925121e4af84868d7335fc13144c7898e270a35bc7a90a7a0b02359c4dd05a91abe3d389c4898f14c430284c68d5b26f426c85f08d57180425946a991062712353c0950f4a1ce434241f79106247c0fb46a58ad20622340c6811385135626a80b88bd70e341b34569812e024c32e85ea815f02bc2b489b888931124283411b823611744e04179907227020a0c14102f100e601c803b03f918de437891f0a590d566b580558c6e35ec1aa40478dda1a22021c04300aa07f201fc03f008e07f2351c9b9055629141ec46a18c561bb436e869f8cd619a40c4469d8fba1f7c1e4469b82a2063208dcd6306863592089c01f003a2dcc5b8811b022626e42e689ba8d2b1bfc4dd469392ca12821f4c3e90d131b5453486d2861334441848d128d0b0fd438f84c8860b344c1828d10888334445178d1284af110412b42b98e760ae2341c6d114aa1b620fac91f03e91a063038909079119fe61d8c50822326e45a38110878b08741e24679861e118422b46779386180c1e44675938a11cc0e6813084cb1ed43dc8188846708cc13243c792ee0f1a333c4d9017119562078dc08ca714940c6464b81161fe20a7c171029d1926336897b12a5190e32189c28c8f270c4ac88710c850f0e2a883c28c8b19944af89528c87131c52c84a48c8319b44bc89528c7f04dc10e81fe8c7b1ce42644211842a27dc10840d3849e07e201bc6f10dda034c01b89b887bb213c1ee463b90e225dc4a9463999fa34746748436839717140e5406183f201840fe4145826e051425c45f1937a181c48484a6822303ac120811116b50b4e1698a2b05b5178e230832c8b3b065c0c64505891a1b62278c0a7137215a436d44d39382178c25e446588ca1672224c4d30a09095e2f884d304ad0d562698354846308c422442278b62089a123c5b1048d09462d88250849716c427841db8462076a054c231015101fe118807f0495096e118807f04b50906118807f048103ae118807f01d511a6005846888871194221437d88ca0df2218c46508610e4e23283928a1317c428445078be2141a131c4d304c5099e2698d8504cd18de2f88db0881f17c46d942618ac215940c441a388ee103c1c882610912068a31ac1530429188e1cc8c548c431ec43d981888c3f02040c544cb937a132c52c83f2836306a450a81b0852334441488d128c3b311c11e8c4885f30be401b82da85530aa415781868c372714336897b093117ce29c87fc8b9b2dcc2e68b708403020c30382008233046408b83e6892312442f981888c3326f426c86f5094d013603f823117ca013230bc2d70c2b0bd417b89ce8c27213c41840d79372035c4f880da8c17139c26b80b88c1301dc10f82008bf72fdc32a89bc8bdf0cec22283510bdd0c96192873b069e) (ReplayFast.packedGroup 6 0x18f244fc65b0b3619ea3e1c40312b21132124c9770f8508961128248870b2dcc2e98b70819326ec2a0885901920e1229cc5270a72130244ec58714720cfa44dca390899225e15185ea8fbf21ec3ef489581d60a82449cd1f0fb52246187888f86da1a5a19fc30f067d048e5b9812316e122366ae8d6e83cf11cc0e6867503ce084212dcc1f04b60e643bf412593020492442c80d10010c0e068869e85fb088418182fc8fd318c43f480de8ca702d404e86528faf19f433d46eb8ac21baa2a2c18d052a130226ac5650122135219cc839067113be376854489c7221c33084e284a313bc12841d983b20942125c4ef04950cee0ec824a847f0cec11f42258676089227dc7d709f520963eb8d488fb71f5c6a340a981521f6a11bcc6b046d1f6660187d8808301044dc47b1815e1ec22e3c5c71371132643984c88fbf1e943ef479b904a271211ec56704791c563cd89c4806b11cc01a46118e2a270a263c0b5098d0ace43a82b28aeb15d44dd42278cd221d4308854c827f020c09f407f80fe089a440c30f06e2166234ac0a70d2a1b5a409c745025a10223d7cd6f1a9e356a3b2c08901f90f5e23a86e880eb01d41eb45958c221eba29fc53f0b291d7e40982128d27210434942138426085c0aa80348b4f0a8c1ba875f146a1d922d1c5a70e06168c11482c089cb2664272871086730ddc19c87e08b6716cc24b442798a2109a17ec2fd078921fe6a78d56892f0a5429884970319217e19b87108e3726643884005831a00141e241f3861e07ca25fc71b097d1f2e32d885e8e671cec3e5460f937615044c185db090617942988745118e183c39981ca88fb232c1a78229107e0f3a1f6c9bb039611f41f645ab9b92270c6db83bd0b55208e14586e887370e6c1854433816a208a03fc07f073210ca43bc30f0d9d21b63b0859c892f1ccc39184968f23141452b87908fbb34743ee436386da0d8a3a7cb5d01d51b5e3a786d690bf1b9c42f874f94c61b6a3a3c86f0e8d1c6638c82268e631cc43a7486b919e1cc4463486984a6373a107c053041d1c661d684328567197415946399a22344c38c85b288831f74220863890cf2194053869490cb02bc36841e584b20792431cc69046d217e32d86e70dad2156288867490a730043ec484991f229fc47a48479a361f720f5c1eb0a610bf617e8220908b07440e98186908723ec53188fe90770e6c61443ad87360fba1acc437075a0d62416cd1b0fba350a320cd5706a908ae632822a86e70a8c1b9861505b516ae28586550b5610e22fcc99910f214b2159c6110d55029602580a505650e162b7818909da02e208ec86f13320e1208bc26b022e0472271c5f90c1a12ca13fc27f09c50e164ac8640849b00c425a41a1849a0e140d0482b831213d629e84f48c8b220c4cc89770c892096235845b09991e4e21b83588e9f1e4c3a74823813a0a5429b837885ab0dd416a48218e4622b23e5c3d50f95207e2ff8260903717fc1ea4819933218ac33286d2902f021c0c545799a2215e468945c789b6171c227441b883606222a2c66d0a89106e0c7841a8b1721642c5481381161ba2408c7330729200e0e5844e8be720342f946eb8cd61baa3fbc96f13a11fce29982c0827326f446886030e8a04e40dc47f1933e18ac369432990de14b218fc31f065211523f7c40309990e264e1818d0a6204f4204436b87120dac1af47ed90960d3a3f5c19307aa159413082890fbd1fa61ea848e8dd714fc37547e78442085a3f2c2950a4a0f3a3d8c55b0ace1ec23f1c6690cd60f5434f83f50fbd1f861c0883906bd123e38f887b091d1f7e38f848e8e231e9c388461390ba126a2f7c7a30c25178605185e08437086c10b43b9877220c226fcd570d7235ac32a80551b9e36f46ee8dcb09be17ba3c2c9c30e461e12264c71f0e6e1322274c71f07951396338867307aa0cdc39b84e48473311c11c8c4888fb293c23e44d589d2037c26a81888fa3072c15547af930607d22c3c9c5061e161a3c7c1950319010622787710f5e0aaa016c02d00811e1e3e881888e9f1e1c523878a8b671e4c0c6408d86e6273c16e808d06cd119639d8859088b15044c186e886a311141a8404d8f1e1d3c02644398b6611921acc359087113ee1ac84fa86af0d641ab407f8e9e1e3c03f425b8e9e1e3c12d40eb8e9e03aa1cdc78f073511a63c7846880171e3c0058c1b18610cee2d9833a86a316cc1a847dd86b234c23edc78f18311f663c78c168faf0d6469947d5933219c433983d501be2402309c7590c251f461cf861111791f2e42c84ed0f011f164c1886f0f871cec4634041808212d222ac9c508aa287422647b3930a1ba23d8c9bb071a0d6a34bc35d14020d922cdc6970b351ebe1c082d48f5b11bc1ad46139072267c2b386128f4326ec2ad88590b1217822f7c5b306fa17ba3cfc95900fa2702213c42704551e6e33888910e0d1e66041814e871f062c136827505b50096012802f071d1e562208cfc8b67388c4c28e2486b3349c1ac8d270f5634a21acc9c1062634a211ec0af0ab616cc1ac4239847a08e40c54791891a1b4a3c7cc0d039e303a311cc33187e188a3afc3750ebd04be4158829025d1e3632a8dce8f131d543ad81888f0b270c46784a48eff10cc113477189ba26f23b7c9c3119e190a3b5cc1f0732309c33f4765871a029c1af475f871a)))) (q (q (ReplayFast.packedGroup 6 0x1f3c3e484d90665048e24582b7138603044dc855b0dda171c0428203121206940e687c308ea048c1b2885b030229f446888cf0792170c0e585ff02ca0a220c0c9c3040621bc321416589b2113a091c9c30b8e26e410183810a9614c4437864281ff073c36b40d1839e1b6a060c465018101de2a085e51306270c2df8164807301dc01c40c181fe0adc46b80d101821c0c37e81b50832122c4e1890903420734042820302460c6c18c831d0e860a642a183f7029a020c43783f9030207fc1e4819b109a201c20182c10262022c23887e68247270c07f82b70916235c06880c1036a02140e6890906ea080c0d2834d054a16643e1847510b602ac1e583c90c86020c2a182750246073400183c50e761d7a091c5310a6e1cec37440d1891601a41da88c8818330cc1cc80ff0b4e2d6c07582310152002c27088d70916068417d8c5d039a36dc4e182b708ba353c6bb8085040610643cd832b1a722f3c0db8c2d0c46218c128890901820c6c18c87430a860fdc04183f919d21a1427b835709fa112409140c181fe0adc24589c31212169c04281cd0f36235c1ba81a1040606941a685990f8611d4238885b070e02bc05583cb0c860e841e487a50f52020c2ff81890aa2150c13a849b0c0e020c06880cd08ce0f340ee808b0a6203d400183f3078a093c100860901820a740c5449b8c1614c427683cc874316fc05789c304060e841e480030bca020c30385ff011614f42a1800104ea06242a883c50c16033427381dd01ea0fcc12782010c12030414e818a82472d6c07581b71b6e270c22e8e11077a21bc1e484b1080625a428488d1119e04c460f876b1b9211c4115850b024633c421587db1ab635bc35c86551b9e37741be822506a210c46ed8dcb1b7a01546b58d571a86211c12287a10efe2d1c33f43cb90de270a14ec2c504b2141a0b2c5310e82059207fc0ff076a01a413d88890406235c1e88299025f0adc245837506ce074c03884b701161e8c1bc88071012202c219889710b606444e18571025e1bf438181ff0bfe180c0c6829d079620c431e86c7093504be4e185e50a62190c2b18475025d126e30581888797270c2ff86be853b270c41b87d311b107fe4e18559121e270c2ac8965079104be39d86e881ff267c4e188d7010a122c0e6832b10a21e8c2b8820309361bf4381886f053a270c43789090c560734428848b0ae21d8c3b080ff12c225943e1831b06320a642a1819301060f2c35f40ff9052270c3d18643025e03fc46588cd100e07fa14ec831065220cc41b829c8c8f14f43fc449b9386235c042848b039a0cac42887a30ae2080c315886f0daa1bbc37088e10ae218ac36a86e10dde270c43789090abe073442887a3091620a43b1876111ca03fc20189610f8604c418d8319053211d42a181930936020c1e5864691c320c41948833123a0a7648b834f053a258432143cb8ab2201c35b40ff879203fc1e548dd8eb218da323c9c30c561afc19486d510622474419864691b30d3c32141eb919623340f540d5849e1bb406a432b86560c84226486d88e6054c10644958c0612521edc47307b518d623986348f5b1b943b2c74b0da519fe02683ee8c8f1bbc370834f121221bc35f89010c86245c4b0870e8c1b309c33f822a83430fec0d041b7860206dc3ec45498bfe0f220d9c6ff036501e615f863c80d701ac03c82f08243183409041ff8e1e1b4a042c1ff137217bc04244479372159c37685490b8e14c2167c9bb02e605c40c3846f0ec902160ff89b90dda122c15b8203059e01a422383b513861ec432388d10a3226ec2e3853107b20e041b2885b0f4e021228cc38d0f590b3e24582b70406106428c830f06360c6418e874307ee1c1443689bb1386256443c83c90106150c167872a8a33122c28c82b708320e3434b805106b602cc05882c705e20b34032864907ed14664dd81ff13720adc24587b10dda080c2e389c312b2242443c86770a3121b638281ff13721bb4101855b0b8e270c4ac887909a7134c33b82948c9305c40c3451984061e9c14a84d3064e0d944bb885b0b8507fe0ff8375056e122c3d382030c5621b422389c30bd6191c4dd85710a321922436c8d7040621b418d83190e0a270c4ac88790792020c2a1486d9386256410188790c8607fc1ba82b7091617ac4dd85710c561e9c28c86499196233443688790ae2266c428885f0ec614b4418891d053907fe1ba81ff091601a422383b511b107fe4cc82b709161e9c4e1895910f219240e6890904060f2404186770d0218ac46b8133053207fa46cc27b0b31235e027852a83ff07344ac85a713760dd43d3834d0b32216c057827b000209d44bb863b10be170c273800309ae0f140ff842f0ae6022c2f2823b0d6203d41f948c984f60a6a30bc6650dca1b621d0c6170a620e82462c48d13322712461c9690c021aac29486e702aa0a4c10a46d98da6295c36c48c18dce159c36947d798a208da25dc9690c021f5c25d427f918e2974461420f84fe083a302c09f0c0a227a45fc55b0f95032606f887d07ea26ec37f80c8917b010c0c548ab9a3e13ea307c60f13750c0e0b0830291530dd434b488f84c21f2a13cc09d077508fe13c888e845f08fc117460f90b2183a29dc53b08cd19e60e6867884c735ac13145eb814e17aa453c6a71a1122960018294914711bc2f548a18e3e) (ReplayFast.packedGroup 6 0x1bb42ad85c713860ea444488c511de0f7c4c688e311b626542ce8041138617141df832a8083113c02084d90b1a147413a881303110d9e4e185c5062a29b442c82548697270c298832b862a10242b1860308ea0cca0ccc32b13721bb42ad85c71386263447188db132a204c0cc87c904e90d264e1832b0bfe26e4376855b0b8e066420487c907b214c2199c29510220632195c9b90dda156c2e389c30512136422785c50a620cac32187cd0f8e0cca195c7cf0f920cca13ec0ff076a0ecc462827b04d30adc46b829a82cb21341a740ff84d2231407f88ef131a23a44718995056e270c48489b90dda156c2e3862b039a161c13e83190e860c6c1a58419056e1d0c1fb83f907f607342c3879b138624244dc86ed0ab6171c315818f02ca0cac09c859d052a21641a4434b8532150c0c9814f01060fac253815109b20a542ce81890a7a14741e78585119e11f40ad854484fb07342c381a50f860a9423a86210272063413e85c28693270c16086b70a6e06242988812865707344e189b900ca1424239800902a618840f2832b09ba0dca13ec27d10b60d920b2c2b70e861bac2a086ff138624242ad86ed0c5621640c789c302ca180c2ff829503121ffc38f84750fde134a0b2c9c3094e102426e81650e56176a195c9b90ab61bb41a5832a84d3235c1ba80ff0c5601941a483190e860c6c14c8845032623a447188db1386053c2a18083026e0d9c4e18995131a23bc31586e10d7a09a4426834e84d3167446888cb119e08a435b82c1031214dc134436787d6129c2d684dd05a609b446781950711053e2048083029e12e40aa8744828b0514143818a86930adc46289c312120d3442d80ff034a11d42df837506ba02bc46b862b00ca23bc47481cd0f86167418a860b06920adc46285a711d203fc4e18909069a216c0d284650c560dd41ae80af11de07343e184750b7e0c54305859d0f360e2c1c381a100ca1ad435d85e5011614f40c482ab0706055410d43498b5a020c2ff8133031214f41e34315938614c42578785069103fe46289c312120c74315845508060c5447488c5063a0adc07f8375069a0e1c22a81a508e6117c2018471039a1e6c23a87a90f4a270c032836701161fd4155821b02aa238c3894367918a0adc1ba835d015e0d341c3885b11ae169c20c89c3121218ac03283c7032605c4099814d03120fdc04188ef131a26541fc83e7095e182c28d80070a621ca41a785d104750c564dc86ed0ab60a3c474819885bb18640c4419993861e140cc860311a212ba0ccc9b90ab6270c195818d09b20f6414487c70a91045e1628199022d0aae30a83e705b903fe47485410dfe0adc462831d034a11d43d289c3121218ac15585a7071a1a5c4dc875106ee1bb42ad84f101fe1a7c3e184d9089e0d2c18a85a906561f341d386e885571bfc462831d034a11d43d487a513862424315836713721bb42ad80ff0f860f2439187cd0f8e0aac2a581cb0c060e821e4c9b90ab61bb42a089c30c860f2433b85ff0312136422784cb065617242e5817d02ce23543748183131a27421e3c34d0536216c411827a874f059c32143a18d3612ba1b3c541118a069423a82b706ea0d341ae885b015e1ba43bd81b2865726e43768802864f1afc194432183ba0f340f54039878a00e40c542cd923e1f52116c23b14ae08b2140c6ed0595019614080650466270a165c2610da507060e0818a85930e1c1d3428180ca26644e242698c16063210dc2590435097e4e28665090d08ce4e287a7078d081e4e78221048607f2004c47704be0022102c27b06ea0d9a0c0c6650e2105b612e82de8183067c4e84085851220aa035c1730c91019e0aa81a680cb0adc24583270bde01940338321083203044dd8051065601ac102828104d20c9c18d8743040e270c032874312121bb418e8067018226ec04283a90c5605b4166835f08de07440a78181046619d412e83a0840f081c17882cb05921cac1e883f68743077c31a423384661f8c278432b81820e344dd4327938603044dd89b903a6169a163c25d10d90a760db8bce80cb122c032419b838206c2032c2b7018226ec0328069076a0ea4028841903350a5e11386eb03110a3e26d844f01ea132a13ac55d077e1494351419b871a228c0358327058e08140cd82f080cb0adc13a80c1137617bc02884190d2e0e3416682c706b60bc41fb80b301620194324427584ea26e20e9c99f11b901b60e9806c84eb03044dd82b706ea17aa091c2b70b4103060918321063a270c06089b90ab61bb42e3808504060c6c484827511120f4442c825484eb07344e18909040621bc2698403026211d40ff858a84ab07fc14a818f13860b0435b85370a62125c20485ff03121da431e41ff9386180c46884b08337081c12a828e8303063c26c82990f32129a0b2c593031a180c34d4123891603044dc81231072270c2ad86ed0b8e021410187a310a2073422381651112190c2b184750b86180c48484b082cb270c1018909034a0cac3e18475092a0a5a091c0c11386048c15b848b076a01a428c88891212270c4dc855b0dda171c101885902ca1bf43818181138626e41ec880d0a6e210441f82c1069e1f2432141818a62190c25885630c0611d40c684970b8617b43e787c9082d05964e189b90ab61bb42e385890a62190c25885630bfe180c23a85c30512)) (q (ReplayFast.packedGroup 6 0x156c2b3856113761ec41c6874306360c641af890900da0f4401584dd0c5618dc40d84a680cb07344e1890910de019203bc347052a270c1608537031a0d2c3918255053101961a382950b860b0423a89770a6e0192037c0071372270c245806f0dda0104315807714d21b4a03bc62b00de1bb402086d480df1064057855b0ace26ec3d8838d063a1d0c18d831906be01b444483d1063e1d5c114406d8ab626ec2b2856107ee0fd4168872b0fd6061a032c4cd08060c5202bc4810341001e00389bb09160294028841903060dd414c85ea80131bfc1bb40079386235c003888907660ed41e8829906f609ec0c880090aa21c7c0974009800e0ecc1da837b0f46235c14c83d104f601b40458379100e122c102838b070e10cc428857106ea17ac03888451112019417c81a113861194037805708020fe419582210bca1bf438180090c0e0804071824308b60aaa02bc38b09160dd42f581a105b20bdc17182fd04da065c0a382950bca06d40d88215037e11ac046400988021c5c2d686ef069d001e032848b11ae001c0c8853d0082026404889c3083218ac2b581cd10be0024428807712121ea41bc8807101621bc1a38295011e05c424588d705320694238879b083206841f182d905ee0bd430a80570a3609ec0c3820500da01bc171820b04da06fc0d4408f87ee144c04187170c2216b446585830d621c3c48e897d0c2501de14c8187034a0a2c1eb40098916010400381cd013202444e18065083218ac42f85871a7238441de8bcf03b602a400587a909ea307c61584c50a7a06444848ce911ae0dd422e8d4f05f636dc6bb85a7074e0dec5ad806b01d621bc1fb81b7068e309c6208369049600242b587a90dfe19ac03b88650c49002661983990f36150c3b58c5d010604dc11b87170d0a233c46984f7070a00241ab8dc909fa112408c4007800e074c4e14007800e010420c848b0c5607342d389c3121201941ba886f068e023c05d8959030225dc388811d0f0a19c406381710a260fdc04181370e2e124446588cd03662174426870f028902ee20c89c3091624244378347000e01945e781db0152002c2d38b5b01d606dc61684c5008218ac0e68d77077a33a41ba845d1a9e0bec6db8e110b0e34e405d808f138621bc0038041091618ac0e685a71212235c03286ff044e150403b83a710ba21341bd81710daa1bbc370834f0aa6053c47288a10182062205dcc330c460e643cd824b18ba218c34284f706ae13f422480bb02e2144c1fb8083026e1c5c46788d3070a00246e481188177122c3cd89c312120dd417c81a111ae0a641bd834d034a09cc1c3838b08ea0a0c15583c50486096405d41b38b7e170c34d84d709ce1ac42bf84ac818f0dd417c88d709160a641bd8269069a0f1c13982e101160a0c16980c3078a031c1c481fc8233142c08c8145894e1a6c26e819504da0b4a08cc0eb036e1bb43728b47183e1dac026822b07de33c43bf842b048a1f6c42383b680131064245817107ee05341ba82f9034211cc45b83db001222e40f28145072a0aac30a8119101e0b22060c4ed0171023e4e1886f000e122c0578269032615bc1ea88a0800f010420c848b0c5607342d389c3121201940d088d706ea0c743d3835d0f860d340d2844d10b60e1c1c5847508b621bc1558007011e090c10d89c310de02bc53c86ff0a8206cc43384450bca1b542418303062a1bbc194854f0ba2245c48e88b10181086e11082590176064c0b8814d0a260a241fb821b0106022c38b86e9116224040d780cd038612b205dc48b069a270c3e1837506ba09ec1e382730a6e0b8418a82d30186137405d820104d6195c2564287850e0bcc17843b79ab6350c6b784de874f005c18c83c708ea06921c4c42f0ae50dee245827b04d10dde335855e86e709ec1ae436781b21c740c6435b8dca181c25443479386180c4688408865707344e1888906960c54298843514da25a420481ff000b0014071431f914208a214bc5270cf509f6293889e8453063c0528297137101de4dd86ff00ed06660da81a683070974236411790e62282020c04113322712081c6fd045101064cf804080af11540d281cd08b6088423a89cf0a36090c145827305061ba40458541022e085a020c999008226ec1c682b7118a015c1d983b5138611bc28c87510e860a64484818f0e56137413e89b90dda1f841db862b11de123c1bd84a680af01044dd88c502060c643a1831b11de015c02085a71375015e4dc805708320adc3a183f7071a02bc1af89c30b3a098416881930305015e0cc80b308de1064028884504ba015c099419993720adc462804113760e341af87e1138626e437682b7118a2654474898d08320fdc46d827505a21024395819884fb169c4dd41998106150a0c1c72b0531048e4c185f28207236c47489c3008226ec462812313721bb415b838d06b602bc34b83810c56066446280411376048c4dc82b70d2e0e041c6835b015e040c201845482071bb4315806501fe136c26c83150512114c08181930bfe11bc0d28409051611d43748183131a09d20ccc19908aa0c7c20186210ca60c520ccc9b9051d03fe4dc8115062a0a3a020c99901fe09f41da8041063a1d0c14c888913721bb42ad85c71386242402782b700ca0f7c1b3844f09ba1acc1a384b4808303fc44483a904fa0adc03281991372) (q (ReplayFast.packedGroup 6 0x1fa188c6e5103101d6188807488db0dd4156835e83c303b42d740dd9332270c0f0848b01ba18dc4de40dd815e037439684e5138107864cc8883137a0a7c4e1410783c2216c083429b855a0a6a231c4e30311116e4e186ab0c0222d4257444f821a14c21cbc62b1332185a191c7a5072d01e604d832300f1111e01e84a68793270c4b483c881db03b43c040d781ae26e2220c441108d04f609e8151081111163e089c482f31d643dd830f02f220c221cc46109160ea422b4437908e1f743ca8436885f10bc4e04435938210bc422420d8e7a0832023c62b008d10864378420836f1d3c0db419d919606720eec97703b90fde156848b07ed011e2b3804684bf27143d3825e886726f448481b885b3271423988c5039a0b62217c37f071110ae09b886285ab080c16a419b8336358a18bc9c1062e145220bc37106e5104627984f70f2a3422150c1110541069e0a981a687f71b9c294896905e10fae4cf88c087c72fb442943db937615bc29d818887b30aa41ebc37506e50e161c289c2879b25dc3d38952879717644e143c9938621cc20843c7987e3152183c3070ffd0d4e38e8352874b02741d243b78a52167a1d3c63110de0acc17a43a5813e1782197c4030f3e0cb2190c53104fd018e484832e80770c844dd402782a6009c31a886d0076018a094c1291389069e0d389be874726343798692872b26644e240ed81da1e2a1c5c5850b020f3a0d3c41d034d0b263dc8646838f271423982c8838b26f448484d905f5070e0e189cf038e06e20d5c1c503550e264e0807d08c208321c3c99b120e1bcc41e895709410e162528a5b09610cf6303864c856718c4159433392fa1c0c48e8612858b0cf44e2421d843a0b120cdc19b1ac90a9e1ea82a6814702dc05180bf13060cca1c0c789109e1e021bdc13d028619ea0b9c62b074905b65ad80a51689012e4df8173009605b21bbc9c310de1a021b7c59b052a14e40c643698a4e13021b0c62b133e05121a9c0d90f1e03fa1a5c91f07aa23ea1a4c1890e6a1d4a19fc3f50a590cf643c833c8597247c435414993320b2a031c0630292062a0ddc9bd1386181c484832703760e82016c2bd00590cf64ad82be86570ed414c4329861e122c0d043279386181c484816a864b247c124431f800e26f211dc997047506fe6a18d5d0a06112428581bf0871035e05380d6854f220c48f88f484771d6c4de8637138504a64bb82a714ce126208ac9bb022a14dc094823a86071d5c3ef42fd938a226c1ff42fb937a154425342f9938a0c8c1fe410f8252043c116412b825614c20cbc08b032d0bde05481db179d05de4de862d02ed08264dc803d04110bd633088c2808301044de415982b2168a064c87b01910bce32e84ba851f267c1934285851e26f20f3c1e71389084e142821284530ea41144077812601da080c06b02010b3644182cc85e302fc3024079813201e2174c0af0d290b8e04a84d4840b0244102416d82da26fa037c06f137d0b863d4853e85b30cfc4e242d3913a2712168c0b70ca50b3e3d38644859327141a9844a857f271424e8a7b09090aee1b789c4845b08b44dd42b78f521baa155c7a909e90a9e24989c48517122c15688908507008400e80fe84eb199437386d8841b08344e04273938217d4100426d8c561eb2135c9830bad09a613a89b880c706bc013806284b3242418a42558aa21eb2121c9c100fa0cb40d9c9c310f206ca11bc0b7043508ce32b83f28457080c1964229891611cc33c422189120e2c1b2421b9376072c0c6853704750866332895b093908564de86ed0d66129a106c2770659082e4de86f50be1070e0e181b8838b062c0e281b8840b247c399420193821184187832c83fb1b9c3a586d8804f06bc01381a683db1b5453286d0828b051447c41eb82aa069a0eec66512b6127a0e0c84f12ee1cec3db85b8837f37746e786550d7221fc6b841b38806118424e41a18806256c22a419b902a20744e84197909e0cf2083c64b020d01566b680548307000c1d1418182a6097410c4171857e062417484ce82c7256c0a7c7b70c75023604689c4828f26fc20c80510305051654188f6826f309c3118c4108c504d642787590e761e02097c85b10a20d8208ec66308fd04664dd853103d613ac0ee411590b214dc4024101830e0aec39540ff97ee2fe44df81ed038103f637e89d0818f1cec3d940c18e7621643c040bb856e08f2047c85b071a1622003c2b7000d023623982a680ef0afc3844067836a019a037c147033501062d68314800f270c0038041046501b64e187230edd01964e1890910de0d1a015c35709f9001e245800713721bb44e1806d00ca26ec028825d00de22241d983b5011e0e3423782cf01fa0ce40808909011602241a383d10056137422781150bce063424b876d02c501be4e1886f000e26e402086ed00de270c0368065137618ac03b828f12120d1c14a89bb071a097402881cd0c6e1ddc3ae82c109a2139404581a5041a03f418c808c811f0c743d18518811b05342374077938626e44848693039a0c743d181ef0f4e1f0c34b81a508ea1b4c43789b90702270c1478909062a03fc22984d90bbe17741448135064901964e18007137201b437685c710b2019444483b512120d2403b40659386001c42c89b90dda01b42e3806513862424437834880db1bb40208419015e) (ReplayFast.packedGroup 6 0xbe603786e70dad07b648f830f05ea01bc3bc877d054621dc448808f13760e94276839f0e0a210c4e18531039f270c43786e70dae19840e789bd0c56134c48481ed05ba12bc471873909760ffa12cc9c310de096217ac2f50c5626f217ac99f00de159c0f6416d81d605b408841638cca266c0b1406f80de270c36189bd0c6e198c33083d480ff0a0c03f4185830a1fda141cc3b038108fe2b2856107e908ae31882f8837f005c00a82a9047d066e423849482e30e14201822a82af09ec4404099815e1b4a037c06f138a266416289c280df270c04c88c500de21bc14f89bc813302640ab89c113860fec29486e7137a18ac2d881be82af0fcc04c86ff137622444e1806f056221bc48f8843121226f204cc157138202644e186c914c601bc0da873b123e21bc4b485290dce26f42d889090c0e10840dc867b0ece1dd41bd812b092e0bd4240834a82af0fcc1878283095a02646bb89c300de1cec48f886f001612242628ce9050611dc24f824b18ba218c24786c914c626344cc89951bca353c37389bd0b622424303842103721d9c3bc877502ae066c6898cfd1b6e1d3445584fd089210a469d869d02e110a670888931ab635bc35c82d90b55026603789c3137a10a404880990ac209b2019c3b10065066e0cd847a885326f44848607053e1c9443d82dc87e7159c37387f113790cfe1b682a311450bce678842885bf247c26642c389da0212037c48b0dce0b0c4ca8999131a298c36488ef11c623a446d806f07e20b7c4e183f306b6055c4de8607036a1b9c2948303067e0bcc15b82dc867f1b9c1ad852912d20dec19f43f3876e270216fc0e901c20fca037c9c30586267c46d88e911c623bc3648a63131a26644ca86e700a616c41ad81570dce1ab40da806f0dfe26ec14589c10a520c0c179843880df1b9c2f88771137a0ab416f8139067e2704448836d061e26ec1b283b707be0b5c03782e50e6110e615b8188876f0c3c2308454867f1cec4de86070dce14a44b48117096a19ec240810d05ba0bd425d87ed018d0b0e16189c1067e0a2c4dd8a5702e626f219fc9bd0ace05ca161c9bd138605cc29486e712d2181c149862b060606d42b2856104c20fd417982c305ea05540e6891f042e0cfc0458775018d0e6e41d839a85bb26f42a882dc85ff22bc17f41718c0e1b9c294896902e219ec09583408337193c0cd412b889e04aa072c0e5076d0a0e5ae85b516b506ae181808480df18ac484835b00de1b9c2f8877110de181c10a845104060ddc25881a10d360f940ca81aa837f25a44378607121219ec34c84b480ff34ec6788d05085206fc220828301b201fa214c49109a906fe69d81be85eb073417a417181ca03840b843b781c2042a10cc9c510e2086219ac8750d550c5e43a854c852f21544e2411f9382047c14b4179909e05e2139c093012a10a2135c30f06da225a124cc3307321c62122c3990c1907061cc86f6826b01f42f14039923e04d200ec01f003a006412786e50dda00e44dc41718dce0eda0afc9c5108a0b4a03cc079138504ce00781d50265053e42c826a80f301e44de871f13820db410189bf0002053c18b806a829f1c7c4e0836d0406053c0da80dd04e618ac19a414f829e0ab4245871f13820c3c1b683650382057c0b8897700a60b7c156848b13820c3c1b6836510b6222c39b85b90a62247c12440798eae01e2114ccf30489070642d8737123e1d5c3c04171923e1d5c0a78737091603b442d82ad099227041878556829f053c0e7884f038214844e0830f0e6e1d54445891f01da14c412484bb0871053e04d80950a42270404c81711116265c0a788990452247c1244287855a0dd414344c98f4e1322143c48b06e5014620e8051071a0a1a120c8170481137615688a889af27143de861a875b0d4c1d644d59126126c3ca8d0489a7181c4e144cf812e02643398280899b0f5436f411182221f645f282a08997216c20a8a3506bd130615689c3123e0ac425e89bc87ff100c4ad83fe8257261425d812b0ff5113e22784ba897b18ac21044bb930a11cc46344b9918a122c03144b5831a14c441044ad979e03aa252cbcf07dd128e29b8884894327044b484bc88530984376842886b70d6c4de449f890e188a24ec2b106ea1d6434b40eb81d61f645f28894885711a4215447d8616121c262862308f9126e69087da892b348441244939a4213ea208c6a7082112463538d0a891f1a1420842f785ee30aa244c2f71859002e17b800a815302a46154487815230b2185c0a900150136026830a87df01341f74301809a30a2088c111060108c6088823081d703ac18041c581220712013c027137d0d263c48348850b0a144dc4485923e1d1a10cc21913890cbe4ac832e80ef19bc03b42e381260b8a240c7a9094501d6058807480f3025403c42c990a20b22199c995066500b6059802c840b024c10241178f4a045a170c65f05c109964288265106111fe674829c841b0c34106442b898a10aa23ec86303b110ae21581d8853b0a7417b433b98660e64270429d80160a7461584c518ba0cea23bc0eb046111d64cc8879053d0a7660f8c5d067611d423b829d01d604445ae8b470dfe22fa1e3cc3307320f1a23bcc3300160e642704475801630b426244718dfe22fa237c2f7183e002c61584c4806700cc01181868507211c21b82910506))))) (q (q (q (ReplayFast.packedGroup 6 0x264066834d0e96216c39c816102ba07fc17f84b080e701c44de862b0de2242430386e501da01cc444829f0bee26344cf891f00fe108406687570e9602e44b480c3014e26ec42c81f10081030e03889bd0c561bc448f8421019a1d5c0398889053e17dc4c6899f01da01fc05c89090c0e25a43a586e5039a0ac41ba85ad083e058c3d580db09c612cc14a84b505ba09740f840b98eae26f431586f1019a1d2c15883750e76247c444890906b6181c37280ed13820c3c3968891082a02bc2b687830db605d40bf8185070a05c43cb8203018501ce4de807112121b94303862b0b5a1bc407682a1090a21bc48f85f7131a10841ba807f056203343ab874b00e60ac41ba873b123e21bc484860701da0c3c3968891082a02bc3c18175034212ba039c9c112d202e40e680db09c612cc25a81550a4e19ec149810d00e6029c1088163018d036e4b489bd0c56247c21087570de203343a582b106ea21bc484835b0dca181c2d680ed069606ac144851f13760dec0538295096a058c3f940b992d221bc4de89090dca181c31585ad0d4a069c28f82f1096901ce4dd885903e101c6038848b01d901c60398071000e26f2038c0ed03d21cec1d983b5026626ec42c807312d222244de86e506ea043c4de86070dca07a439d81d1026626ec42c8073055625a444487a30a4215c42a8812f026626ec03982ab03d214842a885710f460ab41ba86070dca07441d983b504f621644b488890802243448780710aa226ec2b8873b0cc21d2c1c087890c16045405c80db0c8501c60f880f50636075c03889bb096e022c116815908cd03d639d888907a2063c018891f03120b5c3c1812101e904be20485ad008204540f886610701043e16f87ab09460b1207ac79d0b65036e01e82d480e703b409989bb03d20ecc1da827b13820dc4187812f00fe09ac0ab89bd0c0e1b9444488d707a207540c88073037a022c116890902e2233c46881cb0ba6036c01e84ab05f603d43da8531021e0de2135c1d101da270418781e9076a0ecc01c8286822b1cec4dd8859115e04542984175937621644688175081d07a607681e9063e04cc4dd826b0cc208140d5426b83d20c7c39d807f137a1b9409989bb10b2247c3c0862b11de1b620f8c9bb0a4e14dc33d8127045907a607689bd0c0e2704194830f12120dd41e582030269058e42784ca826703b405282ad06ea058c4de8007014e01fc39d827d0532247c0c981330cc60e0426583d50f0104ce18c80a506560a640998193137a0ab44848163000e247c39d807f06ea181c37280a704d6132c3c088f3060623bc22381e903e20a04173427d937a074c26e426b83a626f20b1c9c103a2058c053826b00720a2a0b1c9c503ba1f040b184dc834f02dc13e407f819e01fa027c1a7004e013c0ea417182e212ba0bac9bb02ea108c29b822c830b26ec37e840f030a231a10cc8c509160862161c2a306c50a0e314866683a3033c0e841ed80160cea0e3c3ad0efd06760e381ed0505036606c871d03390a86437829e837f198431883ea82bf06fc0af427197ca0a82111c6ff07b5083e6798d05088100866248223188d007e010801f0809027e04e809f0c7102fe05b80bf0c71006e00c801b080907764e2887103b9082667482f283a301fc076c9c50cca03b20e3cbcf0221067638680fe823b27040e8826f086901fe0e6807e818b14cc28b811c80ff01fc4b480c510de26f43728607121218ac2d68a4705861cec33084e3052a12d429b845b0ff503a64ca86cc818b26f43728607121218ac2d680c481c3245c481819c818b0824253407f80fe038407489bd12120be203fc3bd137227041bf8d3b08fe2d1c11889bd179e1b94088820f1aee0c3c03f89c1041e0c3c4dc8053051614ac13889bb01560f444de8397076d01fe6f2886f0c561bc45f280c50412247c14f8475084238443ab849d01421d9c3bc874b16b602bc1b98d1319fa317436b8c33093e13e42d28db710c60d5c5b9807f038e372203fcbcf022226f4674830100fd083e0e989bc841303141078208838f071c1d783b105bd0e860f68c3a86e7196c174433d923e1f12193c46b08ad0be6372862b06790b0e18182c285eb173c24142df89820dca162c9c3137a18ac4848607064e0e8211ec2a304790ace4e289770e4d047e21b8d4281db266416240cf819e270407682cf138903b637380ed0cc601bc2b086d681db1b9c03780ed039e033c4e0811f04c20c0c4e1411f8aaa037c18189c281db03b406789c113860acc0378303111d03b606789c10a520bd437380ed015e156c2b289bb073e09744e189690606098406f874b0326180419a829302aa073410982110116022406382a910b61d443f0811f03750b7616084d1081904ee39d891f118e04ec0fa41ed86022f3a076c6e700de033c4e089c30dae19844de89090c0e0f2416e40cf8dce033c331856100de1b5a067c06f019e15940f680cf0ab626ec2b2839f05ea01bc373828b01da23140e782df137907b64e289990cca08ac34141cf8cc218c428240ed85ea156c4dd828b015e247c39689c3097a26f2067c06f0dce03b44e2866513321b74067822a81db01bc37380ed0aaa18ac4de40ed8e76247c187836d05ea01bc0f682f90cc20f541d282ad05161b8c4e180ed0b1214c40e743a585f219841ea891f138621bc42189091379) (ReplayFast.packedGroup 6 0xa4c0da8b5d030a353c2168635093e11f46e4886301ca0ca2079c9b901e6270c18189c081e709840c489b9138627044b4886f0dce198c24082c481c326e44e18ce9138225a443780e118660b3c22e85291a7231746bb86e7168a08c44df825d01e6138c3188661066a18040aa8399039a0a341498185074e353c2168635042e127c23e8dc90116218c247804105e61bdc0398b5d067503ce4dc80f313860c0c4e040f384c206244dc89c3138225a443786e70cc6120416240ef8136198414040e598660672070c9b91376156c4e085290dce270c4b480e10c62198419a86010dae05540e68293036a0e9c10b808b00e501066db8041061503864e089c312d226ec155839f1372156c19985290dce0a240c4862102d21c7c42084c70942072c14a810b01ca03bc07983ed01c2040a095c39f0e76247c4dc86e7060606243a586d7039a06d40954117822e0622095c9b90a521b9c4b48601074e04ac33d40f981ca1e0c07980f882d326e42ad89c10a521b9c4b482d708c605a21a9c84913850bc667e82f119d217520afcdc902bd05c61b6817083ef0d4c1ac41eb83ee0bbc17681ea861711241ab419988921ae40cc417185461aca09ac19b026a05c42248d3b0a161174185411f8452047a1acc9c312d20962180c15106010bae22e82ea86af16dc35c815e83331e340ac819884f3181c219405584f202d402a41c599fa07120ccc10d02fa066213ccd3913820d5413c805599fa01520b4c9b902d21f420afc9c31b6e0ef40af43278e9a17540cd81350646112469d850b08ba0c9a1a9c9b90dea171a191c82d05ea02cc1914171833620b417a80b302e10d4669d882c868b18ac3a4433b82c60e8217fcddb05fd0bd66a782f4808f267c023432388920c8a0afc50b02bd0c8e285832286531044179802b0b6e05c622486b902e10c2e2db80f50d720c2c11741718f1a0564074817d02e10c9e2db832381ea1ae4112830b8f1a0c060be80da85ff377c21840e99bba03a20becddd02f90bee6de847885f333cc24840f59bca03d2086cde5021904d6455813485eb124c09a42f1892613f2175c49309fd0b9e12786d2823304644dd404f809e26fa16fc37505bd083e10789c485c709440ae42dd90c610ac0ae42d5871a21da11fc1f3047e0a7a119c9bd0c5627041fd820b05aa136c3d2823285af27044b484e883a307444e042d58cb6270429486ed12d2181c33d83fb12120adc31586f10d5a17a41fa81890b360a541c18723080e19f42bd87ca8467270414a89690c420e2c1b74125932a0492058c7a303de02c43a841b9937a1bb44dd855b0c562424119821b0c0619440dc4233937a136c119423d847a26e2161c30308350aee4de86f50c5e1ab2092c857024906ae0d589c4855f2d144dc89bb16b617341f7422d937226ec2e6822c850f27144bb887112b21e9c15d4283813e11ea140c2ab01be1b6213ec8590945051622c8326816721fc0a240b1816202cc2884223844626ea13ac86f123e183a139c9bb10a2162203bc5ff00ed031e4cf80c684d714f403942538c56242c4c6842483c3216c1c681e0845b2d145ad84a4845726e42ad86ed0b8d01de3138076841f19cc3df84988187247c43080c2809b307c5e7804d07321bda066c633019907ce376862b0d1107c61c682c283d326640b941d7815204520eacce905e507463f2818c8043218c10480210ded07161078d4280e32714038889081f303e408541bd919e086a0ddc2ad03e501561aa805502360d6421e41ab93320ff20d3c9c30d021c7c0dd4129938a1edc4cb888302510666083822e82bf1e346f2815e8323221c2ca417f86a60f8a08cc8cd119605fc08c4185979e04420bfc53505e905f66f283928287050c2e1403d807a270a0bcc68b0d1a1fe20bac319020104963808124829f1cec0a7417181b608ba0b2cd57013e20b20b1c0eb179d057e07a8ddd02be08920b0c8590b820d120afc39301b505466de815082bb33a4247415b84a614320acc6550a19054632a8dd0828b35746b841359ab61402099cd5b1ae104be18584e0822b0c2c262400b80161312087c469098904367078442820f383c1a840f59c22110a074ce1106f9036e7088350809f107402740cd94c608aa063c56702f1025604a81c481871c0407440b9826a2702028c2a300a1025e2b2828280ff09cc4dc404d80fe013203bc09700ed02863ae82e2810b17dc050407f82220c02039c859018d0116022810680e30abc0af4063933209d2020c35709fd00f603889bd121218ac437803d133e0d84261882f0ec21eb201ec07110de01cc4de862b0de224241ad86e50c0e16b4076803d12d2010424684b9028a03342d389bb0f221d2c38f88ad02a222bc14a8322808300f4038886f00e626f431586f11212181c076807f00c625a443789bd121218ac1ad86e50c0e16b4076898d132a169c4dd83470082102414a853702fa23342e78369045a056c0b24063828a018c06685a7137610241e488b30bfa021202ec5a7137500f603889bd01da00f424682a0807b01c407689c1061e0dc44378073137a242437286070c5616b43788599017201cc07689c1061e0dc42cc80a7137a02bc4dd833300fe21bc31586f1007a2424303898d054621dc42d82e505de0bac16d820304ee0ddc2588417034200ec0a6805d033102e60a282a300c6)) (q (ReplayFast.packedGroup 6 0x242410585ad02c5023e0c2808e80ff0264028848b137a26fc4dc856702e202d40b9809d012e01441a2806f028e01fa05ac9b902e6148c4e0880d10721e8c1e789c2813b02dc04e80b51372159c139806f137226ec428821a812f1ee4062407f82e626e42b38171013201fc413882901c2025c094407f937205cc29185670dce05c404c839d00fe26ec094c255000204a20b9c09900a2122c4de805102e6270400389be82e726fc4dc8567137a05c404c805102e60d140df866300de1afc04b826d000205ec4dd8147025105ee1cf86bf137226f431585670dce05c413283330dfa20f441a89c3058a09e4147896302f627420c2c06f01c105fe3c6815901d105c602889bd02fe05c402889b9118a02644cf828b037621dc057885b011e038403789be82ff270400389be822f26e415d811682e301444de817100a223c447488db137226f437a88c509a6129c2d6816282e3270400389be82c7014404c830f09a6270c29884af070a080c0b883df034104a6187833e8133271433289b9013226ec066806281c326e405a80e08133058c4e2866513721b9c4bb8883025203344cc8707013207c20b1c9c5059e2702074c0e90b7a058a0b4c0e902c70bfc0b14165807a26fa0b1c0db02b70894462822e8297216c427846c80e316dc14180708293066c17a8071033104ce69c82f30baa34e44e085b7026605941dd40bf912a02c200fcbcf03b626f410488930dee007c05f817f0b2d04be4e288830cca0aca095ccfd114e0bc207cc9b9123e18ac07c410387aa17e207cc5f9099e0f5200dc01f017e006c0e340559a7207146ab805481df002c0c2848881db12b424440d19372242416681e880a301444e1891f056221bc4218909137901de48f87791085014602889b900ee011c4de40b18736070203bc0b100a2270c4dc8077138a26f40688891118a08fa068c9c1138626f4484805110de26e43158227056e0d2a03bc051138621bc4dc89bd00ee18ac37689990cda1b4c0a480dd09ad006e00f801b047102c64de89bb00a226e44e1862b0dda1bfc2ad84ef01a2155405882d304e902c602889bb137a26e44e1822713820adc1614051938601440e989bc80e316dc059845d06a1014602889c5138611d44de4051938626f4484805110de02c4246807111220ac448f884280e3014418780b1091a03b41a08985039a0b4c4dd89c3137a242443789b9123e216401a886b02760554038887705de0bb442187a10ef206d40dc81a880e301c44e181cd00a202c424680ed0e7621bc1878341123e12ec46689bb13722614169886b027637246a78399168a08c460f80a9078e30cc5ad81630b2e1f5c6bb83bd03ae33f41718995131a1e8467486fd045a15e42138db7064d03b64cc80b1937a270c437829e80a3270402885ef137101464e189c100a20a1a02acd3900a9014602888c5138621bc14f89bc80a3014403883991866307c5a28c5d0dee165c0c2405180e203e40778ce901da353c5a28231183e02a41e381d70496040c24789c108ba35dc69c89c305e6247c39d89bd0c5610843bb80511b920102028c38d054626fc12e81cd058e054c239814b00a202c404580650482229440040ed9382117467e812b168a08c40388c1f01520f1c0eb824b137e040c247825d039a35dc69c85d505e603b4416801f00360f146a786351b920102076cd39168a01c41188c1f01520f1c08182f303ae092c247874d138217541758d7713860ef44468d4f0d7203b2095c071073230cc60f812b168a04445e7412b8b2e317437b40e59aee1ae413380e48207317443140ef81f233a407740ed9aae099c07640ef968a08c40388c1f01520f1c0eb824b073230cc5ad81630b2e1f5c24789c108ba35dc69c89c310de0ef448f8d4f0056040c46284b918ba2f4437b82af05e61dfc2db811f0d7203ba081cd39138211746a78b45046201c460f80a9078e075c125839918662d6c0b185970fae123c0158d7713860ef4116842705e616dc35c826702060392077cd5704ce0d54077410386aa355c08f8c5d0efd03e64e089c30f4e1c6c339867113321fa415340ef82b603d41178db7060103b61aa80e582b603d411280db02fa36dc0a840e1813a08da038c9c300e2074c4de407180e203b44e14071937203940388561123e26f4315856907aa10844e14071937203943e589bd03e60c44462898d138603844dc80e508e226ec16a89bf00de224415c884b0e021bec1a780710679039607288c513860a844de40e59386038407282d5061e1b3c151836d047a21bc42d89b90dce247c17289bd0c56181c48484210de216b43bc877105b6080c0ff81bd070903964e180e101ca2244158891f10de210c48489bc81cb270c072862b137903964dd8205137e03846bb8103131a26ec4dc806319fa2d1462e8b5b0b9a03944378ce90baa08c40b1849f10c6229c07c8d3b09360ef407782e310b2156c1998db7025626e44dd806305b104ae6e480cf064615d404f80bf0af2086c4b7813a81f3216410289b90ab61cec48f86e70a520aac07c812a8207247c4dc83530eae07f2070c9b901c208cc4e140e181c226e44e182ba81e7270440484be81df30cc1cc812e81c32704167845d137214a469c8c5d1aee1b9c5a28231138636dc1de886f12d233a407088c501e6138c3308601039e03bc4df81cd051a) (q (ReplayFast.packedGroup 6 0x1174674829d18ba059460f8bcf03b602a41e3886302ba0e6461980c51a9e26f467e82ad06ea0a9426e835d138636dc0328dc916b602b41de80eb07a2165c2c380c70dee34e404f85d5025604cc41684490d7201ac0bf40d1937a271424589c11386161c18783b3076a074c16f40cf937a271424582ad019e27044e18587061e074c1d983b5082d033e39d89c50916031415683750176119439089bb014e13741af89bf063a260c48f873b014a0a640c983d500ca0782066c3a909161d0c2094053829e2d745f280eb00a502fe5f280be818f1374226844b1376100c4c282590a6e1ba2062c85907a6052a050c985060d025e2028081905a01aa037c53700dd01e614389c2807f00fc4e18475137901ae6a7845d0c81011603088bc8087025c198403f937e00fc4de800700f2270c4ac8909059a033201fc9bf0916006c01f89c1061e010c00d89c106e20c3c245803f001e00f403e8461039a0ab40068057018a01140f1822107a201ac20c814507ee0fe410340459382006c1b8803f09160314006801b00f2122c01f830f07b2064c1028160808713744dd400f801e004415e8416807f1edc4bb81cd137a266c00d89c310e2037439d80a10476213c4e08371061e118403e82010662020428783370abe06d402180c70036270403e846106e20c3c19882010102080c39d81cd137a0b241a48551019e0484173803f03060f72021c9bb014e065c1ee8179137e08740848045008500a60308028819f01841e189bc819b220c4cc83cc818f059401c400d8036003400980ab053503163858388818327144e0811d0b0d02ee4e181d3137902de5e781db0b2e2f941f140b581c616b2050c521133608ec42f401b8916006a04cc9c104de10ba04bc0810171023e1ba8187055200c4228407b844e088a021c18b00be10fc4e0807b06860cc2014c3310052010c30f40898806096203fc31d0f461662037c807109a0b02002c9c30a620d1c002840880cf0a844de406386ea00c412680e701ee035c063835e80ab04dc16e403d807a00e2029c8950735012e4e083710171006e00d899901ba270c4dc89bd0e5e03e200dc01b138626e44de86ed0c562424029830f063a0c6418d89c10606019c025405380a2006c1d484730349012e39d8051137a0ea402989bb00a226fc4de83a9138621bc239873f02a60734284804b062a150c09181df0421014e39d89c310b2128c2848258803726fc4e180530036037402889bd000e01e4068401b9372014c00d82b71306270c437873b123e0c0c2ca833d024a1e1c13080a10642149403f89bc803700e44e183bd1b92353c029845d00c601bc69c8b450462307c054810f078e31744318051137a001c171802b073230cc5e781110b2e1bdc10485b7137217bc6bb86b904ce142c674808919fa317401c8c1f168a04442cb86f70baa34e41aa80551aae20b4138801a811321a40b48db70b7901fe4e189b90dda242426c83a3077e042a033c285103e16b2031c9bd1372014c4e18909074626ec11586ed00c60814181891f10b20ccc437855b00ca0a5435b81891026233c46588cd04d21e8441f80fc80c7014c02880071379014e029805113820a2c4e181d31379014e02989c1061e0db402882ad13760ccc4e1887112ee27040318051137204ec16583250f4206d437e806713862334465899913721edc1c387590aee0ee2033c36500ce26644e189b90a5e26f433880f880cf07ac03c80d11379014e029806f1381014e4e08461061e0db402882ad068211541f283f1130a270c43789b90dc600d409d891f10d605543d081b500ce06bc02981b880df014414589c303a626f2031c051137202bc2b381ba807326f403189b90aca01fc01c806f1382270c43789690c0e242425783c9117609843a5831680ff01bc4e08051118a122c4e2897704bd00e603789c1025e26fc01c89b900de270c03185650ac2270439d807f1306247c181878680ff26e40318051011201bc4e185650ac2151c4e08969019e1b9c294807f0e7609740e6891f06061e0413080df0e96023c46f845a8073018c4dc85650ac2270c2a3806f138225a437380af00a200e4156885b0ea20ce416881a71379023e374808b03ea084c0968292811326e4031855b137501be4e1806f138a25dc03180af007201440ee82190d9501be03180af0072014424581ba80c701bc4e282cf00de271433289b90dce018c46280cd0da5018e01c89c106da01bc4e2866500a20ab40318697062606aa031c06f138a19944dc89bb019a018a037c9bf012e2704028808907520b3c037808f137a025c4e082e10ad20f5408b89c2811f054c0f3406f937621644de8097138226e4047806f0b1207da044c9c30111023e03f891f011e0302044c09713820c0c437891f12d226e4067852900a200e424586e7055a26f415d86070c5624243a5867b0526082c14281390ee212d434c80990902049c12e818908a6073410981930d2e02240ba4099937621640704097937e01fc0288039055a0c3c245836d0dc60a2c4dd873b1372033c48f8781011f26e4373807f00a2081447788f30eae1d9201cc9bd137e01fc4dc8039133e01bc1a2407f80a226fc05a89bf00a2026403f848b137202ec145887710b6270c0478096816b270400389bc813b1e34074409790de0264028848b13721b9c4de84d30c56) (ReplayFast.packedGroup 6 0x1440e6821f003a02d4002402381be2314011403781d2372409b8863091e00ac22480f70f1a1ae42db82f3002206441a540339a9e03a45f28dc903b60f8c09b8863091e010417986f700a60042009c013118a26f415089c28027004c5ad8473039a087c0438181137d004e01c803318ba004a019cbcf03b603ac2438c1f026e31744314013979e076c0758487022a353c6db89c3137a046c0ca801903b200e41de8be519d2307c44a848f0066073469c801300560bcc2db8247006e065400489bd00ca18e467489c3077a36dc028803d1aee02ea01ec6b902b2036c0be815100d620b42ea8cfd03a6119402e4037800a1c74124811f1aae098c0ac80db02fa05441aa81d31aed00164e1886f001200e4484805101120012019c473061e01b2009cbcf01d6187437b80330012044c01c804d168e0adc4de8bcf183e014407589c3032a11cc0e6821f002626f437689c3121218ac0ca800900a2024c04d887d0cd217fc2598409094e1a6c343868f0d22059c0b7857d02d61ff435080f50d81004e0238013006e038c201803d13860c0c004403d8312063c28881ef0c420d9c05f4037937a1bb44e189090c5600240288095094e16b425483f5051206242c8858f027a03cc0e840339866042c2dd4023914e008a017c45d0f5d009e4668961101625bc0a1819e804b025c06e40238baa00fa005c00b01de07b40768b4708e22d72008cc33048900264e18009019e26f2006c91f084100264e089bd00120a840288371061e021448f84bc801327044df803d08c2307c07489bd12122f3c0288d3b001a33f462e800903a626f2004cd77061e012c05580ad014e080c5ad80eb026e01544318009186607341cc80d10b2e21bc6e486f7053e0ef445388c519d200441ec85d51b6e07fc31f82910171002602880a7015a02ac4e0830f08c201f44de8009118a008c3ab875d0d3e004408e80c107b20ba402d80d2804701440568023118a014444480c0804726f4484891f108500264dd80af053e1c9400483d5019100364de8909001a1d641b0400d937a0a8402880a70046317407489bf007a307c5e78b5b01d604dc431842b17ca22544e0830f009601f42308371066202646bb8025077a372469d88c500ae01a46db800d03f207ec06580bd01fe2d1c5b880b104b6104417c820919d20272012c051015a0472011c051004602b408e402380a227041b889c1061e26fc20e80af13821184028807d137a18ac0628043118a008c12783e90daa06d4046847302a6009c1d78032804726fc01e8051138201f4230833100860314057806103f2011401189bf0092231420e8051138201f44de862b002200940da86d5006e00bc0d64025809e009401b868880470164011813f028205da04ecd3b023e08a405982f50d72091c07d4099938201f4230830f06e2010a00bc1c9002d02464e181d3137900360ab805b0139001e00d80bb09160ab41ba800d000e0d7405683d101820c7c0e68020800f0c3c4e081cd0042001c4de40298122024c1ea8420802f00a419640118022005c04c40db81b60384086403f829200fc09a40b9893600fc19140a18172028203fc07f0d5d00564e180f91389004e009801506360b7a073c46101cd0086010801a8097012c00d410b807a26fa084c1cd007e1e6a083c3950e2903f62b6801b8036014207dc78d01ef142c070817d01b7036c0ad40f5863a1112078c9bf007a11ba074c9bf007a307c17b403982ca00e206dc107007e036a010c03f0041030601f80c081cf06cc4e240e5807e057a070c03f01e9037e01f832681bb00fc0724041807e010206bc1611389034601f8296819f11d44e240cd807e0b62063c32f1389031601f82fc8143090c4e2408d807e023204fc2cd1389027601f8586811f00fc33a408387562712036c03f0681018e33989c480bf21c44e24057807e1132016c671138900864de802103a6270a010c0cf01a21174674829d138a31740b28c1f179e076c05483c710c60574619848b018a353c15683751aee003404f831d06320c3c69c802b00ae0ea41da832b08760f7c1f889c3004209ec047824d005a018c1af80f100bd015e4e180cf138a122c0b2879b1a9e034422e8ce9053a317460f8bcf03b602a41e3886302ba027c1878d3900560c746bb8cfd0e9a0e6461989bd055a21bc1de805708e614246db806500da1124041873b0916031440684a3058226ec04582c7137d020e31c8367112602dc2db86f70d7217540ac882d00d605440b482fb04ae10f43c98249137e054c06681e501060ab4053836b03460f9a041cb5b17ca225202bc3bd137a353c06780d108ba33a414e89c518ba059460f8bcf03b602a41e3886302ba027c1878d3900560c74245800d1aee1cec67e874d073230cc0628057055a0dd46e48021014e0dac1af83911b6e0194224850b0106203425182c101422d74045813101d608d42cb83090dee1754099882d0d7201ac04e4083937a01941c88dc9077a24244e2848b0f360c3c69c831908ba0e646a7862b179e317431c88930b6e1ae406385d50dee165c08880eb137e05b45a38b5d04ba0a642a180fb029a020c0e181b0804337241de89bd0e7611741cc8d4f179e33f44dd8b5b094603ac2cb86f7004217542db86b904ce142c063cdb700ca0274040c6390101027e4e2848b001a35dc39d80cf01a2)))) (q (q (ReplayFast.packedGroup 5 0xf1c43182e30056004c2db83bd01ba01ac0078109186626fc0e68399183e33f40028dc908e6023c0f7850908be33a400c882d0baa1bdc00889bd003e1c7405b401f8e7600244de84ad04b209f45ae401d84ce03dc6db878c80330c1418484050a360f02009cc5d01d200e41e3886318662f941cc80031a72307c67e8ce90e9a007a007c889123e003c4de84b91385003e5e781db000e26f4315800f00360dd4074891f0072307c05d800918ba270c03283bd084200a415887570026006c0038be5000a002425683e316b6036424e885901ea1cec251401380aa04dc431801d08161a5c1a680fd10b6004c008807b0ee6006200ecc5d0072307c00380e9026e218c02a8ce9000634e467e80bb1aee002407a814f1a9e004422e873b10b2175409581330946020406e401399fa33a43a68db7000634e400380bb1aee002410485d505d6112407286b91a9e01c2007c9bd000e18ac00d8375017626ec39d80a7123e222400489c300ca0ef4484842105621274265843b001e089c390834a801f317401c8c1f000e03a45ae84ad026e218c00480bb137611740018d391a9e015401589bf04ba33a40e68cfd1aee001400883c10baa04cc012400d8d8a128a003c007137d000e0018013123e02ec4e1886f001a0ac442186f8801b224425c89bc800726fc0078b5b1376004c0048dc90006119400640199376030c37f891f10de089c129827f0ade0462006c01319d20a7462e8039183e03a4256813710c6123c05d8d770022270c6db83bd10de26f43158909001a01dc3b38cfd1a9e344c0114003937a372400d801319d20a7462e8039183e03a45ad84ad026e218c24789bb137e247c05d8d77000a002418783710c56006415887570eba270c6db806505420ef4484886f118a02144ca898d069a02bc42d807b002207340368d4f00e609ac4c280350e7614dc045818910d6231c0968639031a064c01d802300060f5c0da86b519fa0874223838e8033004c315800d1385004e00389be801f0c3c00d80130176122c1d4800f01820c7c00c4013802626f200cc1cd0041004e06682a1138500164de89c3019e0014230801c800b353c62e801319d20a740ca8009137a00e460f8be5138621bc1de89091b6e2f3c0ed862b0236006469c80330f461ea46bb803707c61c740e68004806734e462e801319d20a740ca8009137a019401c8c1f1386372430e8db7179e18ac08d8033137a270c0e98d76806700f438e8033118a0a8201ecd4f0c7203a41de8009092e063401e83c7026e028c0db403d90c6123c015844901ee1e3435c85b711261d3467e8769001900764de80391386242431581950032) (ReplayFast.packedGroup 4 0x1601680038006001c05d800f0036169c5ad84770072307c054800b1aee002462e8d3900260f1c4318251003223146a7845d095a0044208801f000e0024007801908ba34e46a78c5d007202ec00d85a716b611dc60f80a900260f1c431800b04a22f942568011082200ac46289bd132a26340e689c3001a26ec6bb800501fa07bc5e78ce9112a0bcc017801d00d6047c1248bf717f217ec38e80d910b21964013806f13a1007e6e481d5008100664e18007054226f2009c01b000e02ec00785a713761194004400d938600344628007054226f2006cd390036003c00380bb0b4e26ec0048ce908ca02ec007801b137a317401c8c1f0b4e2d6c23b80a9002604dc4318bcf002200345f28894801b001c004801b001e0a8c05d82f3005e35dc22e8d4f053a123c015803906ea01fc60f85a71376001462e83bd0e760374006806b01b2006200ec00701760ef406e40198492047a009c0bb001e006c2d38b5b01d62f3a005c10f0016307a007c9c3001e26f400d8007001211944dd80a706ea21bc39d891f017618ac4848421044e0ac41a584cb0e41003e00788c5000e270c033400f9386001c004845d000634e46a780f118ba03a41e3886305c600ac05d8d77002616dc35c83bd003a001c00480bb1aee11740018d391a9e03c462e80e90072)) (q (ReplayFast.packedGroup 3 0x2c01480a7137609ec0c989c3001a1d5c3ae801c801b18dc4de400b80a200344dd89bf1386001c001800f118a007c01589c106da0ab44dc83e1137a1bb4484862b00ea247c012800b03260c5c2ff8105042a1dc413b8100801f26f4028800d13760ab401589c106da024434b800f0046002e002800b1386247c012400d805226e42ad89bd001a0052001c003056900ae00180788053000c1ca402780061aa200ac0030029009600181031389008e00181aa8043000c143401f8006083a00ec00301ad006e00180c68033000c15f40138006027a008c003020d003e0018444801b000c041400b8006018a003c00300bd) (q (ReplayFast.packedGroup 2 0x26f40148027123e003405289c3004a064c0028011030e09dc0504001937a002c01c80270052003448f80030002270403e83710c56270c012800500221b64073824f01aa1bb40038031002d0036001801e800f002c4e0807d0419000600589c106e2270c0068001061a001c13b801b00521c140098018801b) (ReplayFast.packedGroup 0 0x4e18021137e002c4e083710012000c00089bb00ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x880008090000800400000000000000000100840200004a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880008090000800400000000000000000100840200004a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880008090000800400000000000000000100840200004a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 58, 77, 86, 91, 100, 174, 187, 204, 207, 215, 231, 235] 0x880008090000800400000000000000000100840200004a0100000000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

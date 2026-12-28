import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615c29813) (leaf 0x12222408809))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0x101163) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x185703604)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x164ec2298)) (leaf 0x1e22c456891)) (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d432855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b63346588b)) (.fork (leaf 0xda19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152874)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb296)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea15422815) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432825) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1161f7)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x117197) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10f1bd)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c16d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x165ec4298)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x10c175) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x153876)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x72064)) (.fork (leaf 0x1d22c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1626bd296)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd219422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c71863)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15587a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x15a2944682d)) (.fork (leaf 0xe616c29813) (leaf 0x15222414809))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0xea19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1656c3298)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1ea1d432855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227448821) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc296)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1a233c66891)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1696cb29a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3746688d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14d8ea)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b21642a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14c868)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128820))) (.fork (.fork (leaf 0x10314b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1151c7)) (.fork (leaf 0x103163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15687c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x116a2b)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2582)) (leaf 0x1622b448831)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e195) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x14624c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1528f4)) (leaf 0x1161b9)) (.fork (leaf 0x1b21642b819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb574)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1181f7)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca592)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1141a1) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b866)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe618c29833) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x106a0b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0x1021842f85d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x165ec4586)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x73066)) (.fork (leaf 0x1d22e454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd578)) (leaf 0x1622b454831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b9)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718a5)) (.fork (leaf 0x2022043c841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e8ec)) (leaf 0x1722d452895)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1558fa)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba1642a845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10216d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3584)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e821) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc576)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x181efc2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18bf102ae)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3746684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744888d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x115197) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c8e8)) (leaf 0x1822c456831)) (.fork (leaf 0xbe1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439855) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045f8bd)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1857032aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x18620c21803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a45a94365952a2a5c12c4361932a263c13141fd83fa2a5c12c435f89b6184a1adc75717b50d2e201840504a50d263ad8bda867b0e04129433b829e054413043398c7a02ac143433788020ffc129420597ce279c10289ea86670fc41f682528663025c08e432f87ea0fcc129432d87a20f4c130432ba126428a166c2cd1dc90ca61668ee2864f0b347704325859a3b7a190c2cd1db90aa61548dec863f0aa46f5431d855237a218dc2a91bcd0c661548de485630ac46ef43178562377218ac2b11bb50c461588dd886130ac46eb42b5856a36fa183c2b51b790c1615a8dba86070ad46dc4301856a36da17fc00b1b5d0b061608d5a85fb0b046ac42fb8582355a179c2c11aa90ace1598d3485730ae469242f18572348a15dc2bb1a2d0abe15d8d148557341c15582af19f10bbe1558cf485d72f5447542e797aa1c8216fcbd90dc50b765eb835a833f2f4c0cf406b97ae01aa16dca35193a28e216ccbdd015a130c0a042d7938629bc51942d587f6094a169c8e115d2245a168c14517b90b3e77e88fd1dfd0b3676c80011db50b2e6e087d31b850b261198be0858f2f740a08041028d0b1613389b7139e2f9c161c09701250af66968d2f056f1c745f142b59b6609b46da42b19ba637540dec1bd17c10ab66e08c2f1b850aa66f082711bc50a9e6cf8d9d1ae630a46ba400b9ac2002c15f82c11b320a9c6a58d5b1ada002c16082b31b320a9c6cd8d811b0635cc6ba8d691ab20b0c6a342a79b16362469e8c1b1a7d002e16282c70582357415f8d4f057a34ec15c8d2b056e0aa415682b1056a0a9c00590a1213e32ea005c00b19910a9e1538cd6856b0ad467042b1856233ba156c2ad19fd0aa61548d0e856f0adc68e42c79ac235c2162c2c1057e0acc6c28d871ae635d46b08d6d1ab63534161cd351a5a305469742ab8556338c1328ce485570aac67342c19aa209bc6a942bf85660af469c42b3857e0b0415982af055634246858d0319ee33e46798ce702ea3392160c2bb1a310afe15c8d26857b0af415d82b71a350af615c8d28857734440018d128573347c1338d20856f0aa41598d0c85530ab41548cfc855b0ac41568cec85630ad41588cde856b0ad415b909f213a32e215bc00b198d0ad61538cd485670aa41578cfa85530ab41548cea855b0ac41568cdc85630ac4159909d213632da159c00b19890ac61538cd2855f0aa41558ce885530ab41548cda855b0ab4157909b213232d2157c00b19850ab61538cd085570aa466c82ab055a425c84a8cb0855b002c65f42ab854e3332154c2a90556426484b8cb28557002c66042a9999e0a9e5eb8cca80172f4c65e4009801231bc00542a5801231b40054283801231ac0054279801231a400542758012317c00540078012311c0054005800a301c0034271800a3014003426f800a300c0034003800a3004003400180022ffc001426d80022ff4001426780022fec001426580022fe4001426397b22f545f9426197ae2f4c5f8425997aa2f645f7425397a62f5c5f6423180162f34004422d977e002a115cbbb0015089e5cd800a844b2e640054223972e002a10bcb9500150856593800a84272c84005420b9222001a102c90f000d080e485800683ff241400341fd91a6000a0fdc8d1000507e6467800283ef233400141f1918a002a0f7c8c3001507b6460800a83d31fac00341e58fd2001a0f1c7e7000d07863f2800683bb1f8c00341d58fc2001a0e8c7df000d073e3ee8006839b1f6c00341cb8fb2001a0e4c7bd0005071e3dd8002838b1ee400141c38f6e000a0e0c745000d06fe3a08006835b1cf400341a78e76001a0d0c737000d067639a800683371ccc00341938e0a000a0c4c7030005061e37e8006830b1be400341838dee001a0c0c6f5000d05fe378800682fb1bbc003417b8dda001a0bcc6b9000505de35b800282eb1ad40014173800e1acc002415f800e1ac40024159800e1abc002413f800e1aac002413980061a9c000413780061a94000413580061a84000413180061a7c000412f80061a74000412d8d220022095c68d001104a63458008824f1a2400441158d0e0022086c6830011042e33c80088213194c00441078ca20022082c5ed001104062f5800881f7133c00440f789960022076c373000903ae1b6800481d30dac00240e786d20012072c3650009038e198800081c30cbc00040dd8656000206cc3270001035e18e800881a70c6c00440cf862e0022065c1d10009030e0e780048183073400240bf8396001205ec1c9000902ee0e380048173071400240b78386001205ac1c1000902ce0df800481630624000409f830e000204ec17f000102460be8000811f05ec000408d81860012045c0bf0009022605e8004810f02ec002408581720012040c0b7000901fe05a800480fb02c4002407b8122000203cc08f000101de046800080eb022c000407381120002038c0850001018e03e800480bb01e4002405980ee0012022c075000901060398004806301c4002402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9643878be2850b2f6c5ef8be509ba1e1c3c281a7175e22645f08885106a10a448c80ad08060f4c331842114fe31dc26582850472103c2eb85cf0bc22fac1b288f5130e0d842428b1508ea1092265c91917c22f7c11e837508d60e240de85e117d60d9447a84df130e2b5c1b084f3162a1292210cbdf17ca2f6c44c888508522464201883509ba1e1c3c281a7015e2f843ba8421050a08e420785d70b9e17845f5836511ea262c1b083d5162a11d4215442197c22f7c11e837508d610841c481bd0bc22c5421144ad806e2f7c01d80350759122e5598b55044e1fb2242c4a5087a137a23ac4f308cb074457043d5887a108a1e1c2650006009c012802b005200d401d805d00b200dc09e814517be0f0c1ea843317c90f0e1e18027027a009402c8a75028910ce5f084f706ea173c2ee846b047a30cc5f58377037a2f6c5278bdf113213740d387670ec60ec447a88f104c610cc5ed8a4f09ba1d9c3f7887104b2064c2654433886607521e1c03504ca000c0138025005600a401d805d00b200e401b813d028a02bc056845908ea2f6c5278be117be0c341428be5047222641f984dd0bae177c2e785e1034e1e143c38beb099a0f0c2328b09162a2c5c2798bf70b36139c26d8af715c223d4214841088eb2f6c0578459149e2f845ef83d5047a0dd426a81bd186617742e785e117ca13740d38433084511c648d8a3b19520f4a232c43d08ca0d8448d898a87872f7c1f984dd034e2f6c44c842316122c5458b83c3085510ce5848b15162e0f0c215cbdb09ba1e1c3c28beb099a13fa211c46108ca12fc25d84a504c505165ee8c17028910465f28bab11090ea65d5891b146d04f601b8bdf08ea2f842428a81099e049c2458411006a2f6c02e803b005200940018265084610cc5f28baf027a13dc45988b5047a0dd40de81bb0b9e1784280846f14ce11c4215413d97be2f945d78899162a2c245f08127150204f405784af110a1de421487850f0e24641e984b50cba12b4210828505ea08e41d485cf0bc22fac5fa84cd09e9116e22d90768a07116c83a450197d62c545848bdb14be1c4426e83650f0e13fe21284da88df11bc5f344f585062fda210cbe517c208f41ba8389037a17842104475890a133c2458411006e00e401a805d007600a4012800304ca13d4211843317c213dc11e837518662fac0de8a8117be2f6c23585e117ca226423a8c7b14ce2f9c20d8419189511d623084dd097e069c3b182630762075447a87ef04b21c440c98be708ea11c41a3841a89fb2b9c5728bf689ef22dc5f244f5890a2a04267848b027a02bc01a8bdb09aa2f945d7888510562f8a279cb8316fa2fda26fcadd17d513765ed88990ea9133e2428a79099d134e4b8896b12b1133e0158be1006a2f6c01b80290076121409e848b015e2f7c13284cf025a134c5848b15162e0e6c2cd859d09ce173c2f084dd17ca2fac45b84cd0ef21e143c38bf7084a2df457b87d715c223d412c870f17c513760968bdb149e000c26d8be489a7133c01280350072122c242803700ba00ec0148be517b6293c5f0813d015e2f7c44c88b70eaa116426985d7050a08e2269ca4f08ca2f7c44c8be109a210f425284bb050a134a26dcbeb17b622642668755034e1e143c3826317ee23c45be8af515c113563a3877889a7178411c44d1949e069c1b0891b12b1133e012802b17c2017401b8029006a00ec242848b0072099411e83750256175c2e785e117ca2fac0de8bdb149e2f7c00188990eaa069c3c28787099a13445848b15162e166c27384ce89a32f7c44c8beb037a293c0018461097e098c25284bb11ea07543f782590e1e2f8a267c4cf084a098a266cba7170622d45e04425899a2fac5fb842515ee2b7a266cbeb09762b5c57b84cc899f2fac47884bb15ae2bd4266cb8317ed07565ef880d03aa202a265c91b147d12962528bde897712ec5f544bf97d623c410584bb95b232bc56e44af8e921de221ec43d17bd12960f281e11011122e01b803517b600ec5ef8a4f07f622845f1448598322f7223acbab147111be20c8c4b083511b613183611232235c4ad446b97c2177c1ba4469a03a157c80f4467a0c21894831446592ca25bc4ac446192ae32644aa445ba0e20a0c83943d587aa2f6a22cc77517b910f60e581cd101110ee52783d28857246c1e94429906a20cc12c442596fa2af41e78bf716122064594442197d6220c44287ef106a09641b2891911ea2b5c4c58b8316fa0f3a208c03517b60adc01b8bdf0076293c1fd88a117c5103e5f085df047110364418c8d1111100e4c98b0912b10ff60e7826287f71d4c5ed43f397b622643a943d597ca22641ce423d847a2f821e9ca75146d0f460df81dd04c50f3e4c8899317ed0f0e273859a878323f45f543bb91422f8a1dccb7f170a2fda1dbc52d189614ba1cdcb17073631942cd43b59cf20a6473d43b1930632644c043ad97b622641ce439b962e0e6a1d5c54f189e15421d4c5d704710e8e4e58258873f0a0c32a439d97b6293c3a9439b89b2167a1c8c26306c223bc4c4438b81361c7c5f3438997c206ec2eb82c8867b0e1c19e438596d62d421bfc19706fb114c227826086ef2c741bac23717c10dce5cf8b63162a2ee21b8c009174a2c6c5c18bc086df2d7c5be836686db21441b0436b930a32544c4436996d62dbc20a436796ae) (ReplayFast.packedGroup 6 0x38c12942b1937226d412c414b97ba0b4460c814a855b11442268bf4855328dc6508a3280170ab42a782a905620ae46e882b5001635841598d6905fe0a9c6be400b85fe0a9c15f8d811b2e002c6d8454f83ce37ea156ce111c1e153c6fe82ad1bfd153e15c8dcd062e0c7c183c1e71bf10ae6183854f05f6365c15c82bf1b05153e6d682fb1b2636246c58dab1b3e30ac6ce42fb857235fc6b082bb8556359215cc2ab056635aa155c2fb0a9e158415c82bb0a9a0aaa2b0c2bd1a65153e28d8d428a9b15345ee8d010dc2340a2a6cd0100d2340a2a5cec3000e3b122a3cf0b000a3c322a1cf19124e3c6a2a0c54117ba3f5c2638fd48a833f545408fd68a7f40e42d9903a85fb420c15290848583422c004908c857f0acc6b782c10a360afc6a542b385fa14fc15e82b28a7f146c6a342bd9a5a2f8c69782bd07162f6a0f3cdef03ce37bc5f287f31be1079e5ef81e71be10b3e77f82cf17d60d6477e453d822a09644918a328a6f2f8c5b385358fa22112299cbe10bae14841be81b1048208ea290cbe1048a147602d83748a3734f40578d3e8a2336746cf87a50f3e098a027cbdb0daa2f4c02742379242293c364895684672f8411980b5046d142e3698a4f08c1142613782608a0b0d4c1c683348a07237c4af45019316261410186dd04c513fe4258be289f706f4057828687bb0f6442983ce87b3215c42d836085370f741ec8260852b0a3c14380a504c20a6c14a8bf487ef029413042d587ee0b5227cc43f01ce111227bc3570a9113d64068bde89bf1fcc5f244dd8f06098a26ac75917b501a60348be089a716c42718528895b156c2ae8260894b13ec27c8252891716ac2db8bf4833b2f743bb819d0ee912164f38be688eb1874270861288e31e843d18bf688db2bac5738ae515d2098c3cd879d17ed119e80e8aed203d10ce3128347154614aa215c197076d0e561ca859e87e71684629859a87ab2fac1a8855b0747154c619854c85470a74144420b94d229cc5fb41f989ce166a0accbab139a28ca0a2ce79054639ea09ec7a70f522fda095c81f104a2fda08ac9cd074500ee5f287ef1066220201ccb8707122faa01bc91f04b100a64e58028806b41a4324906a8053247c51a402797c2009c095803717be00e401a8bdb00ba00ec001801b005200941328be511322ebc23a84d517d60f5409e8b09162a045458a8b0917d62f6c48c8a9511ea293c26e81f90866056208ac429110a220427b88b3116a1fec3fe87ef047a0dd45278259037a04542e783f309ba1c240c987870ece1d8c0fc82db17ee082c21583b10cce122c131413d97b62f7c5f2889908ea2fac1ea8baf027a2fac5ed8bdf11322a5447a848508da1e0452784dc827b10a444087ef04b2293c1f9870f17c5009e09e8059004e00940a2814888cb273451a4459a0c2418c2338b6d17cd10f61b0826311ae2572219c46515ad0fee44c8880827b04f4095803517b62a04241812c87ab2f841bb85e1077730c411c439b975e2212105cbeb11e212ec5778af517ed04f6013802500b204f42128be083a338b4721415997d61e040fc826306c223c44ae820b15c104ae013802500b205140958149006e017401d8035000600a4015826502b22f7c0e88bdb149e2f7c1dd83fb08662f920e8cbdb149e2f841ea878116122c541cd8b170b36139c5f5859d163a17743c2878703f207445f588f115c22bd45fb8a7f099a2f920e8c263077629d45f28bdb149e0fec58b859d0bba0e6c5f58b1d0b36139c25681d115c223d4214841087ab2f6c1dd875483f31e143c384f282b3017401b802900b2009c012803500760514132802b000600e4095815908e1062653a8a3e82b32f840a484df17b62f7c1dd8475094a075421e8a4f07f611840fc8159031209643f78be482b32f6c5278bdf07760fec53a847508b205641ea445988b210cc5f243d589a60f52238c027004a00d401d8039006e2f7c0958059028a05245ed83bb17b6293c23844df861605320a4c14917b9136e2ea859883f32fac0fc8b1d04f1134627684af8bae1662238cbdb123625643aa878106c1108e52783a8881b2f8411e8c3306e90f2656d8c9515bd0c3e3f787c70f7d09e62cc8c630b39066e8268279209d04b652784708257051401b8039006a016402e803b005200ac012802704ca137c5f28bdb17be2f8421283bb08ea2fac540800302560c2c618830f0472103458e83c90fde04b40cd818906ca096448c88f51302262c3af836109ba24ec242412d97be2f6c540812d17d613340018779095e1dd43c2878708462c2458a8b1717ee13cc2cd8a9909b62bdc57088f508521042211c1a700060f54268412b97b62f7c5f08425077611d45f58a81047a0dd41bb81bd02560f2452784dd034e12b42308423097e0ec413188f503aa1fbc12c870f17c5137e01a8bdb006e2f7c1dd803b149e0fea26acbe108d630c42ef8238899f3e8422a8fa28997407480f8afb15fa098a256cbeb16122c5458b859b0b9e2a64215447597c206ec2eb8238884b2f74185814a8843052c5ee440f9ee63e221e1cfe104ea3f8a142d06d0a0507e65f588f503f2137a0a2c3c300ba00dc0148059006a009c5ed8025007609940018039027a2f840a28bdf17ca22645d784ad149e137414287670ec613dc11e837508d606ec2f083b117d623d421488810fde))) (q (ReplayFast.packedGroup 6 0x19d41f040518cea0142155c2ab0d210af61558d8f057a14fc6d2430185560c041958d908337066c22c468d83361a32344c6890d191ae680d902a8d6f406c81446b5a03240a2359cff720111ac67fb90068d5f3f1419446ad9f3e3ed2355cf9d1f691aa67cf8fb28d4f3e747d946a59ee63e2a351cf4b1ec11a867a68f608d3f3d347b1469d863a3cda166cea105991a6e75182cc8d3339d474546979cee3a3234ace4d1cc1002e0058e3a8d27002c71c46919b1e0c02155c6910556359a348cd631af50b0683d82c0863f41e41604317a0f641fa183d07920fd0ae615c8e2285df0ae4710400b8572002c71242bb85de381a15cc691060e0c7c18b82bb0572373a348c2ef1c191a3e1778e08858341f4160445ba0de116a22cd05f08b11a3682e84588b8b416c2e2468ba0b217120cdd03703351a2681a819a8a3740cc28d4541a062146a263d02f098d0ca67e98328864f3f4419343c39f9e0f0c2a08fda87870f0c7f346879f4a1a167c786839ef61a067b4867f9ea6160e79e8547859e3ca218ecef906390c6e77a831a862b3bc418a45439dda0c42167c3210a86151c77582cf1e01151e2a38f0e8a87150c78e42cd9d660b32181ceb106050bce75782f28a973aac17843218cfa0c842a58ea90b063ae22a5c54b1d8d19f6749867b9cfa19e673386739ca619be720854d9c560c6670b830983ce3802180cda30579079e29f81e706320c246e28da10601079e0f38df28a7f3634195cd631aed0abe67982ae85fb33c415742c186560b0417e908885830b04848432b865614fc17e90868a7f0b04847419b8336412c29f90408337066c82a451b8a36412429f903e8a37066c82944c7898e411c29f903c898f066c8284329865215047ef432987863faa193c3270a823f72193c3c31fd10c9619285411fb10c961e18fe4863b0c7419282cf1e110c962a38f16863b150c792431b86360c741678f06863b151c78a431b8a863c8a18ac31506360b3c782431b8a8e3c4a18ac5431e410c461888315059e3c0a18ac5471e210c462a18f1e859b0b3418885831d810c462a58ed486070ca418185831d7d0c0e2a58ed085e70c9c17985831d790bce2a58ecc85e30c9417885831d750bc62a58ec885df0bbc18e82bb1b920c52177c1e71bed0af615e831b06220c0c6e342bd83ce37d2157c2f30a360af417882af05de153220ed0430ade41120ffca81098e2f72071c36104c625740ff898681c303845f380d901c610741bf852887370bfc1cd418b84da07ac0da818a8cdb000449188f511a9141600085048127099c06380a7012511c613380ab012510ae2ae842a88db2b94573847108d91336133809707d2024a004c009099919ae17f88b885a700141694669888a313c223466588923064221465f97b61d5463d83488cb72f8c4268c7d1095031613780c48a9315245f5465590922f8a329c84717c519464268be28c9f204c5ef4415882a2f9a326c00111a9192e5708bea85070a0c5ce464795ae2faa320cadf17d518fe1528684824304845ed46378ea62f6a31ac75517b518c64428be48c5f22045f2462b93d22f9a1b8ca7306e10cd600083348c5302bc5ec872c8c4f27ac5f3461f84da062a209c41317cd105e20b8be6883310645f344d7883a2f9a13ac27509ad106e20d8be68c2f09c43f6460f84ce024a08dc11b17b504960928bda823b04745ed411f823e2f6a091c12317b500ce1328032847308e45f045538aa62faa2a8c55117d508d611a8be0844308845ef421b84362f7a041c0030105087610e8bde843f087c5ef460d84da1efa191c0070645182e4078bde8c0720245ef460190222f7a2fec80b17bd17e61528bb88be700245e045f1908a2f8a0a1c14317b905060a08bdc8bdf099c38345ed91122f922f5c88317c90c1643f8be485f700243494025804a00c4027404d809a1b5c5ef42bb860a0bec6d38da91b3e367415385eb05f6369c1538d9d1b3e36a43c48d8b1b1e35e46b082ba8bd72f6c0ab8d891b1e35e46b082ba85f70bec2f585ed05f6358415d8d7b1ac60bcc28d82bd05e20abc2a682ef19e2302c67945ed85f635d46bc8d61057517ae6b98d791ac20aea2f3cbe5113200ea2f0c44506fa1144226825104aa2fd210cc21917bd0e3652582da857f0e341c9825281bf2fac3228beb03760afa06dc0df01b6094a2edcbdb11261c6c1ad45d997c207ac0da82c88ba728cc64d8a388ae316842cf8bb118aa15c22e6cbe1035e090411e45cb97ba0c2c03081408b9313941294147828e2f722e3c5a118aa167a2a6c54d1a09116622c90668b8b116483242fb85f6365215ec2bd1a61146e28d8d408b8702b418582868b833e845058fa28b770bfc2638773028516d65278029146a248412c45a992be257458786d517be01345ed4593858e09822c5c927071e28d22c2c00504c1160e75b82ff1d6915e67448e651cd915de7a789971ea115d65ed811d183e046a2b9c891110115c64938a328adf2c742ec8bea8adb06ec2a8456b8122023c164406980d21b845ee456797ce0df42b3456994d228ca2b3cbe707c6125c20e4565893612ac08a82da8a070d842818262847708ec5f04563836e2f822b0cb6316be2fda2a7c5a118a2166227bc645050d0c4e2ef81d90b490bfe5f282ff06262f8217fc8b717b90afe2f184f6856b099435f42b38162) (q (ReplayFast.packedGroup 6 0x3fca409c2fd1fe9204653285f8868f239c1a38be6901f2734519480d84a60b54405c355087d017610c805d043d20265f38345092e0f8c20a448597ce096440288d90909201e2bc8e511cb118ae42e885904c50f0658e859886b30d641e0412182463024090455991ea1562313c62b191e189a402c9bd137e09623dacb650f6913d65ef864f190613d211ac235187608f23fdcbe707c60df423747c194961f021c5c38b17c51fe65f3849b08dd1fde6cf87891b390af65f38f79099e0af23fac64503760a223f9c6fd150e0f223f6c8a10bf91fae15782cb1c2a0c223f4c59b18ca16723f3c9250fcb29bc51f47e3948e28d23f0c5b903b2167a3efc1bb04751f6e20e90170f561ae434685410fb3116c34582850fb51e6e48c891d04b11a4e4488be280170b2c349879b1c261dec3ec800a8f370bbc005477b849237f217ecfed09ce3fba165cdc11b860bf41658be285fb06645ef42af855e1e6c5ed86d505f91de63bc877b17cd1b0e7e58fc90d861f765338bda8fb7420416047d985760ae23ebcb49167a191a373c4a309522fd207dc2410dcd03de07d80f708891f563c9873504c11f3e1a8844f0cc919066cf81571b39080e10186408f9b00f401942b7856e1c6c20d474b97b61e0c367874b0f8f31e431a47c38f0a1e1c5fb474b8e962f6a3e0c71b09091efe15b871b08dd015e0138057006516962eb85a483bb17c40ee86548e832f8c45087408f7b12b41d542038406191a30ac6150c251eee2d8859a8f7315242a883510f6f030c13047b5950e2d4a0b8c17112bd1ece31d86128f63169c5fa47afa02e1ae43ab87aba04a409c234900b2021095e71382571c511e8e5f581b10aba0eaa3d0ce150a991e7e311863e857b3e047ca8faa85572f8c3298c810ca90a9e15582a70579085610a8bf68f3b0264363479b85fa013415747999c4e206c71447978242016408e479397ce0264229846e8493389c1248e2888c73e842318fa28f232f7c13086c7008608823c6cbdd015a05020e0c8fd089106b60e081ad0c4d1e2e1aa85488ab32364326455797d60a242a88559095a155c14b8bf48eff0284062477d839e07a425d477b9dce0d1c77446c39f921b0c7e547799dce239c77447558ab21d523bbc8e515611dd673c88591cf51d863b08bea82e331d44ae416b9b3e36740b5817104c11d9630682588ec30d541d141e183c213fa3afcf991f5d1d6e7d78fc0830717f40c186008eb3405481247578d12150422d868b060e0a1418f47558aae2fd22e8c5d117d51d4e72c8e6c8ea32564647895a8e831f2c2f845d18aae17442a8418797b61b3c4ac8741030e31e426a474d8e1e17ba3a5c6cf0f0613521f9c5b107e50c4e2d883128e8f2f6c52f86d317b61c6c45086368e8b170c3a181bd0c8d1d0e32281bb0b8518965bd862517cd0dce5f3871906e51d060c381850c691cfe2f881ad09fd17961b585e48e7b034406a82528e772244391888a8e7315bc2ef898085170a2c618828c8e6f09ac13486c08deb187437a422197be086c61682208e6b2f9c1a1844f09ad1cce0ec84ae8e630c1464386308e5f1bbc5f0472d8972033424943c987922faa394c4d117c11c8e3f887ef04b11c8636582b48bcb2fac0dd864501be26244c283590bca152238fcbe70e262ddc1b9471d97b6224c3c08715149e0d6a1b9cbe711ca0dca38bc26306c223c44c547119486293427e42e797ce026c173470d95122a2c12c470991b61932383cbe70e3219540e086268e0b16bc37746f195121bc2381c6250c3a2d52380c05d00c6048a37fc63d0c922d3a125c24b04a20df237ecae915d6098a37dc1d917be137c1fd45fb8bf61bd204dc09b0df30adc5ed46f785fe18c22b3cbe7068a14a429880bf0acd0a461478c1d05210eee5f083bb06e91bd63128b508de70e0c06a803e8de3237433646ef8b3630ec2d145c989c61722376cbe70db21b1c04c846e8dd700f406a81d700651ba61aa83348dcf065c10f46e384d609a412946e1867e0cd236dc8b3111a18c236cc241048a0df236bc2e50c611b360da861e8d8f0904122826087470e8c5f546c597be011c122821c807f00fc0f98032837323d447b8beb0bae13c40dc46c3895629845f346c1872e0e6412946bf951e2a4412c46bd91e6193235dcfaf1f62133c7ca8f771f010dce5f38a4709090a9652682a511460dca092cbdb024a304c08f46918b5e0dec2cf41b997d619140dc85488d0f3ff480946859ffa403a192cff11f9a0c92341cfa71f711a067be8f968cff3df47c8467d9eaa3daa33dcf2b1e7d152e7958f448a87152c2a146799cfe3a5233bce7f1d3519d672a8e688ce7395473743098612390a0f3c1e71c3d19be7018e1e8b07079c70c454d9c0638622a3c3210d0e3eea190c3110d0a3ea2188c3110d063e4a188c3110d023dfa188c2f10cfe3db2178c2cf0b063d5a167c2cf0a8e3d02167c2cf05e20c441908eee859f0b3c79642f1865e0bc433e8eac865f0c6433d8e9686330c6433c8e8086330c643398e6a86330c643378e5686330c242a68e4486130c2418c8e2e8613079c1848e1a8587099c009832f0585079e18081e71c0915ce5f281d903ea15cc5ef430f84da2a44419830e8bd32a0c397453f95061baa264cbb50dcd11665d987ae87c32ecc391436389920d8a0d1c5e9034501be33b806e8657) (ReplayFast.packedGroup 6 0x21de409900290eb225458585f88d23312420c46058bbe1a420cacbeb0bae152204dcbeb0bae1542024c6070bee199c5f28bb10092026c0ca86048c3f2f9c1a182188c0b1814304818b17c1158e0a08c1f0285110e5288a47083106565a58b4916662f9416d8a51148e10641c58be3032206545ef88910be108061ac86648383248c32688f311ee199204dc09b0cce2f945d886050c120704221820117c5110e5ef81908383062c5f041b9888a3134221409b813601243338be5176217dc30381c10ac62f8c5f2882b04da06445ef88910fa606e42f88be70716159420c45638c0a18240c58be084332f9c26b8c13082d06e65f08be510561f4c448826d022a17c43898259123e28d44ee81b90c990706333809b00922f945d885f70c0a17fc3048607166e07045b58be283bf0d0c13041c184da04545f3861f0ba607fc5f38be5123e00a452884d7068e2f8c3268b670686077c349862f17c2137c0e08beb0ac6175c10c85190aa1187e12c856517ce2f9420c84d707162f8c2f78b67015e0d0c0ef873105fe2f840da8286838323e40e041df97be077c2d88191076e187c05c8261008608743638be090e72f9c439834487f72f9439183fa81372f945d886050c122f8c415859117be077c04d819090e72f9c25384d68b2304d4097859117c9026e30f809b17c121c65288a3490d32f74433c0ad08890126333804917ce26dc5f28bb1148e0b6a2a9c0eb0aa521660568bdc8df3224c38d863687170e2c37c420f97be16e4107459191221c8c317456b90b22f8210cc5630c3d083e025821883572dac2f841a980b60982048c00304c5012602485910cce2f945d886570cc2181430481a917c602440da8be0812309b430f81ab17ca20ac398820f05fe2f842e985cf14ea2f74156805b012106ae5ef819083532f940d481aa8957173c156421196ce2d6a107cbe5112208420d5c37d17ca06ac30f818d017a2f7c39882ff052106a64158be282230b5c53789250a790246125823c809301245f28bb10cae198430286090222165c0488bdf03520df41078be5011e2f8c415873105fe12ac022856a84a32a3c128485797c208e4607823a83532f8c5f2882b0352187c05d84ab0e6102465f18857020a2f944158091011e083a42bc87106fa06a430f425f949e28d212dc8510e7d094648f87088237137c2cf41118b3e07ac5f0410584b6097c156409197ca12ac318889301222142024c0490cce2f945d886570cc2181430485890afe046c5ef8111020a094442b8730820b2f94156810509561cc44158be290af12ac1258be089570bfc11d43a982020982128c82b17c50446047811084232f945a681150fe218ba107c18b17c108065f2889110562f6c1d68a4f0e1e18bc0148722835306a45f041ab83560df208dc25117ca2f8c415811b011e062c5f0411b8c3e083c100821117c208e411d805b00820bfc5ee863114ea224c1d48bdb0956046a128c8710c3e0df40d48be08137023c0c5409180862f6a024c0490b6201242bf858917ca2ec432b86610bee18143048be517be1a4c205809b10ae169c0488111011e0ab439882ff04a22f82048c5370122063c1be40918c3e14ac076809090b717e4236484990922f8a128c2510475216602d851d86160b22088c18b17c104065f2873105fe2f84128851c812302e413040498816026c5f285f70c0a182442b88730cce2f945d886570cc217dc30280490d262f7c0ef8be311262f6c021885104b6097c156404997ca215c205809b0122077c0c885290a6e0174080804902220e72080c21d048a2f82048cbe510ae102c04d8bdf0a6e14a40ca85f1166a2f7c434886717ba2f8404d840b0a6e14a404780910a622164080885b04a20ab2439c87317be1a4c29b85290a62063c41243ad97b61b4c1d6487383be21c430f837d03522f82438c18d06f921be543886d970e2d6a435c63105fe08f2434cbe100b62f74433ca750ba5216e5f0830b0479047e5ed8891112e2f7c021811e90b3026c5f286930e6214dc17f85290ad6023c022823a90af20ac5f1485397be066410e48519122225c10d455381ce03b42988a870aa5213605681429097104417f8374909320ac29b484793b60e2c20c484590760b1c27c8260908715dc7ac483b97ba053c05181468f0302b421f44dd8f02137241cc369068920de10c80bb043520d648d8a4f146d20ce0a9815517e920960768260899b02ac2664821893612ac48d8a3a903f0a9c18086411b1120763f886df0e41104e5f3841318b2105240dca751465034e52881ff08e628f2067c0d3019e0dd23d7cbe10362090411c475784e2098a361ca5b14ca2fda20ec41d0f5d0aee1658e1517c22f7c6ff82490576387471846af883a1d5a192c6c30d5d0bf617e86c30649131e20e84c687871b0c1e1468f85961a3a2a1c7790a850c563bc831486371de418d469d8ef21a72177c2cb05dd205e16582ba83cf0abc16581e685730b2c15c42cf85961de415782ce86230abc3bc82cb06210bc615782cb0ef20bc47b54583855e0b2c2c1432f85960abc1974319855e0b2c18c8e9486130b2c157830886030b2c1578300854f0b2c15782a68d2b002c34a4689883a1a220cdc41d03351a3620e868c8a37107428d4541883a1502359c2fd0d651ac617e86b0864f1b0c19343298d863f1c194481585fa)))) (q (q (ReplayFast.packedGroup 6 0x239c7b849b591e21c5c63b8986935729ec4d4c6df13010f7647d864a86db0f741b683ce80ab015401949a7840a0f424d2c0a102850bc60cc85f0859f25a44738d61059e19f445182f08fb300d434687d893470df45f349a196ce2f8a4cfc645032926764b48d610b0607443bd83088cef19dc179499994ea24024c1c91b103525fe5b388bc92fb0fac4db841a8a4703b40658260852306ec148451f8a3e148c20a48bf936e22fa451c8a31e7525de739857892e30f442fc496d85fe18c21fec13f02e6072c5f188930be213fc38a83fc8497092c12682ac92d718740b786f5195e2d522fcc35b18e60d22279cb570bf213ca0f0c1e903c10f462f883d10ca91b360c886cc92d338f44168e3e92c716e437748079cca39c4403495582c2050a4a9c64305f5254643b9014929b248c49282588cf319e42a1494b8172032c1484947888e307422449459cf20a7473d493b832e0872382c4e10cce1c123bfc63d0b850c066b083010efd240e72d8e6d120520b64168be4927320547a3493784a602ac21f4827904e20a412c430186020a9c3fb8d8a92431b244908a4f12b924c62dc859c869707ac0f9834a8f0319143c0492f85e63a0c74c429b9e9e0a6c7a8492d94a211ec16d477987ca094a220c0c104c10f0e1e1843e885710ac1da43c398b211021dac37d0f9e1114051826086430ed45f342cb832214a2044c4150112135a157c8e907860b2c3bc82af06423efa179c8e905e50bf647482fc8a8723a42a1430391d20c0a34dc8e90d350b3647482cc859f23a416742f191d20bc2163cbdd09720f8c0568669058e0df2495ca4f147d24a61c585ef10622f8a315c62b0521247e1a683348f3b02d4059821e883b402c5f58547202a107435c8fff0d5e3fec23390248683135c20c83410f39186e30d863e922f2f6c021812487d70fac4dd8be6922b13b42cf491389b215562d8859e80f706ec2aa407580ea01ec21f49118892020421f490f8da62f7a486cca9147504b653a812c92170e3c2ef827892131f14429488b87c60fac16d4385936e0e123a8cbab13862d3a368c8931115140e1b085030da21d42483c62b17c5208e71388231c511dd63ba8be2920b3d3c4d08f5092073a1472886749203291c48d8a3a8d0b408481184671ff61a12471d01d203e2bf447148ff8c9e31d4300419983322f8a47ecbe30e2620c42f84111975604c409781108bab17542aa48f985ca17c20cacbeb0376065200bc01700220cda47bc255169d23be0b7861d16ad23ae05684b9087d23a675382e51d490ae615c8e151c39239e7b38f6507d626ec5f348e3a03a024480f479597c62d9c2f847658d7e1d923c7c78f0f2a098a2fac16f0bea2d5a438c49b10e1235607280e70835234e5238a51088603ac20a433197b6094c39e833091a32f6c253804b0ae9233e43e82c2905b20b45f148cd848e090c5fa48cb97ba12e416348c99bfe19bc5ef8e311c660924709854c91070ac4441489d87ce22744418be68b833eac7d685c11f1a19fa12ac3eb136e2f9a126c24d04aa0df2454c9c314e228ca34bc6971cca39c2409c3eb07c6174a359ca47136e28fa358cbe316ce1cfa0d3c635034e18da255c5dd0955164e5ee82d5097213e42c9432986521aca18ac3290d610bce179831485df0bbc71a42b9857238da359c8130d65151e4099004863b0f0c7d38fbe85fb0bf43bc82af0596151a18dc31b0ef20c7479c48a586363cd240ac31b1e650f0e1e18814864f3f0c19342e5914a2f8c45482e517b522965ef88a517c51ee63dc8bea8a9300842a4412397b6054443e8122912b0afc12985c911291fce3f98bea8e0f1c1c5f1487382de21ca08fc893023d21ee0b7887a81f703ec5ef455992321562394c4df0e511b6e36d8be4918f20a438985ee8eaf2d945438b50870f20ac5f1403f870e00fa382c3830e0915b65f5863b0ad90b0e00682c283af01840eb429b93360a6c4d0875684a3272c12840918afa0242282c4e307ca0cfc28246278c4e2f9a11ac23517c11cc63988be4918b209c3e287ef0c19230e41487250e1617ba378c9b50de10bae1a382ea8cdf1a3c33748c1970e2d6245fcb6b16a922f64158b5091730cd412948b78d9e25723dac9b1170e1ed2458c33d0b5e166a457cfc1064d0196032803289d313a42758252915b12f4249414997ba051c6078148864b0c9435841d78192075c3e648ab902a3ef41e1458b948e162a095ce27025638a20adc15b0f122f7221cc4391f19229e010801f1b3e36740b5815b17b61fdc5ee481f913a0b6c523881e8eb73e643ad8326825311a42658bea824f04a4093814691473d3c62b8f508d071a0c17e4435886a3e3244fd0010fb522764dd83e717cd207e1f38be68fc3097c01bc921006d1d563f08be08c4b2ec45f2416f8c4a2f8a090c12117b505a63aa816902de12b23f6ce6d1d051f065ef86d30fd91dfe5ed8d75103d0ed65b587c0828b05141da8bf48a930cec3bf40e98a9203a42a847b18b5a1ec244bc3e70c7a11d244ac35307ca1b82446cbdb114222123f1c9b70fc5222627786e8910f07fc53a82c6910b2f6c52786d30c69220e5258a34910339e43158e7a90db16242bf83748fa70d94436419983321f4c5ef487f8152183a43ec0c70192094a048c55f0af62fac1308afb012121ee5b5887290f340947e09015064e) (q (ReplayFast.packedGroup 6 0x168a0f9c1f314f92a762d9859e953702e40618856953322445f14a9386162a2a3d0c7a115231dec49b4a8197ba019c1858a80951f055413a4a8d8362026a498c1d912612a2e31d81bb050d2a1644888270c5d2a0e72c87ed05e51e8633787a111d128e65ee823314712a065ee84c313b5271e7c6868b0d7622ac19389c694fb07ac1294493896a124a53cc82b112218ba53bca950ab129b65aa8caf16a129965ee80cd17ba0c2c05684b91089298e449862e94c33a0c18149bb902a26ea52ec16104c1296e367863494b305e41b24a57975622fa52ac01b1493006400e879094833d743524a3d914e27d247cc22110a623e233ec4e107e5138e79d85770cf90c5e1cb84e30b350b0618b82c093b32eac0c4452d97be065c29680c3043922c6135826911611abe18a8f950d6a1aba102c5b900960812475c35911f623aa316c3610c591c6638c89d894570d8438b86dd06d5172e1c18962805f00bc2e548ad819a22b2509c8a51e8d024e135809293ef19fc18e461b85c6186a11bc5b30b7208da433c63d10cd0f7631e826913ed0c7e5f58b8707b90c1e183831e93d3214c2f849c197b6297c36486f8937f0a9c2a649bb9e8e24167ae891c8eb33e6c34087588d5f1abc7d5877f9426409233dca090efe241433d88810cf126be793854a933f29bc48048cf80b612b245cc1d711711a6e056814884bb389c12e8e288a97152c2bb8a088683151c80a8469204a1ae44f4401597ce129c1a0401380260054467431b8d360c6a166c2cd06351a7634d869c88b70b3434e431788b60c5a183c45b060d1a964dd86a492e326ec7c3491d93763e12177c2ef13810ae615c89c086073a7c18148e99c6626fa329c97117b506b60d68be685570aac32946bd935e1af232cc8e917b517ee4cf8bea8a93007c2a445a589b207642d885a489d7139c2fd42e985ca0ba21ecc4eb07b1127e32c849e8bf317e45ed43ab87562faa40ec91d103901ae034806a833f06640cf468b8d160af2291c08d0a45020e0218151048a016c04145439456150a51dca470fc927765ee883313ba2fd23accfaf1f561d62503c04b093a281a3c7cd9f1b3a1e3c0b549cf939e407a51cc33b05a1226e172862e86330c642a1488f9136223c27e49f593ea40724d2cbdd02b62692147c28700fe0a3a33bce830ced240e73289028df31be45ed4a3182f209620e8c1d10ce528b67ff87da9457394418c49c790ee3ffc80a9011204a4084142c54105090be617082f90645232610f8c0904390aee15d89be901b23244df477f9eb6271a383c33b0291121631c83f917ba23ac1aa84b9015a1dfc134826b01b6172c4064205893a0eca0eecbe3040a12140ee8706944f0f543c84a07865a0eca46fcd9f02c236722e2cd9f1b3a281c0b542858336131c22d85c5062e0a14160463f8a6230b42954619887e21141ac827106c2261a24fc5bd0c32127c171863e8d9b074c366416591be263c4ae416382c6059216cc2d917b915ee04b887e8a13407480f84cb0afa15ec284478f800a1e3a512c56317b9276e4ed8bdc906339e473d829d106128865f58ae911e2192a1ecc1d307b1287618581408ac702b41858562943321442f84a179cf239ec44082a1053a16124f5d0150fb61ae47ff8ffb08ce27aa4f2c24313c928562a3901485bf01a416f4a13a02a0c9c43b4181830218da508c3590785024657e8090940337fc5ef8be11c2a092450048439086271a507cf4314112836172886a91bb23745ee4a0b82da05a24fdce9d0605202e31c8253066e202a49bce31137d0b5616a8936880310044fd4a099eb2271a16cc30b05b1281e138878e9407291c16d4a018a9a07424fec07f011a06e24fdc0a9087d27e60ae814293ef06d42e149f59112407a4f9c1d11cb527c627c843f05bb0d6416e49ef83a219d24f6c3e307ef0df41fb44498b8a0a121fbc449088a0d3c1fb42f39d320bca488c449122220921a9c353087d27ae81289e98a821f620b2c16517e9279e05685ca865f0cbc2a14759862a0c9c35a88770eb21aba444c57b0afa09821ffc3ff11111a2e7c18f950b821a2c7d549e585c2086a4f1c0a3029100fe03080c9007d25a612c86df0569194e32a865305ca25a24eec2f905a10f6613486cc86db0f641b649db815a158a463c72b118d19f633d867c835b2f8c38c81ad05552766504862693af158c5ee48bd96d622f229acbe316ee14d24eace79054239ea383c70704c5274e1fc849d0e590bc6298852d02de0bc24e8c2ff051d22761fc889c91bb20cc0a5418183020d6a35ec8dd0d7926d60df826290630a84130445f88c609847d0845f1f4517ce53e85f2905f082c51f426f84de098a316c9b504c51216417883109091856316861480ab009c02a49cf95e62be45fb49698332087a474c6c90c6d239e4c38c7713151a2e2678f768d0b2fac80590110d0910763458284806b00d420e489f806a227a157c8e712d2358415742fd91ce35844b482fc8fb700d43ed47eb92d235843f546af806a1aba33ec8e70cf91a9647386a4881f239c20741e79ac2079a188c8e712d2358447483108b0735842c1432f9ac225a419743199ac225a418c43099ac225a418442a79ac20a9a0e8c96903a11a564b48694801725a40058e4d1cc5116e01a845a850b00d414249c791ce3dba4e0c9691c9126fe4b48e469377) (ReplayFast.packedGroup 6 0x189433386090bfe17dc3038be1052a06745ed812d17ba00940308be51056224c20882ff14c607640c38adb17c1061e0c383770d8e2bdc57f828c830f2f8413286670c0e17fc30486251236293c232825f0052096459a81c703860ffc1e4820300062c1a028c41709ae0e2c528863703020d6c16d817716922cf459a8115038e070c1e4884f03d226d2012c62518ce199c33086570c1217fc30380e117c20a540ce8bdb025a2f745f2882b1126104417f8be703b20a0c4e589cd07f6108c0ff8b0100921b1c12980a9080211141ac844d08aa14cc1698beb04c209c442d856f0afe177c3eb82dd05ee06f41ae818710d60144012852c87ff2f9c1be82010e890a0e3128667033a2f6c52782da833b2f9c5f081d917ca20ac07086070bee182433386570cc2319c31282190496114c22a891b00920d545ee86db14ea206c51b8b3d14a2105404b825304ca00f408a819d01e208843f78a78833b00f45218a4d17ba29d448d81d90f9a015c032806904c20ffc1388bdd06d6264c1b0819d05fe22d44a5836d079e18fc573828287ff2fac2eb87a286ab21f40eb857b04a50a56333862505290cd62118bda85f3199c53789c317ce181c2fb8c670c4a2084552841501122f7404b804911710416024825281c32c4c0708beb020a0ffa14aca6f1386174a082c0e118ce17fc06e819517c1038631286670cc2195c2ff85f70c0e2c2c5f18b1317ca041406e85870b2e03840ff8a7514de10fc0568bdc81c32f84493882b17ce108c5ed8219089e114c12585d3166a28dc52884150716038458f8c090086098459085f1112203ea070c4d301c206640218a18820b1894633866717ca17dc3038b0b17c62c4c33086570c1217fc3aa821917ce2f84082833506aa247c1ac882b052a1894633866717ca17dc3038b0b17c62c4c33086570c1217fc3aa821917ce2f840ec8001123e04144e6833508a6246c228835506b21c8c58e856f0afe27e43eb8043038e098412c82f902f22f7453a8738852b18bc18288910aaa0bfc0ec844d0bfe182432b86610ade173c4fc87d7008606f414a4b2183321f4410f4b1f905621442f8853710a52c765f0855493f315fc4f284aa90b72f840ec81af04751d560828b35066a2f9448f882b17ce2f6c53188930eaa2f944158bdb112618c417f8be106aa0d6420f8427089a1154125885b17b62f840ec8be5112620ac13882f7084604b45ee8187032e134a42dc2d306f91d5620b84d70716294431b8177022a070c2f842d397c207640968bdd0a42016c4fc84aa830f2f6c527891b10b61c541b082d304c6061c64888b685ef006c31882ff0eaa15bc2e787d7037a0a52082cb21066a2c7426b8427083e247c5f3891b10362f740828adb17c104165ee844d08a22f94415837d0676041402182f700b62f8217bc143163e0bdc2454b2197b6293c16d4b1f92da21440ec8be0963b294416d4b178bbe1552437cb6710dd2c5634188ab142a0a12589cb0b17ce0cfa2a4c549052e0a7c5fa486f938621ba425cbe51056224c42542f983b21b1c2cf88c90b9e12ac05e883305f1223e1e98bdc90b729a45398be1167a2d2442d856f0e89216e5f58b35167a2d245ed8857037a0f24447859f06b616cc42d4b1197c207642ef8ad4961b15bc3aa4b0b8cce26dc3128a4705b51a165ee80ad06162b6c4224285a01640048088685204e0a12584c91b0d652c1e39f81e104c523f65f18b7711fa1afa55acbe10bbe019c55a4b05854215222dec4a90b792c0e04c84428d232f9c34884168f431a3c5f08e151c3a1e82580c01f0032028c1be844495ff01f4040841695f32f6c38d8a4b06b52bde0468087082d031622980a3029e0312488c5b101f50e8e48883a295eb0c043478e1d126e240a4f2c9e517bd13be5f5835509de17ea579d025060f15041834aef83b216c418b48ad893622b2414c8290bdd2bb65f0823b01d21b1a575cd750a85189e1c580970c4d2ba60ec85cf0b5616723cdc79b0d792b8e2778732916f265445b49e397ba053c4f14ae19cca0c624e7c9cf203928765ee80a7143923264648bde95bf3e0c3ac49b997ba362c32085828fbb2eac50147d989b2175c2d0468d9e4e138a183c68d0fb210745d883068e4f1c9c2f7471f97ce26e438f44a189421f72384c8f50e111d6648e86a90eb1093e7138e2917c2095c1274add819602e41444adb835e170a3a8cb870ea12b6612a844f04312b5e1be821895ab091402f83ba92772f7c1be86d912751e7e47d8a7b130116f62de879e959b0fbc47b42838ac20a0a486c90d10690d06806834117d50ac6158838f1756249c52389b714692b1e4db8a5c85630ac45f18ac709ce0e12563c2b117c62eac06f89b714b92b163918a78958700dc49544f7837613da158c2b110562f8a4cfc9ad133d0ac65d585df15861fc43f78aa30cce0ac452382da95872eac5f188910c5d2b065438bea8be72e2c2f94abf835e098255ec1d90e271b1c11f45358e2614d2300c8910fa218020c1c72303052aee43e82d0956b0c2c2ec4ab397c61f2c30081e30cb50e164158bab070929764158b6b14d926965ee89a514b92abe5f581bb0135093e1278260955b07644894aab80920afa554c46920412a9e18583888aab07642aa4aa594e2174a141c28317ed2a8e26f827895432f6c38d83ac953f1ec42974a7d8b66))) (q (ReplayFast.packedGroup 6 0x7642eb87cf0a4200b2002c0050b6100b65f086c704c206c442b4005805a2f8400286090e862f72016c00517ca20ac07086070bee199c633862514ea2f840ec85d7015226dc5f3812d12362f6c51b802d05ca224403f803d008603942298b0281cb199c0968bdb136e2f9c5f081d901c2181c2fb804904a6025c469826101f501fe5f2889105ca29444db81d910a220dc12287d4805b2f842eb86090c4a18c417f838905222a2c48a807f015600b408240058cce18940028be7136e291c16d40a994ea15c2002c0e7099e402c5f58075000a2f9441586071d1e199c3128be101522f746c486db14ea03940548bdd0cce04b2072cbdb1aea0d14793891b1612174c0ac8a37139629445268a4301ae273c1a186ed1cca2b142d88f8d1c2a2f8412482ef00160a9c3478e1d126e397c34b845b1e7615dc3518a7516123de420786a703b23edc6ff8a011cb639cc2bc89fb102a3d1c7ae891d1f323ebc45783290d6a232448181970a4e0bcc0b58ffb1e5e150c2a584e301c903de034898081cb40b44e340d7916a0dc2054cbe103b2039c002834717ca20ac07086070bfe199c32b86610c4a04cc07282650b222494054805117b6224c20882370246092c425886b0b9e0ab421185bb02ba035c07b412397ca11140ff842281ef1e741be40518152181c2fb85ff0c12199c312802500a2094c222804903fe026451b82a914a21062072c60901ce080c5ed813317c2001407086070bee17fc33386570cc21894072840b080e114c0288049007a048c56d837c81cb246c1a38be50cca039407b89cd02b20b6c0ff8443052a111207bcbeb04722f6c5f0826d10fa0d542c7830b17b62f840ec83750d8e091c10a80a3013203dc2a44295815e24a211cc36504b20454336420382662f840ec8beb01ce00141a38be51056181c2ff86670c4a298c449823906ca080c00283448407108c48d81ff04be2c0408a81c70386080c36386d90519080e33386251236097c59e83c9166a293c45b841105fe2fac1bb8203160d0a360728664850726dc1c64239939a293c16d413381c2039c5f080610152181c2ff86090cce189411c89250266199c03a8239124a2f9407080e717c20184054805b00d200141a3882b0c0e17fc633862514c6224c0bb8423149e07fc21f8b01088a13e41ac826100a209c40d383611242261c1d28b0c82672f6c012805104a6111402481ff026604ec04c8a3714a2048211cc0e101ce2f8403080a90c0e17fc304866704722f942118be100b607fc58084f915b6098211cc0e101ce02a430385ff0c122f6c012805104a61114136804903fe04cc09d81150132208409040e78cce1894073421597b60904363833b033b026409040e794de270c2e9407597c2039c6338215033a26dc5f380750bbe07642cf85b0833b067433386250ba501d62ef81d90c0e17fc30486570cc20a0c618828d0372114c125804904720afc1de83bf00ea0b0a146c0ab014a2aaa141cb110bbe076408c83f706fa0efc0dc85d901560afa10ac19d0cce18944e185d2833b29d454080e6830f076448841198482061a073c005068e2f9441580e10c0e17fc304866718ce18945ed8a6311262f8420881d905fe04640ce89c3149e2c5c4938393146e07fc0738be51056224c20882ff17c2177c30385ff0cae198403380a9042a212a073cbdd16221d9c31a8177022a09b415f83390156039c2224215846617820f4c7c90229067652782da82332f9c4db8320822f045c08c821a830f06bc11d40e7835e0df2069c5b1059502a605180a9020901c641588910a6d004e054801280a318240128453020900163338625000a26dc52382da80572fac12082450d8e0d441d140258152004a002cbe103b22f9441580e10c0e17dc2ff86090cce319c3128be7004a249c2c3858f000a00ac449863105fe01445f2882b112618c417f892705ae2f8452883d3146e2f740ff852116022b6c1304051882a02241c580490d8e212c11d8069005a0f140de825300e201445f2882b112618c417f8be103b2148456d826080a32f7436d8a7510360f4c45a8b49167a2cd4545828d14a629141e482ab0bca217c10a402b8c4a199c2ff85f70c0e2f84012858f0b0e2f9c0ec8be5105603843048bdb04321b64229804901a62cd402884150716025c12982650056045442889090be1034e5f0892705ae08645f3881b17ba21f40698be10db2076404b8253005a0eea069c41501a61a12028cbdb124e2f9c5288c1300a22f6c43e887f04a600b41dd405187a62f72002cbe701ce00145f38be51056298c44982d7089e086426b805114a21f3c44740e797b6113c10c402597ce2f845f2882b0c0e17dc3338625004a00140c38be70c0e17dc2ff8be50cce039c010804901c218943338be50bfe17dc303819d17ce07a43e781d714de0cd20f4cbdd14ea108c2e98ad917b50676129882b0c1229d40ce8be715b2174a0cecbdb11260e6c0558a8a81cf2f743e780e714de108a073cbdb0432039c17c4187830e2f9c30385f7089e08620c3cbdb14c6224c2278050804b2f9c5f081d917ca20ac30385f70bfe199c32b8661052a06745ed889308220bfc0968bdd004a01840c385d70a661ebc20682c90a42199436383b50a762bdc259839f1199061e3128667033a2f6c0c38b3d149e0b6a0c3c1871692293c16d418797d6) (q (ReplayFast.packedGroup 6 0x39c5a5823700a207140cc80e717ca0e2c1d6809917c6164418580c100020cfc12c82190a5614a449480ed0afe02bc54d81a913ad0146065825300c2246c537825f16022f6c43e830b0202052c1a1833b019215fc29780b9046a014416840c98616030a060c0e704a621f403082d101fe00cc2c3858f0a520d0c061409181ca199c31285d280e32fac13084ad1519015633380e50c4a07fc2e9401180aa00145ef80110f8a2f8a008c0e50cce189448d825f17b617dc03886070bfe032c12980c1019e114c31286670bee181c07280710196094c63380550332039c008891b05ad004607286670c4a2f9448d825f17b60324008882b17c5004607286670c4a2f9448d825f17b601540cc801101221f7408040cf834a0702060c26517ca17dc03880e50cce189448d825f17b6181c501842901220302065c91b04be2f6c19f8a0303450246333891b00e2039430385f70c4a02441a180610022039433386251236097c5ed807100aa06642fb86570cc2319c12582db0616032c436852e8123110c51a407181ca199c312807103fe174a038cbe118ce17dc02a8199000a2f7c5f2866707162f8c0388625105616443e280e50c0e17fc0828091071615fc2eb852917d60d1c2058239019e1112082cc670bee01540cc800517be2f94333838b075a025c5f1807101ce1894072882b046e026402481050b0e14a41a1833f0616030a082cc670bee01540cc800517be2f94333838b075a025c5f1807101ce181c07287dd0c4a20ac11b80990092304c32b86610e6a2f94415830b0b3e169c061833f0a56086454d83a90559040602486070bee17fc3048c670a5214ac2c3857f15360a32067c0af1051030e43e825300c228e2048c91b05ad01fe4a6881a80ab1894333801317ba039448d881a80272f84312800517ca2f7c009810517b62f8c415819f165a0e2c03880990092025c01380e50c0e17dc2ff86090cae1984633805517ca1a4c5f1882b035616440cf809910fa00ec3988001067e096410c80911251015603f80e70ade163c2bf85d70a5214bc205833f04a60154444831f0402192a03fc66718ce17dc013810517b6004c04b8be517c600145ef838b00e2039c415862501ca08dc04c80490bfe195c33080cf00fe030c07286250cce07fc2e940c3953614ac297840b067e169c1cf82531066018406140cf8c4a199c2fb8607000a2f7c072810517b6004c5f2869317c620ac0d582a9046e026419d826100b6030c0ff85d281870c2c168405181860cea009c62517c6199c0028bdf17ca20ac2c885f7004e04145ed8a99002603943038c67007602dc02886250cce2f940028bdf01ca2f8405b8be3105615cc2fb8027020a2f6c54c80130c0e195c3308c6700fe033c07286250cce174c0ff800517be0c2c11b86070bee0d0c19f833b0422006402d80491575033e294857f0552041c080821080a303041a1833f042a0cfc07286250cce2f845f2882b0ae60c2c30385f70cae19842bf85a705b6110c64d82d700a20ab4125806102a6033c19142158a5e0b6c065c0e50c4a199c2e981ff000a2f7c11b86070bee110c64d8be10c4a0c2c30385ff0c12195c330866705ae2c040288025049601240308235015202e419d40c18aca105205bca4705b501fe06580c1016e01fc297421184c2023422182da820f14a429584150b4e041c2518bf481cf162407381f2821304240a881550a462a7a0d2c34711b20862009c10517b62f9400980c517c620ac1508b6709fd004e0248be5000a2f7c0d28be1020a2f6c07286070bee182433386250422004c10a82370616174c0ff89da846f174c3b98730842b1fbc3f8806104a60cfc5018565082908464158be2834b2f940d2882b17c50696312862e834721c420a419f87161a4c2f8412590560842082c6670c4a039452782da804f03943338625004e2f6c52782da804f189433380e5004e293c16d4027800a18242fb8607020a08541488299046e069415482610676012443e819f03460bb432b802517c2094c0f98061004e049406782e885530d0c22782188533189433385f70c0e039410a829105320234043841914a20b6a14cc0e50cce189414c809901890a665ed8a4f05b50a562f3870f0fc10a36012825300aa0df4130828d043106961488237000a041430385ff17c2177c2eb829503fe29bc5808049033e06941b180ad13e10a5633380e50c4a174a148cbdd0c4a199c0728a750ba508de0028bdf17ca2f8c41585ff0c12189405980bd13a21cc2112c0590062050a10acbe5042a20ac5f141ab871606ac5f14215800a2f7c312873101ca2f9433382150c5e22445f1421590ca0b6c4f089df0be10416312866701ca041452382da840701c45f14105867e2f840828b37000203940028bdf0c0e17dc2ff860917ca199c32b866118ce189439882db14a2135c20a808907161a4c3178723012217ba091cbeb0792191c1128b1917ed0246057838b05fe2cdc59689a10ca206841458a8b09f60a645f583c901220bc42d382ac820b00145ef8be5020a22445f1410581ca181c2fb86670c4a0cfc0828123082a294416d4133884e0522091c38b0be104165f2882b17c5039e19f852881cb2f940028bdf13962734391862514f22f8a070c9b717ce0d0c56c40a997ba21f41298061029500160028be280ff15fc42b403d97c2) (ReplayFast.packedGroup 6 0x4547478f270c8a190c31986ff20161ec47328a950a5239b407283471d061ffc3fe850b05e637f46ba8f2f0a860b3c2a58ade8383008c1448add046e16041db41a1824620b45d58be30b2209b408a80b108fe123c5f08bdd015a052439b81a105ee297455083d5033e0cea0d0c123105a2eac5f1859104da045404e80b1013e123c23f8be111221bdc5ee80ad028201a439b8383071e11dc243892717ce0b14138801f00460684381896b0c9201c20d0c19f14da2d7c5b381a1071610541a382390e1607220d0c651053a07040d0834708660b1c29441a1822a08e449481a1039107065d58591022a11bc20a8347047220a439881a103da070443081dd0c510bb619d82e914ba29b40b787d485d32fac32283d4858f160454d41dd8bd2218a0e4c3610bca287c0b8419f8046007c5f5864500e1063e5ed83ad149e1b4c38a870f111a09643d2843c82472eac1c78be108ee121c2478927024609b40da81eb039213940c586cd17c606640c78bdf1056224437b819f05260b0c162419f97c22eac5f1882b11221bdc1528bdb033e07742b785d717d60b0c1638003058618ac53a817302be1c5a163ca7501ae13fc3288b5f07161c0411a86db050d0b163fd819f07160eb2149cbab14ea2074169428780d2087e1e7836a833f1fec3ea816f033d077637b804483932eac4db8a4703122f74056830b17c606d45d5882b05ee0a1a091cbab07320e3c5f0847f08ee1234243848f124e1b04055860f0716048c0a48a1d010a01a40e484cd058a2f9c5f1882b16d6189c17b8be117ba0c2c3598a3b0ae6004c2c984f9143606bc30c82930ade08da0e4c0ab0c1e2f841c5812317b6293c0ee8be10156183c1c583ad17be07645ed8a4f029228740208069010a2f74185826717560e1c5f188930cb20e7436a821f14de29cc51482e9039229bc5ef81d90b6224ec00986690dfe2a5c5f541c984b20bb44c3856f0232164c16381c90dfd087e5ed85f90f52293c0c08bdf03b228fc4e185b11276111c334835917d626241d8898f13262c6c10f41dd97ce26dc0ee8be285ef192431e88be844f190c31988cc83bb2f9c5ed838b11262dac4e0818103b9072654a8bea824702ac1338bab14ea1acc5f384cd070e2f6c1d68be3149e24ac37d8bdf0e3a012444989cb0bf21bdc32c82590f0e1e142d88123116a1d8c27b8beb06d6263c4c9856107a1048e5f188930f0a1e1c5d58a7512561b440e181c703921f6432885f117d62cac1138b6306e20f243e18123079e2adc578850085e30df44a342ed86b223d4479878117d50ba65ed89951326263c4c880ad17c620ac10f838b0e2a1c6c1b08be704e20df42228867083219240b78b54843f2f8c5ed85f90ca61e9c2b0405d8a5e017410f42dd8ac22d52105c3cf04160daa169c11512550b464d68a3a85872f7405688ca855706044d342a98b3230e42d142a18bba0bea14cc95305590a0e5f38f7905050a565368b5117d6139c26d429194da2d445f584e7095d0a365f28891105618ba142c1f309a10a0e2678758846f08ec0228440842b2f943918a848423016c55e420189c20c4a0e2c5c906250706216842f051106c60e38a308357021c03e8288810302340408288834b0d1c20a41a390562d9c5ab405d80ba1eda0b4c38b013212b4178416780be0dd20aac519032e145410c80891049051e0b48a0b02ce12b2099cbe70936025c20a410798e6256a082c3bb0476017c55f40458476011416441018bd6322418240ed912618d41ad86cf0e2a1bf2073c453083103965f28bab1056164454240d990562d9c5a940cf8b5e138437740cb97c620ac5f187d111221ac2049c097012503265d5828281870e2c42440c19f361ab419286b50d120b0420e8541204a405443b88af017f133c7d740b98a6a2f8a048c5b30b35015632f83490c6a0e2c250841480a307fc25c8a3680932f6c527874a804f2f740aa84b3028d00160028bdd01ca199c312891b103500160028be0804b2bd4179400581ca199c3128005016e2f9a009c1ff14de1112008c449050a1a1c55484c6800b03940028bdf0cce1894008826700260044304802480272f6c2f385b4802300445f1866717ca0124312800517be039402880131056224402a8199004e2ccc27f82a1018901563048c67031501465f28bdb075a0a545f14013871602641d6401181ca199c31280b701ca00145ef8be50cce189405c86250cce198432b85f70c0e0014072801100262ccc5a58be517be067c11b891b00a2173c065825310fa0c2c43880610832114446e405181ca199c3128be51236319c33086570bfe17dc303800517be01540088013169608dc599819f00a2024405f8871082a1cd406c830b018502fe333891b0c4a319c330865717ca17fc2fb8607000a2f7c07280550022004c5a582371666067c0288091017e21c408d84190196169c226845104a621f403089dc817f2d2c072800517be181c2fb8be50c4a21c420a8735067e030c17f8a990bd902e65ed83ad052a2f8a048c5890b2e07cc61d80e70dc20cfc20b84150a6202442738552812302fc19d892d026501465f28bdf033e2a1c5f5830b00a215cc5f140518bae174c537805106ea215c02d81b1076900460028bdf00221f445f1405185b6092c22140118122066402a80e5000a2f7c30385f70bfe199c63386250022))))) (q (q (q (ReplayFast.packedGroup 6 0x4262eb8aac820329e45f240e394c62f9206bc4a90c3503161c18204817b1c645f340b196ae329c5a8409f82022f92049c3f50125027604c80c481170b8c2de4073976218ba037c9bd14ed01664d988c680a7007400c824e809f2fac276856c8083279c5ee40398d362f72018cbe517c211dc5d581230e6e2f8c01881bb036a06bc5f586c100e6014c1c78f3b070615dc79381231d1e394434a80311cca09cc73c869908b61a8c5f081b50d8201cc13381bb17d606bc13f8c3117c61cdc82b882d1756385423f8477091a121c247892704ae221c1778e5d0ae61acc7388be71ef23a1c267840f13f620547a38f5d123a1aa401c804117ce2f8c5d5859100760d9411c81150dea0692020cbdf1bfe205c70e89371cb239b474182f31e5e3d0c5048f811f363ebc020892b13863e3415e902d064e0ca401a831d0cfe138c33c867514020a9c1808d89009e35ca020cbe1048a007423b848f17b635d43cb812102d62f9c2678f7907060e3c2bb8f3b1e4e38545f0825705de39747388e8713f620547a38f5d123a0c043d08e591cda3a0c1798f2f1e8628247c08f9b1f5e1a5434c845b0d46103c354848d090e05b40208151077636242e785dd133a40b433a867909c61a047d58327065200d43fc831d055a0c441718dfc80a72b1c3fd404f80b605440a6403985ca224c3cb403182462f8c4168bab17c211dc24780390ae600c437b811f00c6016402088510b020eea018c38f1e760e0c2bb8f2707320e5c0918e8f1ca21a5470a8be10072095c1778e5d0d2e116c3518bab124e123c0278a750d663de42078477105a2f8c0188be1175615cc36d8a7516be2d8c02980450ade175c5f580d7079e0dac47380690dbe23d411e8063048a047c5ef86310c5e00ec391876b052604544948700806315cc001873720ae11fc24680450ade16042eb902d17d6402c53689c3139a02c45ef8dff048a205c11a8e1d00d2016c0188041126e1ce46c4885310a20874403835911e20a9c2f8873f013a27ec4408a010716132c5158e6505aa2054481867502420ff43248f4705e619e43f98f5d1e5e138c2a58ffb1f060a0a029c01b05fe1bdc39882e5112629245ed404f97ba0c2c161403982462f8c39b882d17c211fc23b8487091e249c04f8bdf009e022c0278be1013e2f7c0ec812317c61cdc4168bab071e11fc23b8487124e29d436d86b317ce0df4029803914020a9c1808d891aea35cc0568893082224ac45a8771138619a4222894717d61924321863306b201bc1b5873906ce265c11d84e7151e090c24585c680730e3c79d83830aee3c9c0918e8f1ca21a5470a8be1013e2f7c12482ef1cba1a5c22d86a31bfe205c70e8937100e27ec40a8f471eba1a94027845f1756249c53a86b31ef224743548be3105a1b6c39b9057091a240c1798f2f1e8628247c08f9b1f5e00e4324864504ee2fac7328e7901ae19d433c84e30d023eac193832900de2d544e1902d1f1a02f201cc927090e11dc23f812317c6027c0278bab00a629d43598be117be07642d887fb007205bc39a81ab04c100e60918bab124e0e3c53a86b308ee1fec03986c104da0e641598be706fa2f8c41686db0e6e2f8423f84870072029413082e914da270c08a89470dbe0d6439c85c681172f74056830b0292038c5f081d9175626dc17b88bd14ba139c5f585d715da022c14440e397ce038c1be816f0832135c04281de81c72f845ee80ad02920c2c0ec8bab17ce0df40848bdd061602b40a0806903b2270c5148445128e19241ac83670e72139c071410994da2d445aa8beb09ce19242eb8aed01161fd2071c5b10b8d02f64fb803480df2f9c1be838f14ea11dc243892702de2d7c5b18419079e01cc3ea836b0d822f6c36f826d05a500e653a8bab089611141ac89c303122d545218a4d00720ee403489931311014e5d58a750d662f9c1be8be1105a09ec13e86f7088a224c4e18bdb0341013e1c783830732048c04f8be3105a2eac23f848f124e2f845ef824104e207642d88197030e232410e82e517b6013c37b8a4f0daa014c08c85cd0c6a069c037856f00d2038c03580490f4a1a6a04fc12317c61cdc4168bab071e2f8423b8487124e0a942c88891013e29d436d86b30e6200ec45a8115052606245ed8a43034209c405e8a6d16be15841e78b19131628ac47a81c0817b2fac26c819e813f048c5f18737105a2eac5f0847f08ee121c2478bdd015a052404f86c100e607245ee847f091e2f840568149124e0e0c0918be3105a2eac2c88271031e054c04f86c100e6099c44886f70e6e11dc2468487017a139c2ca858d09b20e1411d8beb17ce11bc12682990c4604cc1a3803b047102f65d58591033e02c41b2897f02a60d941c2846f17ce02b45d588910dee1bfc4b58289017a0a84084418f97562f6c2f3818e83931fec4db88bd1542139c17641c1918609620d0cbe70f261f54130896b09d60ba2058cbab13961c8c146409f871e3cec1c185770246394434a8d8b054e1a3c15c87a11cbe1a5c79388070d3a1a8c74789fb102a3d1c7ae86a51cb211fc2478be117ba02b40a48bab105a2f8c44886f70b221cdc82b8e1508ee1234243892704da027c058809d022a06843e587d1031e278c320802702a627d41768023033e093c52e8a6d17ce3de40b7883d099e39ec0e0902d0fa23fec4168bab0b22) (q (ReplayFast.packedGroup 6 0x110e5ef844303b22f82223c3010a99110e2238443060235d41538d8b09c229d421e85d717c10f160dd83c4888f110c1538d8b060235d45f28a750e6e108a221c80d14020792087c10f0295110603384bd13ad10f62cc86250cce20d2216cbe10376147208bc21917ce2f7c21e86d9022e10b221ec023003a2b5c5f34349869216a2217ce651ca23a3c541442d97be022420a86c70226086a215c2c91d1e0bcc13ace6504e609d2195c70f073909f64fd8e8e84eb39e43f641e592060bcc74741cd97ce0ab410c419f80621cb20b6cb670c8a2fac54383e4828f01143dc823a81ab3e347bc8f811f3602fc18a82bd064e21dc35b89c681a307340f283c88137246c4ec4081854a0f3a036c2ad06fa0b840b6891680d72f845f280d117d6175c27781bb03e62f8c415842b112210b45f28be317d613645f084ef01aa20ac39e81eb019a308c05280190376191404d85d101be0ba42eb88910b8e16bc2d6827d1762120433186f7028e155c040806b04ea01b4195819e84fb2fac5f084ef0e7a07ac2eb848f04f910b60888045175625b2215c0d109de2fac26c85d703e62f7c2d885c688533cec2bb8a0e884f09540dc440b896211344a3426f904609ba203c7230ec90bc61f182f08803292c1ffc71b0eb90ff626e83a2838302940e043f58bbe0dec49843e58c9218f45ab42c3835e090416141918dba06421efcbab11510e8e44983a2878b2f842f182c8877f2f8c41584fe876f28dc6528a34863f139c3a8831e875f12d44f643a98c9217d21d2c9450f1d09de5f18be7136e2dac13b404797be16fc02340fb928a1614440404797be03ec36c837d008e08821d1c7150bf10e7e2b785a087372f7c3918b0f0fa21f021c6cbdd00b62552035cbe1036a1764022806a870f1874167437f8e1e18da082c24b02090dde2b084f286e318741f3863d0c25059e5f0824502cd0d9e5f383e30e6903d61b280f486c7246c1e9435f8dd2143c3b0434197c6224405c41cf915e22ac19483408397072c0e7435d8df62f921adcbe706ab18743ea40e797ce02640734349992225620e7c1cf09fd0d0e3c58bea86731f441414335939627345f2872301c90cce002827e86472f9c0b78345082506ce0d9855086431d445f5431f89b22faa04fcf431412027c7a843139cca39b2163c9d5058d0c465628be48613249c1c1881a860b13642e342fba02a1adc57942f99c2a06843d08e5f100d0bbe643860285db26dc3ab42139302084c4c442d38cba022a168c0cd14650b3e31c835e85972a1c4bf42c79102000c4a28260858b0afc2cc42c397c208ec608823c84df1e64137824e856b2f9c24d87fa856716cc2b785a085570d943a842a187ce199214ec3e716a10a6635f8b67016101c65f584d90bae1e8c5ee83d500e20cec149c05b029509ee1cc81d684cb2564648895c83a716c43ec41c58b9e17745fa4191932a0daa098c64509b210aa092cbe707ca0cfc092837f0431049619f84d2823b05bc2fb8b5682232fac26c87bc81eb2e1c4608c8b169d027e504867b13363d3a02ec05d17c901d62678faa80bb0a4c0e280f5124a2eac4e187e70526044447d8a6f170e04d4097813117c620ac5a7807513862e1c4928bab05a21f9c5288be717c620ac4778111159a1cd45a7829314de04d4097813100ba293c5ed8925127a05d413d836a80bb25a44928bab05a2270c3f38a4f05262f841328b8717c620ac5a7812517b62f9c08881c511de2b3408e809709d202645288135013e135c19f8253053204d42d881d311360644072805c85332f7c072411d8fce293c5ed80cd14a224941688135025e04c43fc829917b6013408e889a853325a404f407597ba20744b486df17be24f41b5898d09c20e3c03a856f055109ee333838f04f5027e14c82ff013d0a6625c842f13ad04965d589c3170e2a1c0928be285272eac4e1892511f629bc5c38135025e1c8c0bc8be117be076439c829909ce13841498b4e853315c42d8429390562f8a0e2c92500d20a4c5ef8bab13861f9c5278bdb05a22f9c528811114de099415a893d009a0dac1c78be10532034424881c485332f6c5d58be31056226c08e80970b922c5a149c7f10e4103d65d589c30fce293c49282d114a204445f088fb14de2a1c27380f50fe21c840bc813501ca2f8a07acbdb17ce09945ef85b103b215c40cb856f0bbe1ce42ee85cf135605e45ee80cd01ea0a64311829285332f9c0a8833b068614c429482cb0666055207ac14b05fe03d2149c621106503d604f8be281df03bc07a8414851b0cf406742898daa0ebc4ae428397be1c8c2fe427f8bae13b42d0427d89e2166213dc3ef115909de5f38bdb1496224c38d82ab0bb5002658d800884cf29d45844257870624c20cecbdb06760674130411982320df20eec66303b9093638785f8801329fc004424397c2175c3ef4107820e257a102c35911f6251a0efc1150dfd077625b82fa832f2f7c0cb82411191072638587250bdd070600f801904aa26dc4d181b8835718bc3188be105fe019c16484df03b62f7a0d3c6d311321d720d2c36106d506861778e270572205c6ff8dfd187e38a20cfc99707bd04160828be0831f1e244d24025861200920c3cab317bd030e34980c282a7270c12a89b716022f9a0a0cbab0fc5048e5538be082432b545f0411982322f8208fca890e11) (ReplayFast.packedGroup 6 0x2f9c2708005001a003c00086e306e100365f2806f17ce18741f784e1000a000409a8137027213c40068133068e08e2006c7051232138454a88f5000a2f6c006864d020e2d145a686fb056500365ed88990da6003458d8b1900de2f9c30e83ef1232138454a800500020d1c46b80550f0e1e1426e86e30c261924068874917c620ac2b0874081a325642d982b30a5214c42f181990a72034428544f18d8213c22f4c04117ca04d409b8139022a08e449a809a87fb0ff45ed44d5800a01fc270800117c21354371806f06e22f9a2f2c07f00de2f9c5f0800117be135437184e1000a0dc226ac4e10b6200141cc86ee808301bc5f384d509c201fc5f0800500022f7425c837100821b8a26acbdd00fe2f8400083dd01b511d6527852c84a323d4128407f97ca2f8409b8139175618f409a8115124628cc0ff807f17ba0014000806f0fc2207c5f38bdb08ea289403086e287d3129c191407589aa01d205ac3e90ef102ce05a80b30439122e08d8c67091501ee2eb807a8bc707d45f0455d920a15742f0c8a31e8509760a28bf514c209740e845db8132104a149cbdd02a20a4a2e0c4e7162d0c0618088e91c2a111a179ce5105e639944f745bd90a227a22d4cbdf0b7e23e2082c10517c1168e455859c8b3f24dc3bd82a68b3b151c4f5444f896a00741a782f0820b114c22781048b2f29ac5218a3e8b2b2f74185884c8b272f9c1f187d488bb2c3c3bb44578d8e115c22e88cc8b1f1b8c549412f825e25344d4433997be2c3c19c458d8c022f7a2c4c551100d0ce636583388b0f29bc4e28a048b0b290c28045818da6293c4ac457f83fe12e42e9457b8bae2af206cc6490c7603622bcc79b04b1158e415800517620a62153c2a711d238544df443d8d2a10f229ac54d0aa21a5c403853481ab03545f3406d80da2f6a0f3c52b03cd15767af891c8ab33d7c4b845579eba25c20c2c8a5030915564528f488aa720540c243039d0a0c0a179ce8505e506860d08e5e8017068400542b9857239722a8c2b91cbd153615c800a8a971fac339453b8fd6396a180c3010cdd148e180868e854f0a9c33740ed81da2f6a27dcb0f0a95118662a84fa83672fac56e81b2888316bc23041e5938607920cfc3e3033d07064e181c087470e8c5ed432396d60c8a1c3c3e7070d0fae5ba8874879b15bc1e6402380462f82166c44117b504fe09f83ea81f73a3c180868f05721e8429182cd13f614ec07d454b8fa21bf44728b77156114b648d87e485f32f94415854b175614bc44882f91aea038c20887ef0a9a1e8429682a71b161db43b9874d158515367478e150342148c72f82cd100e27ea17cc30105f1152e19a852e86732f7c448833885f338540d087a10a463a3c17c85348a7738545f08bdd1b1619044ce452f9c2a068415d85231d1e0b3429789fa8a6f12e42b1443d8d2e10f229ac9fb059910f621e82cc8a5f397c403452d9b120a9c3d0452b854e1a3a07dce5f1cb625da029c9d500a6208c07d45238016397c34b451d97ba362c32081e685df0bbc5ef43e587ca191456044d1919a23221afcbeb0c721bbc268835f03e5146679d8f43108503de5ee830b01ed142e47f8bde8a030f3c5fb8b19131513ee39b87b289ef15bc1d28be089e30f040f98be089d72f8c5ef88910f96196c0f1864e89d3128445540119ff63ffc3d585410336004416044db89b62f9a271c197067511862d985b1121e118226dc44f0c3d135634085c0833f126c0cf442580b6109216ccbdd00ce0b62269c3f914c913360cc88c8897b0bfc39844b7949a2e7c51b44af9756099a251cbe707ce2b5a250cf8d05790b3e1fc82ce874b16c40ec85c6863319e418c8775074901d67bc8be70d0201d212dcbe310a6096a0fdca890d7a07ec2ac448f89be0e22245c4df0b3912060028896823f246c4e5811e860b175c18242c586ba0b1223fc0970ff10bbe177860a88cb2b3c569898a88bf076413f444b86b223d42fd402d97b61c541d6402383b2008c00f801b0bae00b2221c385195e295a220c7c709a90a0e5ef8135025e2c3c365828287d705cc48342fb963622d45d485f2811b21dc17d4087811a021c20d41f983b207e42d841e587d626dc0f28946887b201c4fd442b8062274a1e6c069079a0ec207bcbdd088203dc4eb435397ba156c2ae833b0972052c41d88ce858729d440742a1949e1192144c1ff14ea275a0e4c9cd039109d61a3828883cb113c5f341d785862f820c2c69f0d42228c7a34017802e3624153880d1402079200bc0171b160a9c4068a0103c9005e00b8d750602203450081e481d7094c19b8352802f117c15d842f128a275474782f317ca2f8c4498e511886110c5f58bdf17c20aec500830b085e396418082751ae6076400b8be103b2394472c830b00ce177c2154017802e075c0308927085608f42b7824501f61e0c36e879f14ea0dac4c0818506b210045f386d90541005e371801714ea2f7c2218beb17c62f840ec82bb085e1384225806900b6098407d80eb124e26541b540eb81d610f2225ca7517be110c5f58c4317c62f840ec8e8f05e6394415d8e5904ea10bc1858be5112610ac11e856f048a1b1c07d87830dba03ac49380dd130a1e7c332818506fa112a22fc2bb03c90b162ef82c4889710045f340eb8ade310c2218beb09c203ac48d879e81d70d3448f80eb0cc9))) (q (ReplayFast.packedGroup 6 0x111c816844d13de3a3c0db825d028a19e47978a13135e1a342ae814280fb293c449807d011e1b1c39a408f8112000c36986d5011e2d9c089838b0826147c293821c811f3de40238f271c2a002c00186d30576068434b88070d3a224c527807d05fe022403485cd0aee078479d86a3081e2f9c267808505523e34353891b06ea173c2ee8e65081a402c5f590571bfe1b541248ffb0b621cd411082611ca2023c72c8e6d016635cc1d1844711c627bc1818939120a3e648168faf1d1e06dc18a8f2f0d6a027c18384a10efd045e54381a2822716f42d840b397ce044c059846e810b224c0428241022d02165f380850c39050e7c18f9900e902ce4f282e30559023e034876317ba01440b08594810b000c36986d5010a022444985b110a60874293841507161e52042cf7900d20bfc0f08f3b008e15dc7938e150016000c36982bb03421a5c36a80890b62201c34e86a3081e08f410e808f1126293c03e8ffb123610348058beb17ce133c1248e6509020aa4747827304d6005c13e8f8d1cf23cbc50986a70aba3d0c7cc8a091f5e128418a832710ee405435c808509c2001459a872f0d8228d2042c6d50da639446ff889313d2096c3a788e31ae6409422389ef0cf21a3433f831d1ffe4044810851b03360b04224902d098d01f65f3845308320e2c17f806901ce01f404285f90ec602ca08bcbe70db2091452782ff00d211bc3df861d06b61cd42fc86c70ec6056c03e80b397ba050c48d80508113076c071404797ce011c36c800302ea224c034834508de135c0448beb06aa038a044cc3505fe0e22023c0030daa05d45f382ff00d207642dc8235081a06f45f58199008e0b2c5b38a87022a231405985bd07160d1420d81d50825011e0cc905705fe01a40ec83750b9e1774206900b17d607842dc80030daa05d45f38e1511260d1407188011d1e0aec42981a1059e201c4fd808907161c3c41f84130556399481680468113038c00188010daa16e40ec889317ce0bfc034823501660d144f4816f0e6a022408b8261149e24cc2fc876317ba01440b0859483330c841c582ff00d207641ba856f081a08d40de85b900061b5444980e3100227a459a8b2d1666191c4b78973149e28fa001cbe71126040c00186d908dd000e07181790646293c15b819903da246c0018b6707d60a6c115822304c9000e191806905fe246c07181db06ea17742e7823d037a15bc2068beb02f2224c0818a4f056e06645f3846f0b6206fc38a883f075629b44ae89cb066a0d1c25f82eb08261734476862306fa1324156800305be1d8c31a804313c906fe48d8a4f17ce224c3ae81bf075625741a384bf06d20d7a132c3cf04c90eae1b089650ef90d561c5816f12d60d542f843239126040c5f383230db211ba191c2b70646415c5f38e1505fe224c03480e303b605e420683751d1e2fac8058a6d13860cd408a82bb038640b40d088070b7207842ee85cf1cca27ec2e683ab008e0754237429b83462d544e686be83ab0df43628524808f3cec29782bb1bfe3e347478be7099e3de41248e151ff611bc02386231ca21cfc229844d055a051472c88e305360b8418986a31ae624bc207844714261a9c4f789050cf23e6479885191f5e12840ea43ab97ce10541a242b797ce0adc30e88930206293c0ec8be705fe01a420c84150db20d1c11a840d06ea06f42b7891b12ba25944b387d7147d0d7e0be83d0856f224c081832083c3076423541999126040c5f381990db211ba0ccc8930332040c07181db05fe01a411a840d06ea06f42b781db0b622fac0bc8be7112607841a3841306d225ac1aa84fe83c3246c5f58a4f02f2224c4ab895d100625944b382b7097628fc38a870f06c20d940f08b2b0c8d0d560e181148207293c17f806907160e743ae80f302061d8c0a542b78ca213341ce419980d20bfc07185b917ce224c1a282b7059e076c0cc87ff0d8a17341be432197ce0d1430e8414859f19441df838b10710ade4498139056e05bc32a414f97ba02840a784208037007400d8bdd0676033421242b3949e045404d42a9938611d20abc15708010a1673682f2811b3e643548faf064a22bc0464251864e0232126cbdd0972276a03ac68100ea3ec40eac327062a02320e4c4e709b20c820dbce8f17c22f7c12482bb13e60c4c179413989ae086420b8bdb0716299c4498636826f0724188413597be16c40cb40d183fe29d4537885909f101e60ff8a2480ef224c126406f8bbe0aa202ac89307fd01065ef8be70b62065c1aa400f801a2fac2768be10896003c30e8be1001a2f9c46c89b7123219345a18beb0bae13b41d28bdf17c615b428681010bc60cca007c00d17d613b45f085d70f4618e41ea8005059e003c09a8bdb026e01dc03c8be5095e041a007c005001a2fac167800f04d600145f58be100020344142400f801a0004037800d17d62f840078919000a2f6c020800d17d613b41fc8460808316945ef8041149e015209bc00517d60fe4276846106bd04d646c8beb0002297c220826b03e60cca083cbdd09721c1a068cbeb17c2175c27681f30d8206dc199850f075501be1fc8be102662fac2768461000a0a1202ac00517d62f842eb84ed17be29f45ed86d312b22f945f1872903aa00b41b0404191422f8a007c70517c1003603f8be104a2246402088f50bd2239c26a85e500de) (q (ReplayFast.packedGroup 6 0x40203cc5d703b208fa027c069036a013c36e8bdb034628940ff89b71201013e0da8b77009e2fac37884810e3e07440da8bdb00d2076405189b7006224044cc807883a32f7c19c870d09f626dc1b941cb8e1a13ea0dfc52509a106d65f3848081e70824198404f809e2f6c034848117ce26dc48081ff18ee2892027c5d7036a06fc5ef8891161e1f4407982830c76072c02780cb11fa13ea0e5c4ed0a2e144c309834b066506fe2eb84ed074906d65f3838683630e6437541a7851e1c4a0d1c53717b9066e48d814083332ac447088db02ae101a0bec82b0006224c2084165a03a407c0b284ca82eb126c39e838f092505c60e882f282cb2bec57e83fc82c70f6436080a282c301a40de823482bb15bc2ef898a82073994081415b8a761dec4f9415783961cfc131414597ce11bc1aa84d6828720ac5d5886e805b27cc01640039056000a09ec38f0cce0802029ce6d00a503b61c7806e81830304076411397560aa2060c1f10181043e2bb8a08805b3994736802d0605014e497805305e500ae732802a81673cbc059410d95f60b1a081c9f3050903f65d5835c81e705fc0bd8602818f362c3b88d8881832b94573846d0d860faa05fc2ad0ff102ce2aa855c805739443a9802a813f415c7bc8be71f023e6c05f80c1115e3fec194859d053213a203bc66709c201dc0514089900a297203ec6d306fe085203bcc550e6e0dc2039c879060d00ce7328e6d14c20c0c029802d9ca227ba015c2f300a624ba001c91b000500a67288e5880072eac0018bdf00521dbc4958334805300a40158bab0ae6000c5ef8069005a00ca02ac403105d00ce44982ff0da6293c5d58bdd00a200cc1528591066a0d9451f825f06de08b41268595110a100c09e402d97be2eac5f58335149e28fc12f83050b66259c2c0402980521dbc0018bdf17560cd4495402980062f7c19a8bab00d22f7401680550052124412f405585fe1e32014c5af00562eac2b987d917d6000c0148be717be0bfc034833514da0154527888a80ab0cd45f38345175601544968369071603cc1d6405597562f743c6802d83fe12e4519402b8056000c3b78bdf175624ac19a402b975600a45f3800317be0bfc44980690c3a00ac32b86670cc2038c2c88a4f0da6097c51b810300aa224c3698103149e2f9c30e8bdd07ce0bfc03485af06421a4403e83a708a229a4059802d110a122c16f81f10b9e1b940b184590f59015604f8171068e07dc20983fb00fa0caa015c02917ce2f740018bdf00d2293c028802a80672f7438780ad13ae18da015c6d309c22f7444983dd144a12041ce803b066a09ac2c8870f0fc20b1400782588053292c38d800317be00a43b181a6805301a45ee807317ba292c019800317be0bfc03487470da601540a580cd00562ec45ef874717ba0bfc36980550296031c525871b034e224c014402b80ee00ac071407388862eac5f58573024500a61ee828d16d600a2015c7ef1105000e48d8bab000500a60b283d08007000c52580890052095444e8a350912121c5b582908053000c014876f0d6500a6044800314960bfc449806917ba0144039844314ae0e143598beb0c9227fc27380290055028e27087ba805700ac206407380e6199c04484e10b6200c42cd40738006292c019807705be14fc45d8bdd00a2224c0348a37045a01ca03bc17901c501ce3358a2503e22be202aca4b1126055c37c403382fa05ec02a402997ba0bfc05189d70b76056c57c400397ce000c5d58a4f1115000e48d800317560aa2001cbe7000600a424d8a67093211ec24a847708e601cc03480fd17561b6461a8241048a224c03487630ede24ac03b8635139605d436a82f1044e0964019844504da029405586c702170d3412940fd85fe1e32014c91b0051023e2708b168053000c5338be700e61b645d5802905422eac51b81ff076e023c4a386490c8a0d645f580e302f206c41b289790c8d023e1db8a3703fe1dbc434407d81fa043a039c00314ce2f9c17f806903b208d41ba840d037a15bc2ee85cf00fa042c23c8bb1106a25cc48d8893054201ca03ec00317ce01f45d585b108ee07e423d849b08e601a417f81e1123607641ba856f046a06f42068a671126173404781b5055211ec23b847300d20bfc2068beb06b20814178840900ae0c5c12982d5050211c2047c4bb0c8e085c115878d11661d8c3b7892b11ce18d459583cf1282204203ecbab00d20bfc41a897303fe000c533836317ba027c48d825f0b6207641ba85cf0bba15bc11a840d17ce224c15085cd015a023c311810d066a086c36a822504ea01f2047c83503fe0d8c5ee891b17d606f40478595144a192431981630c8e07f43648634816705f452d407397622fac034808f0c92191c52c8072811f0bfc2e6808e813f25844b38a36811f0f4c51b8bdd015a16ec009837d02ba0ab2042c4e11162225a03ec37d0271000e5d58002808f0cf44b1400380d2022417f809f17ce01a400181750daa05ec02386d3010a01f404786d9112611bc1aa80e2813f0e245f5408f82de415c0448e150576068417f8375081a2fac8058a6d13863e340f085cf0bba3994403808f02260e2c28f85250439023e5f384cf1ef23c9c70a800b0576068434b869d0aee3cec351840f0d4e05bc6ff82491ff6188c31082210b62394405988f904b639646b987bf0996) (ReplayFast.packedGroup 6 0x115c1de83ba8317094c252818d031507e65358a43146d078e7c686bb03c63e620fbcf8d0d561a9c7cc84cf1eee02ca0f1c5570bc21562046c185008e103c04641e182e21dec2a541db91261bdc318823b000615bc4c241cb860e0af43bf40cb9cf239ec065885d0c5907160ff828900c2202a0e0cf8d1f021aec3574199888e3de440b854d0d323edc79d8f8d1cb239b4530831b13de19dc0c28047081e3e643538faf064a22bc43b859d202a22ac35c82bd060e04fc812901d203e2bf457d8511065e10ec6c540479e76284c02340a5814a114c0dc419781321e4c1f4817a83270dac4c381ff1421041e5ee80cd020d02765ee830b17b60a4c0568261108a064c04e8297053e1314373419397b62f74149819c82f7095414e417987ae233209fcf311e86210a087c3e309720ed2079c44f04c103c6570868c81d702944fe80eb04d60a2a077c37917ce0f8c24e8bdf0b7e1e4c0cb8345140d03865ef86ed0441032e73d813f1cf1022e20980ef01e2088200ac02d0029010e5f5845d0abe1364557402d90562eac2b9401597b6000400a804317be1f44448806903462d9c41586dd0dbe00b40458beb150e2c3c10180cb03261bf40cc408b936e2f9c061849b04aa055a016cbab006200b2036c7930221011e2bb8904808701a45ed801503461b7c0008b6710562eac018829b005a272c4e6811504da010c5ed801500022eac01689b717ce126c03486eb1056175c1c483bb05fe1b5c57180f30fd1010e02188910e4618ba021c82b175600c40168b3917d60dbc13c8a2f17562fac2ee803117b620ac0d189b715d22e0c51182550dd6010c2ee89b7009616e44f280468087075403682ff04521b5c36d83cf00860882036c5cd009b2f9c5ed8aef01161cf4129806d08fd010e0268348805b2d9c4158290802b00044158bab00d200545ef88910fa21bdc01683c517d60b2c2ef89cb139a0b2439181bd06721d92016c00110562eac00a8bdf11221bdc3e88b6700d200b436f8c7707120a6c5f581db16720dbc5c189cb139a0454391873b0c1a22cc56881d506c6246c2c2402d802a2f7c0008043175622440e58beb0596272c4e6872302f60ce416f86e507c2032c1738202802b00045d58b67105601a400a85df01c2074c5f582cb10562eac0b681c104aa2f6c1dd86c707e6141c26d401580022eac415804303a62fac233886f0596272c4e680150dbe40b401680011756074c5f582cb13962734188800103a62fac5d582cb002a01a45ed804304aa1b7c08a826d021e17742e785b900962794023410f97ce129c1dd89310db20cf404b8345083500b61888f791aea148c2a68e151c3a005c2a886970b123c9c34e8f3b0aee1a8c2078bab04923edc4158dff088e00b408781b6808f2f9c253825501160d140e682ad12fa141c04b8046802b35d4291854d00022eac0e98beb1c2a387400b85510d2e1624415886f1f1a010c5f384cf1ef23cec1248fb720ae2f6c4dc802d063640b40f1800110562eac0218be703a62fac1658bdd17b609545b3804b0b7207140bc889b11a20e2c06185bd041e1b6400a8524838b2f6c000804317ce129c025806910562eac0b681d317d60b2c5ee830b144a12cc262825510de045413681f7038a030c18781e10ae907162e78bdb17ce16e402589e501160d140e241f797b62f9c253830b0b9a0eec29089310db20e0419e866510fa025c46a819c83c73c9c2bb85531272103c48286a71f323ebc4578329006a22ac2508a091e863cbc0818e8e83c3081c0b041c5838a18840e6410f97ce133c7c686a720162fac7bc8f2f01663d0c087809e83b72eac40d89270521072e034812317b9055e28f87d881c326dc2c5829480f32fac26c8793144d013e2eb84d90749010e4db87dc8003013c000882d0dba01e45f580430bc607645ef8b0f11221f442c68b6709fe1cfc0f186fd04c623845438ab08087138402780010dba1b7c63b8079095e2f9c5ed81cb04d616c40b1839f01ca09ac0b180a3124e12bc5ed85b117ce18745f5882d0c222d9c5d58009150e0b0c36d83630ba614f45288711167a038402087c907922884376804310a2055a0e5cbdf01ca1cdc24d83ef0dde030c28f40e597560cd42e9407f96ee22443e883410e7e072a03cc0010dba013c1358c43105a06ec27685d700f2178c0ec81f317be22443e88343150e2c3c2c68b670e7e13fc37e81e3156223841314079809e20b4034827f07120bfc2d88bdf17561cc200bca91060100065ed8a8117b601a400b800117d62f7c3e88891034628940ff891b05062eac03f815900760962000c01717be2f74185804f04d601a4247838903e600040724017802e01e45ee81d900d2048a03cc14317d5005e79d804f1b1635d45ed85230a3a167c2a88e51100e09f45ee826b04d2076c79389390aee07847bc890517ce3a3c21e85531482246c1248c430c8240b40348f8d0346289426786a71f323edc0ff84b3098a3ebc4578329002e0f9c18581bb08be1f3c03c85b70b5615ec12581f6802f2fac80584670d6a2eac5198e15066a37fc00b8ae11e5e146434682bd0cfe2c520fbc0990a9107865ed8069034628940ff89b71201076e01f84a5008d075652683ea83a33a3c6ba85231c3a24dc5ed842f020625143ba878f0b0505fe6ba844717b627bc18c417b82fe05ec27a41b59756)))) (q (q (ReplayFast.packedGroup 6 0x2d8c5af80548007003c415844317ce2f6c449841100062eac0718037149e246c01e8177059a07c4024811702da07545c18b7d079e018a024cbdb001e20ac816803712362f7c2d8844317ce133c7c68f791d1e35cc2918e151c3a005c2a882491bfe111c4f9897713f6040c0238f991f5e2eac2978185081e1a9c73280fd20ae3fec18a8049001e20ac2218be7099e3e347bc8e8f1ae6148c5ed8e151c3a005c2a88bdf049237fc22389f312ee27ec5d5852f0206061420786a7006e011c7cc8faf1ff60c544498411007a40b452780e302ee0b34445891b0aee025438a838b1cca0bfc07e90571e7602b40288769071a01f4805806700ca2f9c527888b12361c541c5849710121efc3fd896b0db209c40d78a2906c2076a032cfb700ca02344ea88e280cf362c7fd902d1d1e35cc2918e151c3a005c2a88bdf049237fc22389f312ee27ec5ed8f8d1e4e02cc0398fb7203a407c094857d0f4a1fec23d803880932f746c487f7009210ec0b28543060a3cc428c900b057a094202acbdb075a293c44686d31236097c1c581f110120152031c20b06d62c6453a8859032500f65ed8037001e20ac2218be71756293c445891b012a1c3c5ef88930822000c17f80e301fa0d941b78067022e0b2c0b681d51706045403181c700ea02b40288153088a0f0c01e8359097615bc060407597ba29d436d821e80cf003c5ed80950e1e0d9401b891b149e20ac2218be7099e3e347bc8e8f1ae6148c70a8e1d002e15445ef82491bfe111c4f9897713f62eac2978103030a103c35380471f32399444984110006415c7fd8075001e20ac2218be7099e3e347bc8e8f1ae6148c5ed8e151c3a005c2a88bdf049237fc22389f312ee27ec5d5852f0206061420786a7006e011c7cc8faf1ff60c5404a870f06ca293c445891b0e2a0e2c73288930822000c07190571e76014405180671056110c5f3834512362eac24b880906d225ac1d48115145223ac0e1836b04260b3c4c8894303da13ca033cfb707a622bc6c58877205a1f6c7ff88ab057a04fc2a188a711be238c03e80668147003c415844317ce133c7c68f791d1e35cc2918e151c3a005c2a88bdf049237fc22389f312ee27ec5d5852f0206061420786a7006e011c7cc8faf062a15dc82b8f3b1e4e3cbc7a18a09057a0c9c43b80a3001e20ac2218be7099e3e3401b8f791d1e35cc2918bdb1c2a387400b855117be09246ff844713e625dc4fd8103008e3e647d785771e763c9c7978f4314120af41938877175614bc0c2840f0d4e0c5404a87150b62399407e9057205a0c143ed900b1ffe405418e86b90cfe0c1c34690250252238c45380490155028e7db88ab014501d65ee8d890fee012453a843b02ca002436d854306d600c4798851913262644084902d1f021584279900b016a01d2060c521023102d64a1868c8157362c2a140a3a05a28b204acbdf0b62003c415844317ce133c7c680371ef23a3c6b9852317b6385470e80170aa209246ff844713e625dc4fd8103008e3e647d78bab0a5e061420786a71126104400182ff01c603f479d8a4f0aee246c32c839d0bf2060444586d503e2025448d8a4f10562eac4498a75056600243c3836b152e264c4a08376812b2f740568051071a24ec222809517ce3e3445783271f6e0af45048f431e5e3c9c1a28497028902560b683291ff621dc5ef882b08862f9c449841105fe2eac82b8769015a01441c6807d0a12402c35b9015204a40b41834073a05a3fec5f384cf1ef224e44828f991f5e0c54039902d17be16c47fd830520161ad41839025202a21dc19382bd14123d0c0db8f2e80e71ad47db807280fb16c40984067a0160232032cbdb17ce2eac48d8d730a46154422389f312ee133c7288198805f095405a896b09ca034a007cbab001e00bc5ed891b066a097a007c037005e2f6c449882b0b22293c007807c805f01945d5802e80cb20ac13b406381822f6a017cbdf123607645ed802f087601da017cbdf0c7a2f6c527891b17ba014405683c3000a076424080a3005e0374371403797b6224c0328bab1056104419a85e70b222f6c41580fd17560ac45f383ad149e223438785b5006e0d941f18a3f03be1d9c2ef8bdd00ce130c185823308d6165403183f6811f199c4854065811e20ac2218bdf03b2177c5ed889308220bfc0b381d7175602ac06d8be706fa07642ef8bdb07c60e3c48583af01e60e942e0847909221bfc3fd87bf1446025431b80650b91036e0968bda8157023c415844317ce14145ef81d90bbe2f6c449841105fe059c0eb837d1d1e09246b985231c2a387400b8dff088e040c7328bab17ba362c16c8067098606ac0918ab5015a165480580db01563fec165816d084d02ae7db882b08862f9c2678f8d1ef235cc2918e1d002e1544124844713e625dc4fd854d0d2e0c6c0c2840f0d4e0df48168bab20ae0c9405980ad0986019c415844317ce2eac5ed8a4f015619240dc83c304aa0d3c12f818f12660b32032c6d500c902ce5f384cf1ef23e347938f2f01663e647d788af10ee167480a88ab0d720af418389af204a28f42a140ab837a2f9c41581d90c0a0fd41a284e70a8a047405588f7126604e2055ca3712ea25ec323408f97be2f6c527863d03b2177c09e85b109c2023c33e83d9072a0e4c15f86250cc2195c19b8a37015607fc0dc843f01d6) (q (ReplayFast.packedGroup 6 0x1a9c020800317d6005c5ef801b17ce133c7c68f791d1e3c9c6ff88170a9a20ac5d582bb0aa21a5c22d8577123600a453a881300663cec351840f0d4e06443c9802b20ae07647fd8249201639942c489fb00fa3e647d783151c2a40b4028801d14aa0b9472886f7006a36244df810313de3cbc21482bd064e21dc2ce9015063a1ae433f83070d1a409433c901d021a407a028cf271d1e3e344fa8a170d6a39441838e59204a0c4c80a892f10ee3cbc02a832680833edc09684b703f20c946ba902d139e385435a8447060e27cc8128977202a27ec43b807d0eb500d6056815100b6033425c814c80671e4c5f38bdf03b204d45d585df0066206c09087d504c21884311834f03ca102c26083cb119a0eea019cbe717be076409a849b07c61e4c58880f280572f9c5ef85b11756076400284e107ce187406b891b09b600a402086ed05ca302417080770b42206c2558b35108e27a2014ca5109360d8a00dcbab04cd005e00b8bdd17d601d45d5882b00062f74056830b17d600d40428017066a133c5d5882b00a237f403180171b1614ac00180490b3e00d45f580390b122f74221802900662a047bc8e8f0056006c7db82f91ff6415c056830b14da0fa404c8060810b2f9c22189b705ee001421584e1123615cc519854f11620a2411785c280eb2eac415859102da2a1c3e88b67023e021410a871f02f6246c5d58891015a0c2c4158003000a067c19a8a330afe0a240688b0100b6098403a84fe810b2eac19a82ca80eb06bc151406197562f748058f8d123640b404689f500b60a4c14482d080370f8c00d4039905615cc01c4051800600d400b8bab10562fac0ec803908860cd41a28bdd007e00bc25385af14da25ac1f4887b012e1724294863f01a6055419e88b900b6107c512401b868a16bc5ee803f015a006c19a896b0ace04cc2e44039800a021201acbab002e2f745f5882b1236018401a8335002d00d62678f8d00062a042bb8f3b1d1e3c9c6c5852b0a9a01242cf85510d2e116c3518beb17ba00d47bc840f0d4e3fec0288fb7064a00e482b8017205a246c5d586412016097c6ba8e650b1227ec03e8f991f5e22bc2ce88ab057a10a47978e15001d01865f38b6b088626dc17b80a3148e00142708adb04e206b42b980b70e6e02442814051802e0cd40018bdd015a033425c89e3003627d41f184cf1f1a2a042bb8f3b1d1e3c9c6c5852b0a9a01242cf85510d2e116c3518beb006a3de420786a70072415c8168ffb1756402c415896b09b620c473285891ca227ec72c807d1cda3e644978faf1e5e0c5403a40499b1614ac70a8e1c8073000c5f58bdd150200d47bc8017205a246c2bb8f271ff62eac79d8d8b0a5602b4185864120163a3c00283e70c3a067c19a88711c2a136c0738fb701ca097c70e8e51049e0a246ba859f05723964403843d00b601842c189fb0d4627d4024817100fa103c0928f2f03ee37f421480f101a900d65d5882b088626dc5238005033e0b6a00bcbeb006a2f7c00b8bab10562f9c176800509c2066c2d880310ddd005e2678f8d1d1e362c2958dff054e15445ef8249175620ac03189f312ee27ec0018a811ca205c45f581d9026a028c7bc80471f323ebc79d8a130a9a1a5c18d8185006a2a1c5b3817b0aee2904353816d14ca3edc457832900a239944f7811717060dbc82b8bdd015a19048058053205a167445582bd027e19e473c8e7b10aa0db400b817d1c2a2baa00bc91b002e082a01acbdf0006076409a8beb00723a3c6c5852b1bfe0a9c2a88003006a394440389fb05f22f7c1248e59175620ac031817117ba00fc2d881d9026a3fec540830b20162fac7c684cf094e0d140518f7900a2415c04580a917b9022e7db802f012a1e4c5ef901d13ea1b1414982450a2a022a04ad02d011900e60518be6806b2f7c00181d9026a2fac05580031ca2133c7478d8b0a5615346ff82a70aa21a5c793845b15023cec2bb86a317be3fec1248f8d00c627cc4bb89fb1272290435381711e5e10a40f1831512362f7c0ec8beb1f1a025415e832700062fac5ef81d912360254028905717ba00d40018beb17be076448d809500a2415c5d5900b105600e48168fb70b4500d60cf8fb7115640b401a40ab81462f9a054c039033d028e001891b175620ac22189b7148e0bdc2698a3480732f7c2d881d9026a2f74056830b09360f8c24184910036197415a859314ca00e4013838b01fe05bc11388f880a32f7c5ee83d90126014204acbab1056110c4db8a4700ee28d203ecf271e7615dc4dd40758d6a10a40e54073839e146415e406790ee3ffc81687da80cb078449740639b1638544df405588520af2028cbdd06160142020cbdf03b22954020405397460752028cbe707ce2f745ef81d90b6204d430e84db09c602a419f84a314aa091414980f9011501263718480807b385401240179632064a007c5231c3a005c2c1815b00a5000e5ed800f175620ac2f3859100922f6c415800317d62eac007833509b2224c20882ff01fa175c32281bb015a15ac0d9803d149e0b6a024c2b317b900f6322810f04ed003e5ef81d900062fac01b800317d62f6c5278bdf03b2224c415841105fe246c00780c904be243421d8be704aa07fc5ee8533015a19a201bcbb103a5003e2d881d90609000e5ed8893001e2eac41584110886000c19a8a6d02de) (ReplayFast.packedGroup 6 0x4d4084867f0d1a129c1a283a1010e020c130401786162754108883080232f7c027800a801f2eac0078891001606ec415800300222f9c00b85af094e0d1437b8be709b2175c2b98335008a25ac0b48412802f003c00b801b14ea039200dc01117ce005c415800f11221bdc00d90571f6e3fec2678f8d1ef2000c54085771e763a3c7938d8b0a561534024859f0aa21a5c22d86a3081e1a9c192891b17ba1904152833501ca15a470a825f14da29cc6ba8b5f0b06056c095897713f601f47cc8faf115e019c45582bd0852040c797401b80062f74056800f00160014049838701ca09a40e240178016003c41588910c5e137c18285ad0fe21fbc001801117ce126c1f18793002e13640dd86450bae0cd401886f712d62a8c0ee8045048608dc0028593095a02ec12587f514da10cc3fc80af0035004600884af001606ec4158485088500464db80b6801f002c5ef81d9006e002c4158003001e00442eb81bb002e00bc5ee801d17ce129c5ef804b03b2244c02080e10dda0b9437b82428023003c5f38bdf03b2002c2eb882b0006004400e802b0db6244c4938041007200fc1b78a750586013201fc017003a2f9c5ef81d90bae00e4004802914ea1bb425b8287077500465ef81d90016074c0029057001e2f9c2678f791e4e000c5ef81d9026a37fc40b824900163fec3228e8f1f1a362c54082a71e7639442a88577087a201c72c86a313f6103c03e86a71f323ebc18a80111f6e018c457817110ee3cbc21482bd11563ffc81687da805f2f9c1a284a717be076409a830b007e00bc3c9821104c1013654b8ac9159604bc1b24041924e095440d403997be076409a801709b206ec32283570baa029425687910d8e017c506401d809e2f7a00bc4d90c8a0d442ad807a80230f8c532400f97be076400581d310560014221400b9756002a006c17d0029002e008800f17ce003400b800b17d6000c01c81010fe21fbc41583350db61cc45368b6316be0fa453a800912360f3c04d836b12921dac00dc9290471004600688911056000c00b800f0dee002c1bd85df02021fc426f8beb04f200445f383450bbe129c1f186630cba04140a2401194ea0392007c00d002e04043f887ef00162fac0448805000a0c24067400d97560074006800b002e2fac53a891b002220ac00b86db003a246c53a800d00a62fac004801b150e2d9c0058003000a0b2c1b7800f079e07e41b1836b09fa25244a786df03d22ac2008c04100360042020c363025a24fc00a836a803b0034415800300362f9c5b38beb150e05ec1f280348037006c00b400d9d1e37fc40b800b0006394415c882b002e00345d582bb100e27ec36d8fb717be076409a8ffb05f2402c5f58f8d003600ac5f38f7920ae133c816801d17ce0d14253804b0b720dec2e083b3032e0cb200ec009025a29d41b1891b1aea12dc52189cf1c2a023422381b6801b0034008801b002d0046001882b0016003c5ef8be7068a03144cb83e30706076409a801717d629d448d836b0b96095c574806902fa13942ee86f30099003e5ef8be7068a03141f1849d03b216e402589e50cc6197400787f9043221cc1c586210b5205e4376400f92760f6c156400d8016000c5ef81d9002e006c077400b802e0074028804117ce0034001801d00160f8c5f58a870936030c28f8bab066a00c439784e112fd003600e800b17d6005c40e8bb1000a040416587ef0229002e00e801700a22eac0208be7099e3e347bc80550aee3cec7478f27003a224441580171c2a002c02b8003033e36242958e1d0b3e068434b845b0d46103c3538ffb100e27ec03e8f991f5e0c54732803b0ae61b6c24d83e30f2620745f58009205a402c152833500620acc53a891b12d609e46ba859706ce15bc4e7824f0d6a003c48d8a750322032c6ba8e650aee3cec267902d1e4e3a3c0068077026e37f472881d1145605fc79781730d1a26bc2e2868b05fa0abc1938a150021003e82b829103822d7c21485011e5e23c42e2800e80af007400b80510cba198c0208be707c620ac5d8801d0e62005c36d84bd000a2fac02a8009054a120c19a8a75123629b42cb819116be1584280808111e223d4102836b062204dc125876b02c217bc1318841107e2bc440c861680ab000c00b804117ce007402a801d002e2ec408087f10fde137c0208be71056000c25e856500a22f9c28285df07c612d41c786630cba1e4c08287f9128e025c1e385d90466225439e805701e5015602a8a7501c9015628283e3121607ac0ba405194ea0392020c4af002d00ce05c818300fd00760198b6710562fac5438bab0006005c5ef86db00362f9c0bd84cf1ef20f9402984671d1e3c9c6ff88170a9a0aec2a8869708b60764124900b1f1a04d401590570596045c1b78e650b1227345c189fb0aa6385420786a7006a01f453a891b00520f3c7cc879306d640b47d7806902fa1b7c6ba8015022a111c13681031e5e10a415e809f064e3edc194859d0362120c18e867f0d1a010400e8a5502d61b5c063854280832f9c15a826105e2025c085403597be16c40ec813517ce177c052812104c20fdc26d84c10962188431181be80673a3c7938dff102e1534415801717560aec2a8869708b61b6c5ef824920162fac0018f8d1ff6006c5f38f79099e00ac82b80090aee29d448d8029102600cc79d86a3081e))) (q (q (ReplayFast.packedGroup 6 0xdc01c8fb7205a005c00c801f0042118c0a7819d0d4e01a46fe8325003a1ad44bb802713f60b040128541204a2544457875f008e0044019401797d6175c0dd8017022100f61e080f680770fbc40f40119046004201ccbeb0bae0fb4243848907e207cc13c403787ce2f9a002c82b1756164444886f71236000c5378023054a2f744e18005006e23ec07a80ad14da05645af85730a5a1cc452180390906123407b89d70ade2c6c27b8069153a14041b581ef127a0bbc3e588410e4e004a01cc00314de20ac5d58037000a270c2c880f517ba246c0ac819f17cd00de0018beb17ce06ec2eb8a6f13862084036801790562eac44886f7000629bc5ee89c312360b4400b400580062eac53789c3123628cc0028bdd033e2f9a01acbdd087210d421b83d50f461c1a019ce8f00790036153877b001900be5a7802d011d003e494845508dd002e33384e117ba03340ec8163093e0e9400580a7080a09ac00785dd0c2a20ca016c4df0c5d00563d1801480532f7c0c38c7509d5009e82b8688804b415c20e402389c2072200ec3010a75006e24d83e300d9005e5ee815100b6052a00acbdd015a0ba4083400f97ba12e40a4400d83ce24da000c00d002e0004333882b0ce2000c5b380b1150e2fac027400d802e00040018667105619c45b380b1150e2fac2eb84e70ae6171c00689c916aa19245578512801b2f7c41585910ac5000600181430002000c5f584ed10560c7a000c00f002e03b400d800f00022f7400b800311f613dc00680148037003c00b8beb00621cca00aca7b0761003e0008bdd00062f7c44887d10506003c5bb8059056229ec00d870d03f623ec22e85790736231400a8ab90761006e001805917be22443e882830d7e008a007c00f0286000a007c01717ce0f8c00b8be717be030c5f5849b005a055a000c017003a006c000800310561ed45f5804e800313840018025003a000400781d911f60f0448d8a6f00de2602012c00f003a1ccc5f5400f803a005c001838f001e000447d8a6f076213da007c017072e007413d8beb0bae06ec31d80e9001d007600d801d17be1f444488283000620ac3da88fd00472fac00189b10fa22ddc06c8042803b006c001801d03f6008a00ecbdf0fa22244141801d0035008e5ef87d111220a0c4138b0f006500763e88b7717d618ec47e80428037005c0cf8be6800305f4000401780062eac48d82d6802729bc48d81a480231e64137815f0721003e185863b037607642eb858f0dc6028405381a7031606a2005c5a70b9e1682001c00b09b2002c2eb80170c8a003c0dd8aaf105600444488bab0dee000c48d801b00262eac4db80b680372f9c19a88710ae62f9c2d081470a1e14342ed40178016136400b8be7105600444488bab0dee003c277800b037619142eb8003155e03a40118bdd003602b45b387d10186009c0f5887d052606cc012401b801619140dd800f0ba2175c3d180e9002e20ac008889117561bdc277800317ba0cec00d8d8b0a56000c00980490b3e154400585d7001e1e8c0dd864501d22f740b584691ff6037c0ca801717ce133c7bc800520ae2eac7db900d1d1e3e3412a8431144a016c41882db205a394470a88071cb227ec00e8a4f1ae9006e00d802903d621f2014cbdd002e2f9c415801111222eac2c8800f001606ec2eb8003007615942b5806c804f2f740748891153615ac012c37d04c22c141df40238026004453a80e4803b362c74780fb0b060194046401b97ba02b45f38071004e049c3c98453013212a42a4401780262eac4db80b68027002c26c8011002607d40da40138016004c2eb80310b31004e00584d9001e002c3228aaf18aa19745d88003002e2f9c24d83e30bae004c00881bb0ba21e4c08084df0236051c287850d05ea073200bc00b09b2003c0058645155e000c03584af002d00465d5801080270c340ee4011801e002c41580030022006c5ef800b003a004c48d814080272f9c1f38012803b2f7c00d800b003a2f9c0128255002719145ee87cf015a0c2c0ec81bb0bae10b4011852110ae14cc1da8247002604ec211809c804b006c0018a81003a2f9c2678f8d0aee3cec7478dff102e362c153855117be092403189f312ee27ec2a6869706361a8c7bc840f0d4e415c48d8bdd1f6e003c12f8d75205a2f9c2678f790c82385401280471ca23e645708faf1e6201ca00ec9b71405006e007800b1056000c32284d9002201ac557801797ba0c2c1a9401194ea175c26c87a30c8a2f7c0ec81bb095e2f9c014881300f21e4c17286f7028d003e5d5800f150e20ac5b380030022006c2578be702f6030c08087ef09be22443e880170506002c2eb811514ea00a426c85710a3d006e007801100ea2f7200bc00f0022002c5d581d9105604043f787f1002e0ccc25e820d0485005e08a82ca8023002c0088bdf03b2074a008cbab1056004436d800f000a045c5c18a8706de002c0298017001e002c5d58005059620ac17682550c8a000c01a401794ea246c1e78464802300445d5882b001e00141768be7099e002c16582551ef2399482b8fb71bfe205c5ef8249037619142eb80031d1e3e345ee8d8b1502018c18580ad0f9e0a9c08187f51ca2154429a880713de27ec0c28047081e3e643538faf115e0ca400b86791e622f9c2678f7917be07648168429057a22ac2a3889f0d06) (ReplayFast.packedGroup 4 0xac444888fb17ba068c018882b033e2dac03483cd017a004c551802880132f7c005899e800f2eac52e4005800600044cf8beb0bae136400a4001800600044158022800300140008bdf17ce000c53788fb03b216c448d800905f62eac4e1882b00ba0f7c0c4857105a6173c2ee815d1486264c0158a6d01ea15843958929000e0f8c05f400997ce00045ef891b03b204d42d88005000623ec5378bdd1756270c415896b104228cc2b8815d132e020c2c9400597d613645f58003138629bc2eb800117be07642d885708003000c41580230002000c4e18bab154a00142ef8001112220ac5d5802d000600345c38a7113862f9c2b8890b005e16b42c887310912198c1b282ff0e5624a408287f8800b00044158bab0db6000c006800113862eac2968a43054a246c02e88fb14e22f9c4108009170e20ac280823116be00143e9803b0e56003c2c3400d97d606ec4158bab11221bdc000800313862f9c01685d7008a006c4c1400593860a942cb83b905b90006540891b000629bc415802317ba270c5d58be70b22001400088fb015a00ec07a81590ae6121c23e8489007900060028f791e7615dc00181131aea2eac07d86a3081e3a3c41588910dee362c2958bdd0c8200342a88a6f1386246c1688be7104200040118ffb17d6403423485d7006a)) (q (ReplayFast.packedGroup 1 0x2f945ed8113000500065f2800117c1000e5f18be500062f82000c001095e000c00089ad000a001c00180010012000c5378001135a240433380050016) (ReplayFast.packedGroup 0 0xbe30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000004040000400000000000820008000000490000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000004040000400000000000820008000000490000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000004040000400000000000820008000000490000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 58, 87, 101, 107, 154, 174, 182, 205, 207, 219, 234, 243] 0x804000800a000004040000400000000000820008000000490000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

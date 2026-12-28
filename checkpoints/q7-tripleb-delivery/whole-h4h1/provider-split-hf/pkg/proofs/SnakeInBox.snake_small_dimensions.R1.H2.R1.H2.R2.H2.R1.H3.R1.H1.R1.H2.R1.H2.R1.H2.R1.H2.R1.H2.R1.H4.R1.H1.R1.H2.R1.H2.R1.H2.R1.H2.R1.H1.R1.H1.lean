import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13c8c8)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x172ede2a0)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x148e8a512)) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x13a66d280)) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x18c7112ae)) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14a8e4)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762744d81b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x19e324638c3) (leaf 0x11be3026e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 35 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 55 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 39 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 62 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x133e6027c)) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e6f52a6)) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec558a3) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x14785e)) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x2023f44087d)) (.fork (leaf 0x1a631461883) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x141e7c4f6)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45b899) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x168eca29a)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb5d64234)) (.fork (leaf 0x1d6334658c3) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 58 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 52 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12f65727a)) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1776e75cc)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x14ce92522)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13de74282)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e434859) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x2bf)) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1626bd578)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1b232462889) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 36 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 56 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 44 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(start h 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 50 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13766727e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x185703604)) (leaf 0x5a034)) (.fork (leaf 0x1622b454831) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1576a7290)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ca334628c3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x145683504)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x16ced229c)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb9d6c236)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x13b846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 38 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 60 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 47 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 42 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 53 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12d653278)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3284d) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1518f2)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x149e8c516)) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x1822f45a8ad) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13b66f4dc)) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2b7)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x14b8e6)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744d81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1ce33c638c3) (leaf 0x11de34270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 35 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 43 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(start h 3 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x134e6227c)) (leaf 0x1e635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x181efc2a8)) (leaf 0x87)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1546a128e)) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c634c61883) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x142e7e4fa)) (leaf 0x1d639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x14e86c)) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629451883) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb7d68236)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x125643484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 46 7 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13165b27a)) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39833) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17aeee2a4)) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62b4558a3) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1468dc)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a626c49883) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x142854)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x123816))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1656c3298)) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11a804)) (.fork (leaf 0x19e334658c3) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 57 7 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 51 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13866927e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x188f0a2ac)) (leaf 0x6d05a)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15a6ad292)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x146685508)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19626c45883) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x16fed829e)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xbcd722e2)) (.fork (leaf 0x1de37c688cf) (leaf 0x12964b276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 44 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 48 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 54 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 103 [104, 111, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12c651278)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x173ee02a0)) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14968b514)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5689d) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x13ae6e4da)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x2b3)) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b837) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x15e6b5294)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d88b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x138840))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 35 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 55 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 43 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 39 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(start h 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13466127c)) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1548f8)) (leaf 0x85)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15369f28e)) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744c895) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a632c61883) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14267d4f8)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45a8a9) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1696cb29a)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e891) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb6d66234)) (.fork (leaf 0x1d633c658c3) (leaf 0x124e42274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 59 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 46 5 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13065927a)) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1528f4)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14d693524)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a22c448889) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13ee76282)) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14c8e8)) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1d234464889) (leaf 0x1398c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x137e6827e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1568fc)) (leaf 0x5d03a)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x149862)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644a889) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa334648c5) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x145e84506)) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623445883) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14f8ee)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xbbd702de)) (.fork (leaf 0x3b06e0d019a3286208c) (leaf 0x128649276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13d84a)) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x176ee65ca)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a452889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14c69128a)) (leaf 0x1ea39471865)) (.fork (leaf 0x16224447889) (leaf 0x12681c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13be704de)) (leaf 0x1c23646b899)) (.fork (leaf 0xee19c2b837) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x2bb)) (leaf 0x12620c09803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x161ebc296)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x129822))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ce35c678c7) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 56 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 44 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(start h 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 50 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x13f84e)) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439855) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x184f022aa)) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1488e0)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x19a324628c3) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x144e82286)) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f22e45a899) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x16bed029c)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8d6a236)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x126645274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 60 6 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 53 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13365f27c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1538f6)) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62ec568ab) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x15069928c)) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8b1) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14167b284)) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x14d86a)) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb4d62234)) (.fork (leaf 0x19e3346588b) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x140850)) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc33837) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1578fe)) (leaf 0x79072)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15b6af292)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1a233c668cb)) (.fork (leaf 0x1aa33462845) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1448d8)) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x150870)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xbdd742e6)) (.fork (leaf 0x1de33c6588f) (leaf 0x12a64d276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 48 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 103 [101, 119, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12be50278)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1736df2a0)) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14968b288)) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x13ae6e280)) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33857) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x18ff1862e)) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15deb4294)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d893) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x11c63126e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 35 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 55 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 39 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 63 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 49 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x133e604be)) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x154878)) (leaf 0x5)) (.fork (leaf 0x1d62ec5588b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1478de)) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744c895) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c631461883) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14267d284)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc4c839) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x168eca592)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb6565234)) (.fork (leaf 0x1d63346588b) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 59 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 52 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12fe5827a)) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x152874)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14d69328a)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13e675282)) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0x63e)) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a899) (leaf 0x132834)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14c868)) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ba2744d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb255d2b8)) (.fork (leaf 0x1d232462889) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 44 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(finish h)⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1376674cc)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x15687c)) (leaf 0x5b036)) (.fork (leaf 0x1622b448831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x157ea8290)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca354628c3) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x145e84286)) (leaf 0x1d6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14f86e)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xba56d236)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x13b8c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 38 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 47 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12de54278)) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x176ee62a2)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622a452889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1458da)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12223c46889) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2d45689d) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13be70280)) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2b9)) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1616bb296)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1ce35c638c3) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 35 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(start h 4 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 50 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x134e624c2)) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1d439865) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1558fa)) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x148860)) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2744a815) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1438d6)) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x124898))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d454839) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14e8ec)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xb8569236)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x125e44274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x13e84c)) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x153876)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14fe9828c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc33863)) (.fork (leaf 0x2023045f8b9) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1428d4)) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45b899) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x165ec4298)) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a824))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4561234)) (.fork (leaf 0x1d633c668cb) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 51 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1386694d0)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33857) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15787e)) (leaf 0x72064)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15aeae292)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca354668c5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x144858)) (leaf 0x1d639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1706d929e)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2b452825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xbd5732e4)) (.fork (leaf 0x1de3446788f) (leaf 0x129e4c276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 48 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 54 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 103 [104, 119, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12ce52278)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x151872)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x149e8c288)) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13b66f280)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2b5)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15eeb6294)) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d895) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ae33c638c3) (leaf 0x1388c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 35 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 43 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(start h 2 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1346614c0)) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1816fb2a8)) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x153ea028e)) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1da3345688d)) (.fork (leaf 0x1c632c61883) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x142e7e284)) (leaf 0x2023846c8d1)) (.fork (leaf 0x18624c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822e45a899) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1696cb594)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227448821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b806)) (.fork (leaf 0x1d633c6588b) (leaf 0x125643274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 59 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 46 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 41 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x130e5a27a)) (leaf 0x1c234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a6ed2a4)) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762b4558a3) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14685c)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625449883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13f677282)) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1722dc5a839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x164ec2298)) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb355f2bc)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x12163b272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 57 6 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(inc h 51 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x137e684ce)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1887092ac)) (leaf 0x6a054)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1498e2)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x128820))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca334648c5) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x146685286)) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x16f6d729e)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12c828))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xbc5712e0)) (.fork (leaf 0x1de344678c7) (leaf 0x128e4a276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 54 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 103 [104, 99, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13d8ca)) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1776e72a2)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x14ce9228a)) (leaf 0x1ea39462865)) (.fork (leaf 0x16224446889) (leaf 0x12689c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2d45683d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x141852)) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x2bd)) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1626bd296)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb155b2b4)) (.fork (leaf 0x1a232462889) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 56 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 44 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 50 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x1857032aa)) (leaf 0x5702e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x156ea6290)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1aa334628c3) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x145683286)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19226444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722d44c839) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x16c6d129c)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb956b236)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x126e46274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 47 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13365f4bc)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x17def42a6)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x150e9a28c)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x2023045e8b9) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x141e7c284)) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc54839) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1686c929a)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb5563234)) (.fork (leaf 0x19e3346584b) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 58 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 52 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1408d0)) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc39867) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x18bf102ae)) (leaf 0x2102202402803004)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14a864)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ca33462845) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x148e8a288)) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822f45d8b5) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1508f0)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11d80a)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x13c848))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 62 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x244c11a891495d30fac2de83e895cf113c2a44a2d924628b449249d993ae27641934ae589860f6c18e84b095b710a456d4ae38a161522569cad30a552b861ed84c31556134c56f49cd939a284256fc4b1063a14d256ec25b0a712b6e2138a1095b3038c2974ad7830214e256ac40d081e1522569c2d70b560b52568c1850a7127564ea8a10959f07342c281ce959b10042de83fe95970eec2778492959314d418e837893f727ec29b4ac783b2162c0ed4ac587b612c2561c52d070a0c7455d4ac1844614f255fc3d9157b0ebc1f54abb8a5a0a1c26183289573285455183c3080d2ade02682ad0a6d264e29d81c903a2264c0f18a12956b14bc061820d14ad2ace06181d2956314f427984e0955f286c178831905d52ab60b9816f14252aae06e852e95530d945514aa787120e342a44aa58902120c5084aa38822102c50a4aa1850a10441f74a9f836e08a254ec245043d2a6e2238a9a93f727ec21a8a9b8892285254cc093012a284a54bc41d084228424fdc537086227ec21a4a9584660cd2549c94312a5296e52d87de9523296c3ee4a8f94b61f6a546ca5b0fb12a2e52d87d69447288c3814a8994461c02543ca230dfd2a1651186fc9507288c37d4a3b94761bd2540ca3b0de529fe51d86f094fb28ec3774a7b94761bb251fca3f0db129e651f86d694ef28fc36a4a75947e1b4a539ca3f0da129c652986c894df29043394a6d948219c2535ca410cdd29a6520866c94cf292c3284a47948e1902532ca470c7d287e50f8632947b287c31849b78c4626dc51e861494c726dc3084a6189e60aa419f4a5f80ae06b40434a5d8a72069c0c04a5b8fa628743ea4a598db60bec36e4a5781b214ba51cc08712d60232519c485090e284251ac6490c96290e1558530947f1b3450d86ce94771ba43758a37818a14ba511c6f714461be2522c2c10a69294635c86b70d1a15d43474a5581061a8a529ca530d661a8c5248a53149a29043598a550cc619cc3428a531482292c3598a550d6a1a6c34e868d0d1e1a043388a510cc1292633b85730cf1295635186590ad2196a529ca5314aa290433a8a4d0cce292432b8a470c8e291451b8a3b147e290c51a8a3312a2253c2eb4a339466179251aca350be5290e52185fc947f28fc3054a3b9476186a51bca370c552916522863894ab29045268a4b148e287c344868b0cee19e433986630cca196432986410c66295451e8a390c26185430786031372180252ac623010a1872529ca41149a292c34f86a10d1a1a3c52786850ce61994528c6510c92158c3254a4f8d1e1a3433b856f0cf126de4db85ff142e18024dbca390c0529063348a210cd529365258a490ca9292e5258a4d148228f451c86250c4e187c30986150c1e180c4db8600949b287c31a4a4b948e190a524ca49143e291431b4a49948e191250fc62d143e18ba523c63b143218f2522ca37148218a251bca3b146e186251dca3f1476182251fca43147e17ea521ca43148a253c4a685d4948b28cc2f14a43946a17c2520ca37147a185a51bca3b146e181a51dca3f147617e251fca3f148225344a585d2948328cc2f04a3f946a17ba51eca371472181251bca3b146e17da51dca3b147a252c4a485d0947b28cc2ef4a3b946a17b251cca370bea28e451d8947128a173251dca330bb528e651a85e8946f28dc51c8949128e173a51cca330bb928de2f58a358a4e179a519c5230bb128c600485a3001528be00485a1001528b6004859f001528ae004859d001528a600485950015289e0048581001528960028559000d288e0028557000d28860028555000d287e0028553000d287600085510005286e000854f00052866000854d0005285e000854b0005285629485250a89284e29385230a85284629285290a81283e29185270a7d283600585210011282e28e800a941314640054a078a2e002a502c4d70015280e26a800a9403119c00549ff87aa001a4fec3d3000d27ee1e8800693f30f3c00349f78752000a4fac3a7000527ce1d2800293e30e8c00149ef8742000a4f6c39f001527ae1ce800a93d30e6c00549e7862a001a4f2c313000d278e188800693c30c3c00349df861a001a4eec30b000d276e184800693b30c1c00349d7860a001a4eac2e90005274e15b800693a30ad400349cf8566001a4e6c2990005272e14b800293930a5400349c78526001a4e2c291000d270e147800693830a3400349bf8516001a4dec279000526ee13b8002937309d400149b784e6000a4dac00704e200124d9c00704de00124d8c00704da00124d7c00704d600124d6c00304d200024d5c00304ce00024d4c00304ca00024d3c00304c600024d2c00304c200024d1c00304be00024d0c2510011267e0d98008933b04cc002499b826200124ccc12f0009265e0968004932b03340024993819600124c8c0c90009263e0638004931b02e4000498b816e00024c4c0b50001261e0328004930b018c002498380c200124c0c05f000925fe02e800492fb016c002497b808a00024bcc043000125de020800092eb00fc0024973807a00124b8c03b000925be01c800492db00dc002496b806a00124b4c0210001259e00f800092cb00740004963803600024b0c0190001257e0028017000d25760028015000d256e0028013000d25660028011000d255e000800f00052556000800d0005) (q (ReplayFast.packedGroup 6 0x5ac2b38164982714c419e85a906753046111853c96132c240474acf959e14ea607c37b0a69303610f853c9817089c29e4c09869614ca603c3470a65301619c853098070cdc2984c01869214ca5ffc32f0a592ff60aa853697f728741d54bf9944a0f5a5fbc18b0a712fd60c4853897e7061c29c4bf185ae14aa5f7c2d50a552fb616c852a97d70ddc29a4be986ea14d25f3ca2105712f9621b853697c710cc29b4be1943a045a5efc4350a6d2f760e4853a97b7055c29b4bd982b214da5ebc15d0a6d2f560ad853697a701fc2954a17942e008a5e8c0df0a5d2f3e5128134979b074429d4bcb839614ea5e4c1cf0a7528ae5158216978f036c2974bc594360baa5e1c1030a652f0624a853a977f0cb42964bbd865214b25ddc4970a752ee6517851a976f139429e4bb59462147a5d9c4df0a792ec61bc8534975f0cd42984bad892214ea5d5c4e30a792ea6270853c974f088429e4ba394320a6a5d2c3730a692dce518825c949307a40f68546972b0a242964a7794ee2e5436086b90d6e29245ca86c114a21adc35c86c305c21a8c353869316e619dc52286789493026c2954a4780e214e25cacb95148e1a8c5248ba5172a2e8c5b986950cf629a45ad8a3514ca28f45b78a630c1a156c3074ba5972a14ac347869317462dca524c68d0d2629245b94ba38cee01ac33c49618a6a0e144b04ba18a7a143c59f4b9f849a030c59b4b9d80ea01cc5074ad1833a2b425cdc10d005e021a565cacb0a752e664ba8a1296df2dbc3104a47948e1aaa575caeb12312e5e5758916972b291c3564a35946a19325adcb5b0cb92e4e2998057021a2d825c8c531054e2e3e298835306712e3629b819d077610e25c5c77f06ae1e025c4c53106a20bd419e4b8790f6112c43e4b85944a284a5c1c7b914961eda5c0c78d0f1e1dfc3c087730afe1daa5bfc83d082620fa5bec539030215b40c54b7b825207724c4c0c303b5262e4c5898914ad25fe299810516c2076c4bf8b2a96f312fc5a74b77854e11745abcaa316ae28525bac0e10a5d29c605f852e94ab13b42748548949f061c2c68180953b2a7429e4a4187c60a041f54a4d86320c7c5084a4b822a14ba529c3210646284259bc213166d29b650b827a94df0f6c25e83f2947f14c419e85b3067128ee17983349447022c2b38090936f05c40b6854696e32dc44db8a23147629e43738a3f14de29b45298a4b149a290436486b70d9619dc5278a550cf219dc35c86b70c92192c03b82c70a552956328866514aa19dc35b80810cb1295633986610ce21a1c34d8a550d5d29b6536868114e2294434b4a6f94e22944537869b0d62294c36549b796ca1c425b8c7130e45287e5b2870e94f329e450f8a470d622dc4537869c943f1b1c52386ab0d461b1435c85770d6d291e5b886990d2e293c5b9ca6b0cf92dc65358a6d0d0529ae5358b7116e6291c50f8b6f136d2dce51a864e96e32d6c32f4b6f8c3a2cb430f4a278f8a289c3e34b6d8ffe28944004b6b901a0f7c4074b69914606c44504b3d91d213144754aeb95d62454598891295d714ec5758915167a244a575caeb0a79299e4998a2f12692d9e49d8a31127929be536868714de2d6c526866294db29b45b38a3514cd2d9e5ad8660946b1924298864b146a2adc2954b658e0a14d4192870696c71fcc09587f096c304042994b5f8a6213c45aec2f906692d6e32c80590cb52d6635b86b905ce0b8c50a498f8a5e03644c780dc96af0ed41f94b5586a60d445514b53943a04e408c811696a314c417c853109e20e3c19d4b4f896a16fc2574b4d867614c25a5c2f906752d261ed84bd09652d1e59783fe968b2d041b38ad4968710bc29b4b4186d20db45514b3f8a7a137c2e184e4967b08c4598853a9677089429e4b398a7a143423c84de932f058c4cb8166966f04a40e94b3588e211cc5084b33865614b2598c5010a612cbe1f283e714212cb6019852e9657078c0f28a12965310c429b4b27892614ea592c2350242123c0e54965824a078c58ec1dd0af2075a4b7c29f05ad258629a831706e9258e4b180250a5614b429a838505760c741ba496392c625844b78b1d12ca023a575c913122a2bac27a853696470e141ba4b2187c212142574b1f86c2152258ec1a70a712c6e56d84de963311f423d8a10962f2a8c1f64b158e761d22589c1b7160127be4f789f307d52aae0d3853895c714145714ad98a5e2b642bc8aaa95f32b541f649d98a6614b44ec8af906952c4647e8a2b11fd2c3e0de8226961b21ec0ba887c961728541da8438961315940454b03830214e257bc85710cd28a64558a2911592c1648f8b0492cf060429c4ae18382087a583c34d0a6525c60de822092cb258c4b08965004a25c44b78567160e14b42958ae112ce25c44b2896f004a258c4b08567160e2bdc58181f715552bde295852d0a6a0aec1c2837695c32b8457b853492cf258c4b38567030214e2583c52f0a5a14ac04581150a6a0e145644a2d945a24a2582ca2d124d2bc6578853696070e6429a4b01845e089a4eac9f713a92bf6296838515f92bee0908afa95ff0ff41fd83ec95fb0c744ee4afb877e14ea4eec52d065627741944af993c6277c1934af7870a0aec1cc831d06f927664ec852c95eb08bc1114af3830614e2578c1590b0a056a577ca1515460f641d683ee95db234c0f388d495d7) (ReplayFast.packedGroup 6 0x2d32678c20d040533be298835105ee2d32676c52d050e130c52689dc93f30fb44fc83ea93bf2ebc4ef8c0499d72cac5634b7d83462df2655caa3195628524cac1d303b604944ca8a1299d32a8c50a83b707e532c665883f299cf09141144ce5840a151a518c5091461338e46588d699c31cd4079873699bf02ec0f28ac699bb1dfc1af878094d31c946134b5b8a620d4c1538c0294a3217c437887e980714c460185b118092a265448a5116b52f4e4bb8bfc972b2e541438bd296cf2d9c5ca8a6899b71cd4198873699b314dc025817315e1335e43d817910f933560eb858903b5334e02b808699a313642574ccf849e090c5d54ccd8eaa1d72665c485198533263bf83630f0128c62688a30998f130c2574cc5824e074a661c3af17f5330610a852e997f050c09f8a0e997b100c2dd8404997700a45e34cb98fc22bec3f14cb7912e316c44c4cb58fc20ef43f14ca183c23282659c3bb093132b61a78cac9963169c1f84c098a660d446044a6f877629ba657c6b90d6e02a40578a1293c327845a64cad86aa1522655c3b707dd270e5de89c3177d32a652684ae994f06a45be4ca5879a133c2044ca391e6085447a4ca183be151a64fc3531429327629c8bf30b1e2bca64dc75d0ee5326626183ec992f130c64ac3ed0b720fba4ebc9d71825324e1a982af1801324614e8ba293930a141f689c916652c2e25e89c587760fac4e283f293f714dc4fd8a9b054e2c2a647c537077613fc5944c8d850e131c1f54c8b8a56116c143852b05520e2c5f84c898a6609340618b929663140c598853693a32ebc4e88b4c990f01b40378a0e990b01b40378c5e990703e407b8c5898130c046044bb589a22ed2640c537023a05bc5eb4c5595460d7462a4c7f816602c42a34c7d84fe29b263dc1a700d2063263cc31b062e284263bc1bb0372283a63ac489038e14f2639c53b17762f041db82f7142927f65e089fd164d31c6235846d142131be1d88bfa98db0e04635c31d06f92c1e58385b5180131a607380ed1559319e24d849d14293196521852a98c70c7425f84b896272c4c29e4c6181f203dc5074be182362f8262fc1c50386283a62ec31d09862d3a598cb31046a14ea5bcc31d16f1316e0cf845d0a6d31660a28147141d315e23a84771421315656a83591545314e23a8c51878e2fea575c883110a2c34437885910bd299e0f0823b03b92cf642e887094d721744364c21908221425b5cb6b105d309640e882e96db20744194a27944e2db2614c7850f312dbe5b7876e951b1d643b74a8b8eb21dd2539ca730e912a1e38c872e96cb2d943944c278e321ca25b5cb6b184e2a1c54587e896d72dac40f4c27984e2a3461487ae984f308c613879a9847308c612878698472dbc611877096df2dbc610875a96df29cc5b7874a94e729ec539873c94f72d9453d872a96cb2a0c5b2871a945f0e345178459099213f428d4a89951229aa5adca890d4e2d6c59e86be95072a245418a670d512c465888aea98572c446154b6396c630aa627c8d111b5313646788da989722f44634c4991262992623c8791111311643b8888988721e44434c4190ee221a61fc85710d130f641c884a987720ec4254c399072213261bc83b109930d653a882894b71e8c52d4c338f4a296a618c77d0f2129e63bd879094ef1df43c94a818ea21d925b8cb710e8529ae3538a8295132a24535867e951319ec34a4a9392562a4a50fc92b125d30be617873096e330bc5b88732950b2a1438e4c2f985e287c5448a8114ee29e43724c2f950a1c82616ca850e3d2a4e4968a92945b24845164aeb92222baa615c90f15d52e5e4868b969707242c5cb4b1191ce2c425b1c8e51621298e4718a6296d323845314a3d91be28f2532c89f14c928d644e8a349453226c5148b69114928a651488ae94eb1fbc53a4a7d8fda29f253fc7eb14fd2db63f38a8696d72a2c5b58b6d0fca2d8c3fa4b6d96da200a5b5cb6b1021296e3da8a5a95231ecc5484a8f8f622a3a513c7ad15192a2e6148a8b144e1eac5c187ba944f289c3e44c298f2e309e3c18c258eda308e3ab8c218e8e2dbe39c8a738e4e29ee5b2871695071af45ad4b65967a2d945418a7b0dbe1aec5394b6596ca1c2259ec6a514cf19ec3484a698c1e29a25b3c60d14d12a4e5498b6714ce24e25b3cb6712812a4e5498b3d14ce24da59ecb67127d2c4658888fb167a23c2588cb111209298e53188f9167a23ba531cb11120528f651e88f7167a23b251ecb11120129965328b691151299651488b2946b28d45b488a6946b28a44584a7594ea28d45b187fc946b2db44054a7596d6206253eca7d14ea2d8c3fd4a7596da202253ecb6b102d29fe53f8a7d16c61fe253ecb6d100d29fe5b58814950f2a1c53f8b630fed29fe5b68804950f2dac4094a5b94b62a1c5c187c2950f289c3e84a9195222a1c5c187c0950f289c3e74a8f951e2a1c5c187be950f289c3e64a8d951a2a1c5c187bc950f289c3e54a85950a2a1c53b86e314fd2a165b2870c96b72d6c5428a7d14ea1b825adcb650e1529a65348b5b146a299451e8a6316dd307e23b82f317892e360cb8b8c983b14e40d38a4e983714e40c98186958b130c5624b7b84862dea60cca1900ce014c0234b0f8a7a08bc5874af595ea14f2518ca310a3d25be29582bd12dd2b7e12d8ade982f059c2c58168982b))) (q (q (ReplayFast.packedGroup 6 0x2f3c5094c1782e6014460b4bcf96562f3a6e7cd9b0f121e72547caad182a059c0288a12996b2e3c65a498397fa260c5eb4acf8a6e0aa45674d9b9b362a3a513cd9b144d2a466cd8a909867366c6194a5b9b36296a5b3cd9b16cd28e60d38057182e28e45564acf8a6e13cc5944c778a7631dc5958ace9b9b059c0b281b1025610226c6c531055236324c0c16b1302058a6e5c243049e2eda4fcc4c513f23726143852c9b8f0aec1c1837c99ff217c43a8c47196e31345b18a2d19fe2c145c18b6911b2233469e8d8b11062bac5c3886a999b1e345c08b8b199937162398b789b8714c45aa8c129b8300c45114dbf95462d5c1428c949b7b07c40f98a129b771cd419987369b7320f420d883e93cb270c4f28bbe97ff2ffc2d38bbe9b6f2f746b7cd6f0a6126464c881dc9b6b030c6b54a29809e28a26d9c303178936c61098ab29b5f015c0d381629b5b14ac172828317dd366e3d48d9b0f4d30be61787250e5936ae15f8c7c9b5306340cd81910a8d312e296838118952ace1228ab29b4f0b0c1628a1097470a7c5d14da58a920d5427c8c049b4712dc2db84ac9b4314c42798c0294eb069c51c4b37966e084c094859703a9363629884f3071636324b5c96b12e62f1a65ac9df142931ae1ca82bb18d529ae43f8881170e21ac5354ae7889a2b9a646c3b11919273e2168b2694c7235c5314a7781d203c45564c31986229dc3bf87810eee1dac2bf876897db2fb44e78bf094ff0b0c1628a329973291c5f44a6594ca32e2547ca8f14fd30be617874094fb29f465a8a751055367e53e88269b3b29f44124a35912228d26cdc52d071e14c2624c9ad090a3122661c3d91985366629c81a3026e2fd2692c0cf1a49332e1f08cca9b2f0824262852d063a2d3a629c42718a52c0623c853d08d211fc580853a97c306e40938be0931309144c44be397c614da518c46514612d4e0dc812716a52a1e52c8a869b2b0eec25e83ea9b2713cc5d54d918a222eaa6c7c28307e136361788bae9b17223c51a4ab18a7a121c5584bd597aa14f26c4c4c3050e0faa5eac41f09e62f526c3c52d04fa312a522c4fd17712f365e58bcd1ade13145de4a47948e29142954d85877632326c1c08d0aba023a65bccb7197128a6046855f012134fe69f888d1451360639a80f50e6d35fe1ca837c93cb279450a4d7d8d72027435b4d7b907a164c41f4d79835a00c40474d77864211f42564d758a6a2e942d68bb096632cc42984d73856232426b8cca1014e02b4595499b9336284a664c5330ed22e2c3b987889a2b14b41438d14985b14ac3478c2c971314c41c58b889493025c04c8a49153133961038ce497031e3c5c087690ee529b613e8a6c99bb33746648a149a571dfc69587809adf0bec2964d3d9a7a23126b6c0c119a935ae10681d29ad308340ed4d67810e15ac0444d6587022eba6b1c51109cd35860b3858702c9357e29b8bd70ac22f6a6aec11d1425356e29a8c79164535564d389a31aaa14d26acc05702cd355e0158b0898cb0e0c1548bf0956f2adc6324d55870231e45f44d5389e6139a6a8c0bf03a5353e2798bae97f70f2c5fd4bd18a5e2f442ae8b749a9b130c25c4d4b821a295a6a4c05701112736045897d010d265e6a28a39132e284a4dec9bd13e627326a3cb7f1085351604980510119350e02b81629a83025c04c8546933b26745094c4b8a5a0be425f8bbc92e314f4117897096d723246268b63145a233446c8b6917062c1467f4c2d99ee2a0a51ec45708be1522624cafb1a122fea65bccb71891328e6518a3c945332dc5144a5994b230b2513ccb5144d29fe65a8a7e94fb32d453e4c35996a30d2542ca59150930be52c8c2e96cf2d9c52c8cb516d52dbe52c8b6716dd2d965b38a5916c9308e5b38a5918461e62539ca5916ce29ca53dca5916ce29ea541ca5916ce2a0a544ca5916ce2a22540ccfd15012d8e6518b629623328c5884c2b994630aa531cca314c52da66518b68997332e46254a35996e28d2532ccb7112a299269fccb9117134f665c88ba9a770af415f8a109a73117c5dc4afb877a2bec29b4d378496082c0d5811104b22dca69ac2bd057e28ca699ca0f024e058a698c53b14262cac08e8bca9a5f14dc5088d27075e2ca2696cb810ea61d72695c36f06d62852694c53117bf0d4c51f4cc38792330a5f1cbe30b722f7a693c423084a2842692c20d017e295a691c06901192bc629b8aad15e134862558be8956f2adc2984d1f827204f45074d1d8a7a14445d94d1b8a72065c0c34a4f949e14e268cc6b905c21ada528c53710b62c345284d178a6609340618bc29a2b0e2c5de4d1391a633ec46a4d1196ce29643928a729a1f14e40cb81889a1b28b45c18b0519fd342e52984ac9a130f641ee8a109953130c6544d0787b612ca682c539027606640c14d03897a12da5b8c3810a6133f652c871319fa2dc265cc8b518ea22da52cc52d14b214c2651cca30a5d32d665a8cb90a6d32de44c8897196e3406230852a99ff24c45494cfd950a30ba589c53d04862c4a67dc4a30942285267cc215041a12c256cc0f3005a2b62640ccd91902284a60ac12502de305267bc6b901361ada4e5c9cb1372284267ac129034605aa649cc930a652f5629e85111755290e52182a917a933ce288824f02d531ce52182a915e126c629d8531135e26c417b8c7313ce) (ReplayFast.packedGroup 6 0x15c0d3899699bb2fa42d78bb0987320b461e8c39107a20fc6dc8835082a367466e8e898f122a42729ca8915061a8c729868e9cc736747314e87935e0bdc7364c658a560afc6324e8585762942583cb070a653a0e0c881a11bbd3a0629e850f14ed29ee295868f14f52d0e2e08b429553211c5544e7f8a7a06dc1218ac096df14c45b78b8b185139f61dd83ea984320b45bf8c209bff04ec6ff4e7b944a327a6ccc1991b3133263ae8cc89527069c0348dde959f116c5674a2d945a2a4a73cc051011d39ce7398530975b0bdc5d64e77870628fa6acc1a71ab139d66cf8834983303e460c4e7385520e0c4ef4e71854a112421d4d59848e35625c9c533048e03dc5c94e6f993e304a736cc9f067d39ae4f18a9a9cd333246cd4c658a56116c13f8c64974f166c5d34a3b8a620e0c51d4e6788e23142732ca89184d398e41a89d7908e37ca612c19317ed31fe35c8c7f0d6d2f1623982ef05fa2f126face311bea36e46128d2b1851289e40d8954987f21d44414a7d80522caa6a8ccbd137e32525cdcb9d173525565b68b7f1c612ed62898bb497cb16a45f24ba3857a2e8a4abc95712aa3542635c38518d52d1623e8b44986730cc53e4a5b94b629f261acc331869287e52d8c34945b28b450f4aa9955230fa6e6caa910c937ce5548862985f30bc6f94a918f422a426f8c73f1be138ae71585389b5f36bc2994d0d948e34326b0cd611b99327664e85389ba3374429c4e359c6a14d2528ce350a6938562678e1498a3107462849f9841227e2624c9ab189137966f285389ca7394c29a4c8f991e14da5fbcbf70a713496692852e9997108c6654a6b94d62942611cc23144d2fee58c8bfa9c23350470885469aaf02546ab4c9d832e32724edc9db13ad398602980869cbf03dc07c8d1e9bcb04dc6f24e5d8f2a366a72dcdd10a713936726853898cb31942954e598a7612f41dd8b2697f72f3c5fd8a10948b116c2608a44962b2c545454c238ea6308a522c3911489395e04d8a22972f34f446188cd1196236446b8b69172d39565d885af17d137d64228df49ca70aec1ca8e349a67292c5d84dd99532360a6d7c2431b5e049c0d380571bb203dc07c8b9d173634ca728cc75036e380a4e9c9d30875393e29c8e4d83262fd269cc4c1072234e2582c6b901461ada5cbcb11194628b45cb8a1f160a2a4a716c1ad1c592ca6598822f1651392e1c18d3b17d136966d285309bef041c6fb4ddb834e376a724c10d010d391e02b810d1acd39163bf87811a5604240838b849ba3069c6e84a4f948e069c5274e43907a105c41f4d479a8e37d2720c8311c6130465988c109c7f069c7164e3d815635c271dc539173a259a71cc79f152138de4698dbd11a938d61c18bea9c6712c42e384ac9c63210c6fa4e2f821a297a5becb7d0a7138b602a8162942f116c50b4d0387b6340a5c9c0bd172538ae0d38b9d149d38a658a875e9c4f2c545464ba1974214f2712cb9716092eee1dd8bba9c4728945ac4e219a7a24247104d9b8f3a366a4cec16b13022672710c8cd11b22da46154e1f80ae2e6a4d0c239134205aa70ec07300aa021a50bcaa3142d386e14183ec9a0711a42678d029c3314e40348d0499ff11bc6314a6b90c221bc5358cff10fd385e0288d829c2b11e4709c31d1a993846085808a968b0bb417f8bc496832d045a24e0f80ae359a706c3810a61382e27e84f90a91382629d83bb097a13fc5934e0788f214346a94c21984a30825fdc3af17f538165de89cb175d380e29e84f3175125c64b8853c96bb14c427f8b5c9bdb1dfc6f687809c0314d418e8be89bff066463d4d4d87b635326fec52d050e130c4ee4dfb8a6213fc6fcc2f9175d28ee15484ff14752e8e1588ba298a30ecc6284a63989a34f45314c8f8552323a6fbcded1425335e66b8a1310f605dc43e4d11897a0f6c25c4a63919a230c46c88cb14c630aa50bcc9505062d5a4b1c963142d2d9e5b38c2099ff2c3442c4b8397062c124b3c9670a7126de4db8cfe96d726dc5b54dd78e8a375c6884c21909e308261fc84f187d2bde4278af696cf375c3a28b6696df375c3a28b6e96cb375c5b24c239bae1d146114a899bae2a2258ac74516292a063a28a8099fb1d1467e87510ecd28b64db8a2c960b26dc5824df5909e214a6f9c7450e9d37c63a2874c9553213c42a4c8f88b6323a5a2cb4515522b5250bc027142d266e5f88a4715ad34360d48ad697ef2bcc2b88bf6993f0d4464f4967834e259a615c9b7185634326dac24d1b6929ce3a28dd70e2629ca5d0c479174125d64c38975133525ce4b980e49af735ec41649b79236093c48e4b818ef22e0253bc53d08f22eda634cc6914ee26da6f7c539148e06a458149e193ce27826f6c357021214ca6f5c53907be291c0d38ad69bd314dc1da8b429a5b14cc3b587771a59379e29e82471a3314f468c8c0c9bcb14e40cc8ddc985330a45134de3878a10126f0c77f020e1e026efc53917ea16445f94ddd8a7206a46edc06917e929ee6eb86a319ee29ea6ecc247172530b62308bf69507375c5418c2c9baf19dc52386789bab367441a4b438a6e116c1548b4292e308bc0de89710afa302a6e9c539032e37460348bf2979f0f841f18a10977714ec25e8bba9a33166459d4a8395062a2468c86a29aa3317c0948d50978b0c845e24d43849a350a6aecd5d155a)) (q (ReplayFast.packedGroup 6 0x3a8675085349e1b14c427982a918092bc629b819715e13c2e1218c1494eb015453a4f0989e22ea2783cb31045e3642782c1b5041a337c4b28e9515323c0e0148a229e03291c29c81a7160533ae0da8cea93fb14ec17c84bf13f93bfe29e822f036e2b0277ec479099e12b2685c479099e342a77dc50d176537d67188df5082a20f2573c2af15ce111277cc85f16c52cee586887e9ccf0f947334ba78a7a2e9c59d4ef78a5a31e45de4ef59466331a779c10d00620392758c2591d613b6676c83f29de3291c0d38dde9da7069c7694eb1834a2dca5afc53d1a4e380a63ec3dd18f93b260c98ec89b6730bc3898a8497cb2f9429b49a5934a36ca5d6cbad0a69278e4f1852c939327242964b99973214d2743c9b51d0d3b7e4d68ede9dab268c76a4ed19da214e25b8cb7116bd28365068eb09d1b3a3429a4acf959e14da777c3951b8d381e20f8e06975314f45db85c517513a065258e80977313245dc4cdd99ba14d269cc4ed1a712e8e2108ba2984b14e412d813b18492c6e4d389ad0a7a143458d495992b62564670495d92be25746704eed8a6a0e0c66e4b97972e2622515c41314553bae0868ee69a23133c6884ee9849a25926a7c2f11a9d3b9e02b8a749d173a2c29e4ee583ba15ec0ec4ee382823b4257ec52d09860a1c57e4edf8a5a29342618ede9d9314b41c08d01032e14ac77082871a763b241f64e3d8a7206c40348dde9daf3b5c2984c1f8a6213c460f82f306822d326b8cd711c7a02945954ee18a5a3b7e1788d149dbb06a401889cc9db714dc0cb804917f93b662d283ee9daf0a8c5c74ed587c6294c6d54e859d0a14d252bc535070633724b6cb7512da295a761cec309613b4e5238bf497b305cc5ec4ed1832e37725c1c04918312d7e55b8b5e95bf133c56f4db198be048c6d84b078a6632b45834cc7863a331a5b1c875188e32dc6268b63145a2e0c5b488d9119a34f46c58ecf961a220a754cea90a613b365258d74932326440e94d6d848a35b2717ca99149238ba765c25b0a713a0e7418a129a9f0e046a74a6b989a29aa74aca1316563a52514c10d1451353e6a785309d8f3b1c2984ec997da2a8a73cc0931cf13b1e1c08b5e9d8b04ac1e3816295832b0429e4ec38b9212ba760c98712fa059a75fc75d1a5a1de46664ebd92ba25640288aad02cd37e6298838b1bf13aee5238ad69d730aa422d843a9303068c094898097772eec29d4d43824e350a75bc53900d206645be4c2b91b22da46154bad94a62fa24f0c53b0a6227845d64e7188b639c275ac1a718b205fc02a8d829b1f10446c74e178126385a724c0531c913ace3518cf716c93ac61ad8c549843206c6104b9798ea06dc72c4d01833a340274fc531054237ea670c7350e6e14bc6708e9e9d03016416e808694bf2ab46af4ea3949a12e2643cc870a7132865958ca10052042c04f808a9bdf14e40a08dee96fb14e40d38dde9d5f3abc0a085389d57131c73e4ac1848a2b02757ceaf036a3aac29e853107022df47518423084a31e45f48eab0a7a14c45be8ea3084a108c63c84f30702291c7468bb1149600c452f8e810a652df6298838116fa3802741cb2b1c5f048c0ee4ad198f23a325bec53107022df429582a917de2df42958eab0a7a14c45688a4716fa14ac15d80311d5e3aac2988539035238bc29982bf057a14f41c084231a4e31e41788d331d0629841738e7a95a334d47014bef8a56116c1438bee96fb14e45238eab0a620e047578b7d1d5614f42988381058616bc568842318f22ec2568ca7f1c052df65be80310352364c1278a3512ca2a640458a4b159138465198e1294cf0a1c5994b7d9d5614f4211842518f206a40188eaf041e2df46ee825504b206440948e8314ce052c0a68e10939f11845fb4d0d8a72096c6534bfb952e2fea6d9caa51b653aae29c825b063a3aac29583851a1a14e2699c0311a66022a57cc3db15f13a6e5258e9a9d5f14ec25f853b0a623abc29e838116be13fc17c846f139e2ea2757c31d0a7612fc7578531070214ec5ae82a90a560a8429c8de504b606a465c83bb15a22e5a757c53b097e14ec29884ff05f20eec5934ead872a0df2755c53904b62df2579c11316e52ee61c38bb8990f321c5794ea985422d725dfc38105f22efa753cc7913853a961538e6c93f713cc4fd4d8588b636124f1c53105ea2efc4f18c129cdf0bd47374bc185522d724f2c9e517813a8e29e84f31d1535e622d828715d12e661c28ea09d0700c429c81a3041e337c0948a6702963a0c2958385197235d45258b989a1b34345f44b99939a2e640454e83806214e40d18b7d00d22a6412c82551d0635e4708805102a2284a6c8cd910a7935a60618d689d4334ec5f44e9f81d6284a5dcc4591771364e6c9853c977313ac5dc4e9d9a66021a735cc13177e270c7354ce391922bb46714be593f62a6c5f24e9381a23a4a74dca3714ad3a661c08bb096c314cc0868b6094d31c4c5344e0f806204347074e9787262ec274ac0bb1ad1329e29c8141194d2e5e5208b3496c314cc12280c316c129a65438a691be1255e12189569453024c5144a358176079466a4e0f835a383a535c86b14d62bac69f8a35172d398606880cf141e2e747304e93819e283a748c28709862f3c1f54e8f806206a4209814a9ac711bc6b14e8d87023372745cbab0b962ea24cbc069021a) (ReplayFast.packedGroup 6 0x31ba5e4cbc90b062f2a544ca891be21c947324b438a6e0eec27f8b43191d30ee6a68a590d463a143474a81950230ea751ccfd151630c46968ea29c370d4c70d4df3909237ca6e6c8491b9930de4238dcc9b3f367c61b4a699b3e20da6cecd9d186d2a463c58a909b371e2c6cd4db39b661d8a617cc2f0ec12a2e617876299fb30bc67e4dd79bae2a2a546cdd715192a1e6eb875e95072a0c5434a5995062962544ca89150d319e2638c6699cf16446734a9d953a14f24cac9950a713a6674c85349ca7394c29a4bc1978214c25b9c1af16e52ba61048ae89a2311a46884e019c0214d24f9c9f30a693b564d38ed49dbf26a476f4ccd999a1a3c5418a69199a1a3c5418a59185e1d8c3ca89db14b638e43a98ebe94e71e545418a59185e29a44ed8a5b1c7229cc5684c6785f2319c1dd84ff09312f964e38be497730c742618ec2999b333415d86a315122964617879514d2276c3b18a5b14be38e2666cb230a5937fe12d8dfe9ca70afc6aa4a738e4a1a8c67b8a729bd71e546d985330ed237ac7298a5b14d233326bfc5350a5a36cc6bf8a6913b61d8c3ca8a5b1c721d4c75f4d7f951227cc3514a7f94fe35fa723c1a71c8d35ce2148d72987730c461d4ea39c72296a61dcc3b14b533366668e389a9b2a2452c4dd1966a2de2568c7630ebe2e02526c46f16f137860618b36940f14cc3b48b8b140d37b66f689591b7637824d2c9a9062e0bc44d249db99fa1d8c6184aaf95b63472666c7630eee33326a7c5351d0b0e547424deb8ed214cc67e8a7918622e2c3aa87609dcb06d47724d2789ba14b46938ecb18ba14d2693c52d0a6a349c6f58e010a61349e29a8d270a5a13742988d4f155e38041c082a70856276c5238c1d098636fa693c52d09ba14e420f84250846349c5268b2f0a6a2e642958ad100d2374452e8c1d1a020a042618d4d19523a8c0e08bb9193239f47878a4109a214ec297842d0486337c4cb8533141a3682568cad10a6125f641688311a8d3c3e66081f9096138061c08e009ae335c42978533021e030c787897d16552ffe5ff852c9c9306a47244dc99b922f32673cc8319cd393629c81371c9926ee4dd84069c9300c47244d999b3214e25b9c1130482095c5b94bf38a72094c0ca8bf2970b35f45828b8516b126f66808bf295d313146e48ae89a3714e40d38d1a99cb042c0898ce498c7293c29c4b5f88ba116c72d852a9b0738542964e719b5a3692661c1971ba1353e6a78530997714bc0798cba93e70c747464cbb8a5e043465d4b3b898a08241f94b3d90b614dc59e8b3a98a311ac62889f3198537ee29882a71bf52fb6295828717d932665e78c989aa310446a84a97952e39c2760c0511d82360a6c6c5310a7a36345af4b95890a2d3a5c6cbc31669280629780310426352a6c7c45b1b1d3bde09d825b040536d609583c91b692f860a28be09d47130c2678ea2934714b44d389a3098e0a0477b4ba5948e2e925a8c4cb097612e2502c1a70119274e0d380691c2d33261ef8bf4969714c41c58b4a9c6733041068e329b2714f420f8d92985734f46154c3b9d7e38e253ec53109f633ba6a2c1e303ca2a640d38a231a8a29f254ecc6115393b9609181e31dc930de61b8c3b1af620d252fc7531d7d2fee5d18bfa984f2a0c6134e8787060aa427f8e8698ab01f45114de9996a36942298de8963f094c12b8546941b103c2068a0d163e315270dc35116aa386a4adccef19d32a8c70dce1b19d1352e29780c31a95257e4af895b14be14da72ece5d18c233225bac7951c713b8e7718538932b32fc76849998a6e284c556812517ae266458e496d92da26545ba49e79492360a549ca930a71255e1098956940f1ddc3c64a678986299a658c82d16fe39024f4c2a905b539de73b853095c32b8429e4efb9df614f24f6ca1107623b625decbbd0a5934ae5e784ae9e133c2429e4de19bc22e146954abd88b62af268ac52d18f2131c17c8d149c4708bc54f4cdb9afa336c7118ce099ff2cc41178ba8941308bc1238228977b0a1c5de4a0b9662333a5e1c53107023aa2524ca4903d607bc6a04b238a6a0c745914bd98a6e012c5ec4aa78a6a0c747464df5906238c46fa883e95a32b4429a4c2b919a313c6154dbd94262594092853b03ba13bc2378dbd17752a7e1218a9e95c3090c5704d8587b60be46c2845908aa2a9c2788bc314160eec17c846f0932282467f89ed13d22b2267fc549140633fc29a4aa78a6a0e046094d8589e22f0c6c28aa714160eec17c846f09322c2c73e8cb113fe281c4f38a15054e274a503c3bb09e20be423784991786281c55b852b140a2d445008b8d0a712d465a88b94940b0eec27882f908de12644ff8bc3140e0a9c50a849f19f6319c5178a050a920e2429a8ac91c06318c1c98cc10a662e5c2974a0b88de139c5058c630a692a9e29a8381063a32e2503ca0508760cfc5038a01154d2f0e5e185349e2302fc5634bc3978611bc5bc4bc38a6a385429c8423084a0be42788535070231e465c8be916fa34045e1852b1d6e131c788847718ae26f47554f11884a108c29a8c7919ba14e40d38bb1149635146e58acb1e0a14ba755c2811d552f0e29a838105f213c41548334930b14d418e83951d31383629a8e0d19b925f64be898517853c3e2978211018625aa664c5310ea63322784c46f1e11393e29c81a71c9d)))) (q (q (q (ReplayFast.packedGroup 6 0x36ce29e890904b6094c12b8243036e23745bf8db314962b0c18e852c958714ec0d3825704a6096c1c18cb917d2288c4e68d4b057a0afc22d82a90a7606dc2968ac31dbe2afc62e8d6f13aa34ec5e489f116512afe261831d050e116c55f4db38a6e216c1178db3063a14b26d9cb0d0f2a14ec57688c90d46276c6d981a711820e0c65c8aab144627340438a071bd6352c71c8b1d1b9204a40af811f105a21ac40d8c3d1baa2bdc4eb8db49a230e0c29c83db034e30745258b2d050e0c742618d111cfa2aac67c853307260e5c68f8ad909860a1c69c845b15f227a256cc5371dbe2ccc56c81ff16422e626f0c24d1bc1352e59580a11941347e5968d1f0a5a352c7004d1f8a5a14dc29c81931496069c70e8383063a32e451183db139a393c6ef813d1a3e29c44c58d351c01262e29d8d97095a33044c5896b18ed352e27982a91a6a2cfc1a18c02983b0b7c60e8be18a5a0be45614c1d8a76307429b8b1317c214ea555c05715562fa25f0c3db0a722cb452581a71c3a307429b83830a5a3b7c143831d09862ccc6888cf91cfa2b645f08b951d412b664e08a4b165a2b646a58e9b131e2ab45098533144a049464f8cf3180d39f60d38e7d1d0134460d38e7d1399307616f8b2d149614e460e89e90a59307660e83711a2229145968a4b0a72069c5238cd30a660e4c1cb8371183a0afc15e8b1907b62d4462a8d8308b60aa41c1853b1b4a36b46f485331742360c29d8b311817090c0db8c0a9bd30aa45898de8983b0b7c29c8a4b165a307425e8d2513d214b2692c5391496069c70e82bf057a0dc459a8b4f1a4a316475d4c1d8a7614b429c81a708b60aa45258383165a0a1c18e84c313d2291c60e8a2319a62734522853307260e5c57c853d18aa090c1ed8ccb036e2fbc57f84b101463a5257cc4f31a6a2cfc2828af8983b291c60e4d7b94d235ea64dc75319362d6a5f0cbe11d2527a6143845b191627a40348e5698ab315472d4ee18a72096c4b34abf957e3b8469d4a918ed61dcc2998e89152237b43a98e2696b7366c6f68dce977b14b417c8bbc9aef133c6bb4c5580f23152615c53d048607046054bd78a6e047c1178bd69557291c5558e9c960f11942318b069c170e5c1c98e0a930f090c62f81dc9ab3013c6ac89871409314e1ec8c52967f2cfc69384e692e3096c4b84c37919230dc4db8873161a30aa6dac8731857310c4418cb71b1630aa745c23f046e151a4fdc9fb0a6d33ae1068cea97572eac745824f1e09332e0db89649afb35f467049e9870627a258bc0fd01fe021a527ca4f07b207042978b17166208bc29b83af19960f046da85330a5a14c42618b5b1542285464f82f518260e0429a4b17962e14bc5278ecb153e269c5748b3b12f225ec6ec8530934f3b2c58b8a9f0486293c4d389ad0a6e357c5fb852d038214bc1068cdf0a6e065c6408cd9032e31ec7658a9f143a14c45ed897b0a6a0e044f98ac9149629d25fbc52b17ee25e44bd81a71d8a31246ef8adb02a6059a5fbcafb1d960f6450e852d050e130c1f583ef1a022fdc0e08ce717b614c42998a2102e631cc5c48aa29abf2c5c52785370a5e0f6450e8d5f02e605c40b68b59032e2ff4296853516e23b6a5acca4f07b23b2c2958b590382293c7658a9f0a6a14b44bb852d0a560f646808c8d1b6d25de5fe8ab712ee3b1c7804b598a5a2d644ee8d0117ed37660e0824312ca083466f852b1bb227cc2964b3b9d962a7c574852b0486070450e8b3b1a02332c0958d6b017e31646434b3b943a3a4c1d781c1041a090c1ec8ecb134e26ac665812b1ad602fc62c82030a5a2cec1fb8e110a692ba61d7824307b207047658a1d08b62ba46788d8f08b6349c4bc80f90a6a14c4299838309e62b3c1548eb917223c344ef817516ae2d5454d84a51ac133c67498cf11996316409580bf1ad537660d38dd897b714c40a38535070214bc10681c11d262f6a76dc537032e14bc76d8e931d962a7c1068243038231ec62c80bf131a25b46728bdc98f73b2c63d4db78a5607d46db8ac29e033b2c54f81c118b226340fa8bdc93bb3b2c29684c30a560a1c29a831d13ba3c045f64bdb8a5e090c5078ac9017e292c4b64d5f8a6e3b2c54f81c11abe2f6c5eb852b156e25dc6808195031e39dc2628ae913f214b41438b5915a62fc41f68a470822069c5048533133608345b981a716b2070462c8cb5171226345928aa31442328273bce9303823b2c6788ce718b214c4299898d0a6a2f7473b84bd1c352d661c28534949f14b47658531149e380258bc52d1c2a14d25f6cbed162d28260d38a091c3e31825e6cc291bda308a71dcc831c75321e29c825b190d314e1d88c529be7034c29749558a7a109c68e4b6d96da25546f9885f1e1d283657b89b69e1f23245b189b69af7275c6f98d7b1061355e0d48d569803300474d8c06977b14b42638bbc935326a44d58b989cfb01a42958a4716453c0e04a8f029be30f7c6634a83950637c43928c26936f216429b88c9136d366e3a985311b9e366c5c5876b1c4d2b462988e99068a300a52dce150a69276e3898a889df72b6c77d4c8f8e262a325e8ca1301d62ffa6a4c10d1a9132ce2638cb298d314bc6348bd09c5b090c0948e2c9acb302c2988b3105f235925dfcbbf0a592f2e5458d2c95af14e412d8e9300e62b5a6fcc531055213fc6fc4c6f9a12) (ReplayFast.packedGroup 6 0x1a3c0348ccd1d3226145bc89d314961a8c63a87251e063c2c5478e3319ee39f47598e3719c2337c54589a5117e281c7348e391b3e347c57b8b630ea630d442f4ee7897e0c741c08be916f2371423884ff05f2381260bca4b14b73c0c5094e8d8ea61d72506cc291b3e347c6a38a0c9a3f20b473a8d1e99af335c23c8c5d0a59376e6ed853899af335c296831d1d19335e66b8a5b049a030c086852d063a293429d8539034e305c7738a471c013b9e77383db1656130c62e8cf918ea076a719c3db1c65335e29b852d063a335c7468a0a99af14b466b852d063a14ac29c8a4d0a76296c126899707b6130c57c8c5c9417282c7448d27084a29b418e838117d20afc6c64e89863a0e047448487090a3a82744c53914b6030c7018e891b5d29b618e8d3514d9335e18e8e8c94b714b452d852d19ae14cc59f8dc714fe14b46b3831d1ca626a451984c3169d359e66b852d167e0e0456c81ad0062084c2958d6700aa14e40348d451e22265253fca4d0a75371e18e8381072a371c53f8ba50a5614e46f881a31a1d3bd676a8ef49e2306ec7884b3f8a5a0e0466b85330a6e13cc59f853918d6380259fcb3f063a3a343478a590d4614ac4ed8a8b140e00c4299838115b206b46b3805100b233dc57688590252084c18e876911ba1e547008deb1c72291c3928d331e062cac4d28b7b1cd2241c6cf8af7199e2304389888b1b32206c2618d7b10422d3c4db8c75144e2c7466f8ac716de093c54c8a371b7639ea59fca4d0a7531ae18e8c6b0062333c29d81a30252084c69a8a471be22cfc6e58d33029633cc59b80bb12e92dee0db8b7a9c7f04a471f80690062068c109895716e6317c4c38cbf132226844ce814b1e06053c0a8810b163e36a266bccd70a5a133c23c83db1b45335e66b852d063a30e42438485173129b62438a33165e29b261ccc5d0a593a2674482a91b413a262798b3f063a0d0c6ba4c359c4e30a46a34d7f9996284a66bccd70a5a0c747464cd78a5a335c29b853317161da43478a5919fa29e429586a313b62a2c5038d7f103630d45bf885b07b633dc18e8a4d0986317429d8cf918ea337c4d2853317161da43b98e89149a14ec57688c107022b6446e87951c0239a45238f030a72222c5478c390486241a66bccd70a762bb4460852b0a7201a40d38e17105a14cc5c587690d1e296467e8a790d46276c5458a071afe206c61a8b7f187a0f6c67b88dd10d61e5471c8dd5155238c41c0831d15b2130c62e8f0319f231d46de4e319afe2dfc416853317161da43478a5919fa29e429586a313b62a2c503881b186a30f43ca8e391baa2aa466b853b15da230467b88c911ba21ac38a8a871cd220844188e311b9a21cc6228aeb14ca222c5358c2118521d4c5464dbd99be222c4d28dbd1cd2090c41089071c81335e526852c9a8f208c4188d469aff1a3c52c852b0d46276c5458a070f2a38e429c8069034e385c0cc8d7f19ee20b446e886b19ae29342964cd78a762304576852d07020c7456c8f03134a39a46cf8e751116317463a8cd70a76337c6608ac499af335c5098b7f024a259455482431882241c65b8b6b17ea34f46c5888310e605244eb8d5d10b13a5e1bf8e96951f069c5474c39905a21ac61c8dd515ee39e64108e419c8230da505ca0b0a5a0c747464a0b941611e4296831d09862d3a505c52d063a282c60e8d7494172cb429c852d063a333c29d8381034e282c2958e4700d214cc73c8e9d15b201647818d4509860f6c6638cf9138231d426d8ac719be28dc5098e7b9cf6301a667c4bf08de2d3a505cd830a5a0c745058c1d1ae9282e296831d07022cb42958cb90a72069c56c8a23149a14ec5058381165a14ac56c831d1972293429d8a2309e6333c72889651532337c6608ac4941714dc0cb8a0b15322fd41ef84c3198e2be667c8c7519bd257e4be8de5144d282e29b811d182a282c4af4ad994962b22565c4c719662b2c0f381b51ad1347e5bf89d698e313fc1c082f9178627446384e7d8e262a0a5bace290f2a39a2680c52d063a3834680852b165a391c29c4d018a6614b429c852b070201a417c8e5b1a3634040cc85371b8629ba52fca8b14be2dd26dac499133333040f3898897b32f644cc4dc9917e30da633ce290e4a2d92638cc7118cd300629982af06a63002736caa317f12f8e4d18b3505422f8c2238e6c93cb14b41c089a317192f8e150842117c527f6296838105f227444fe4ef7841a082477b49fd8a7614b418e84bf05f227f44f24aab894e35d25decb151b3537ce6f98bbc9df714f459c83db08523bea5c1cb8313293026299851518113bee29e84791636342a4d2c713150d2a466a68bcb0a5a1c4c5438a909bdb1dcc6f64aa58a7a2a944d28efa96532fa42578bc9857e0af459a4abf88ae10341f64ac3899e2c6425c49fb8a6e107c4fd4db3948e2fa2741c4bd166a12ba55ac1ff156928d651a8e829a231d4c75f4e4d835239324dfcb791b8a2c8c2388d3a996b37b4543877295e708fc0d58af29b73047c11789829d033a046484ded9b9e37b46cd4c9b8ed6326c2994d7b904235ea66dce2919b62a1a721c83d107e390c6dc84150832382c65a49c1938226fc5994c1d97c20b7c29c8c1d1a2214f46d9825b0a5a3b7c18e84c317320f847614d119b66296c2964db38a722cb4525853b183a222c6d98d110a59)) (q (ReplayFast.packedGroup 6 0x297411d82491b9631644de8a3303363ad40fa84871c3a0a046a08c9901aa28aa4dacc3b034e2b840348e170a5a30ac1c082431b062b647824a25944a30ec5708539027626d2512c52d144a131c6c28c2a944b14b44f985390a5a130c0d38ae100d2385c61d853b036a30ac765852d09e60e0410685331c2a0c7456c83db19be3c0c5d58f05142610945be8dcb144a316c51989c91482327c2168da0985730ac296831d1c1930ae6158ae11a4614f461d825b0a7130ae6158ef115c230ec29c80691a0930ae7788c2b0a6e346c5704c2b98763bc4615852d16620e042998b91135e2d7c1ed84c31b7d3bc661d853d04b614e25e0ccf70d46323a6f3c8211961320e29e8c831bcd346e29c80691a3526961cb8ad495c32b844f9852c95c314ac5708537134a14ec296838317812b862968ae1134a14ec2788539034e30ec106852b1de214cc12680c3021a015c6a18b4b182a345c6fb80291cc225cc6a44ef18a5a14ac5708e530a72269429d84f1070630ec70082bd1de2315c23081930a760f6c25e89b11dae33a24d2c52d187614e4570852b1ca626945238d390276393c77085371a6a363269cc52b0a5a0a1c4d282bd15c2394c1c184c31c2234e41ed84d1192a14ac29684c3187614e414383db157e269415e8ae11ca6384426884cd063a3b3469c8d35148e08340da8b6519be0e0c51c8ef10a663a5c5718a55176e293c6768ec8992b14dc15484f308b632546978b4105e229824d2ce010a592d965708e150a5939f673e8b65134a37b2570c539187614f412d852b034e2b845c98539187614f412d81c10486069c612813b0a6e14b41548d650a762d4c56b8ef697272e4c29c8c3b0a7a096c295838318562cc476b81a71be6291c4de83db12b614f461d8539034e37cc52383db04b626f4295838318562cc476b8b130a6e39cc50b853d04b630ac598852b07062c4c29b82a9180a0d3c5558a4509760e5c7388de892b714ec25e895a972714cc5c98d431c7537ce61d85390a7a096c0e082430a560e0c6158b311dae08345b981a71be62c4c29b8c8b0a5937ce29d8df3097a33bc1ed8aa319d2285c76c8461185a14dc57d8ddf028a08b45ce80bf0a5a35946348a4295870c742618ac293cf37dc68b4c3b8a5a0c7461d89e71d0a335c2998de1173e14ec63a84bf169d3a164f38c3b0a563a142998de10a762f842954cd78a5a30ec66b853d0a7201a46cc89810a76261429c82430252084c4ab8e3f1c5a26540a185371bb63a3c22e8a6e930314f429c8985048626041098b7b16562cdc71f8d450286035c4b14e8599ae14f41218c3b12ae14b41c08e850a7238b44c08cf5197e04a401881ad0426052c4cf8539063a130c1ed8b29042606b429e8b7316f6302c65c8ca096532ca429d49e78a5a0c7426183db1d85306610981ad1a962dea605c53d04a608ac6054c3b8a5a0c741ed84c31d8614b426183db063a0e0461d8cd70a7a306462e8cf918ea26244f38a57021a015c5f48a47057e0af429c8e8304ae094c0d38a051ab2352c29d49e78a5a335c60c8c3b063a0e0466e853d0a56317463a84c307b60c7467c898900ae2fa452389e70a7130662968c19187614b466b80c309860f6c18e853d048e317467c8c75198a303454e853901ee2e6a60cc31d1c19279e12b8253034e279a691c53d0a72391c0868057034e396c0178d231a8601ec54e8c1918bd2e6e02b81a7173530ee61d852d063a133c5624de39546378c50a49b58332376a4d7c381135e26d47374c3b8a5a0c741c08cd70a7a090c2998b8b0ed220b448488dd10d61e5461d8cfd14f226fc40d8b7f07b6130c50f8c3d0a723a7c58285330a5a261429684c307b60c741c08753165226fc5bf882d0f2a1da42998b8b187633f453c881b143e30f46178a071c7237545548cd70a7a3a7c78582430a72069c75e8ce10d4614b444584c307b60c7448488dd10d614ac34780691d32276c5bc8cf914961d7463a87251e0639a47598e37151e20847138cdf1bea3722582c53b118206dc5768e99130a32e467c8a4b0d461c9466f8a8f13b625645828f0314be1a346ea8b651552222c5ba8e789d3f14cc29689851d3e14cc4df85370a7214b426183db063a0e0466b8a5b1af20a1c1d78c951b860bc47254a5b834e14ec29e81b70486332c1ed852b00d2385c5d88cf91496337c52d4e9f8a5a14dc4df84ff0a660e041ed84c307762a8418e8e9f1bf633bc65582811d0526fe2998c3b0f2a14b418e838119ae14f41218b8b0ed220b448488dd137e14ec66581b70a722d4c666819315ea26145f486a30e4a37ac0d38ebd13b6338452f8ed3111604f472e87531b3e39d45bf853b15da23044358aa9186e351c6148e270e263992666c5390a66333474281a70a5a0c7444586a30a6e0aa442c89bf0a76335c29e8aed0486332c4608769171630ec67e8a790f2a0e04416890911ba21ac3a98c2f140e38e46198e991972390c7608725187a338457b89db0eba39a473a8c371a8e30a471387131cc933364df853b0a72335c460852d11ba14ac347888b199a216429e8aed0486332c2998c3b0f2a2e2c3b4882d121233dc4c289d30d461c946708e7d0ea63acc5458c671a222c547138d9b1c7228324dfc52d137e14cc296853919ae3b9c29b885b111630ec3ca831d0a7a090c4648b8b0ed220b448488dd0a56) (ReplayFast.packedGroup 6 0x330c29d831d098606dc1ed8cf90a7201a40d38e170486337c74c8ccb182d30066008b2d1c15395672a852d07020c7466e4e559caa14e429b8cc30a7601a41ed81a90062343464e8bf304ae37945c18b090a5a06fc5dc8a491ad9379672a83db1a1a37945dc852c9bcb14e429b8e55035201a464e82571bca206c5f98d0d032e222c661853b15da06dc3ca853317161a8c6a68cfd0ed229e450f88dd07b633dc42d88c1185614b43898381063a331c5448d330e4a2a2c717809701323994503821b1d1638e44848d9d15ee36047148e69104229a45b68b6f0d1e2bf476f8b549cab39541ed85390a6e14b42618adf034e374a72accc30a7606dc1ed85390a6e065c615852d07020c742618cf91caa096c6638a850d1e2bf476f828716662d54299898901860c7429b8be917320af416989f119763a446dc8b2a950b14b429c8e5504b61c943ca83db11ba095c12984c3063a33e43898a850702330c29d8aed036e23245bf882d0a6e216c4608a831ae214b429c8e5504b60f6c66384c3063a33e41c08cc30a7606dc5bf882d10b601a44c28a73187a2bdc5c08ea713112e0629c87950e262a145418a8b0a5a26143518cf7150e2e0471c8be91716096c39288dd098614ec57681b711922dfc1ed882d0a6e08bc0cb885b111623043b48e691a3e3024658885f10ea3c3c7678c471212362c532821b172a33442438d3d189a233446c8b69162228b47128ca319c6230c69f8b3d17b21c4c29d81b70a6e08bc0cb8db90ea638145b38d6f12b225746984bd998422f645b74d718a663a8c4c48245018630f40f18d7118fe2bdc696821d154e32e40868a23005225fa696ca8515062a2c6968e390ed614cc613888b121238343a98c9b0d462f0468f8bcd16c6208c4af885e96ab0a1c261831d07020f6c5f48b9905920af416982cf13e20fd47488b5515462f5c157845117cd2f664ac895d17b130264118c091851395629b8539032e396a5a6c52d07020bd41a88b4c99ab0e0418e8cdc9c5f29241098e2f01763352681c32315b5330e6618d031caa27946f5853318563c2472a84ff1b4e084c29682f9172e39640f38cb29bd730ac6618e550a5a37ac4e18b7893cb14b417c89e4938713fc29684bf07020be418e89c317c5395629b8deb0a6614e46158f091b4e39546428b9e9cab14dc6f585330a7230ac7848da70a5a0c7417c83810186065c1098bb11caa292c7248a291aae00c45008ddd178e25a46d88bd09bd714e46158cc31e1237ac12b82531b4e14b425f831d177e312c1c08069130a3a645f48a4b137206a40188d330132025c5248ed104a6084c09f81431be231d459a8a19141e02fc5e38cd501ea3a2a6f5c5391b4e01a464e4da7998614b46d38c7516f1369e6618d031986369c6f58bc308e613fc29682f9063a30ac78489fd169226646594bc39986369c6f58bc30a5a0be44f24bc389fe14b418e84bf05f20e046158f0917863a944fe8b2f077236d42594deb9b4e232429b885b1bd6330c3ca852d16f211c46e2876b0ea62934484831d18960be41c0871311ba39545f48e4b0d4629ec4e5868f111633dc5448c8f1522326c5d78a730e4a2f346cf8d1f091a122c4118af7117e23544be8ef89bd714b46618da7063a312c1c08b791b8a11c45f48bb113960d1451f4da78a5a0e04661831d0a6637145bc84711b4e37ac27f8cc30a5a2de42388dc5070212fc17c831d171a38146aa4da79b4e3ab26f5c85b0e262a143518a891516281c66187951c7214b41c085331bd633dc6e2831d16f211c4725868f150e39a46cf8af71a3e222c6258be913962e2c3b488c9149a242441684bf05f2237442d853713861d4c7028d29178212346898c29117e351c77c4de79036379a661c539198630ac12d8f089987330c7848c2a998714b42638cc307760be427f8ca718ea06f45934ca7998630ac6538c511345329e2968cc3194e0c7455949a38a5a0be41c089a3098e3aa2559c52d098e0e0417c89c3041a2acc09584ff172e0eec61589d113c639ac7528cfb1cd93a964e189d113c62852661c539198614da653c5391856329c12d8f08994f329c61585331d4a346c29e85111b25346e29c80691a360f7c7704d1b8a663a9468d8caf18562d0c680852d145e131c1dd82f9070213fc55089b3160e36fc55c8aa31536285422a85bb08ca32f45fc8a03195a304a583c5331d4a26bc2964caf9bfe14e2752cd1b0a6d26ce4d98ea498ff31fc0f58cae98131d4c5e04acd9a6a3482705ccbd081e103429984fd1c162b32518c39714612b3665e840f08220f34566853318122c1c1578de293cf14cc781805713cd30ae29c8c2b0a6e2b846618c3b03f630ec12a8ae1144a08341268eb10a5a38546b489f3021a015c0348e18985714b45128c3b1c2a093461584f31d6e31d40da853b05f22b2a75bceb7185614b463884c71b0938660d38a49011931c670a8a25187609346b4852d15c214ec03489f31d4d31fe65781ef18fd3ac60878eb09d4f04346a24e158a5a38546154ea99d523a9c6384a25944a14e2731c81b105a2dfc7314a259876289429b8ae1032e2a4a512c52d13e6289461d8ae11c3226d275bcae11d6e30ea4dac5390a5a30ac4da84c71b0926d629d89b5034e2b840348e17144a14b461d8c2b09e60e041068e1515b23c0c6a28bab1e0a33ac788842516fa))) (q (q (ReplayFast.packedGroup 6 0x273412d8a970a623a0c607888b105a2dfc3ca881b0d1a29645418a8b19fa287c61e88dd0a66281c7438b451c7214ec6ea8aa91cc621641178e7e958306dc5608b311ce52c2e29d84ff16152a5e54b8e671aee14c47338535152e06dc5608b310a5e14ac64483db07063b5c5518c970a5935de77f85369ccf399c29b8a97045e39fa733ce8316fe20b44e6879510361a3452c852f15062a2c67e8a1f187a14c45038e391baa2aa429585330a6a096c6078a9711ba3bb4733888b1aee398c42c822f1cfd398e7318aed10be379c7468e689aef0f6c6bb8bfa981f0e0c15f83231daa30746074a978a6214d451dc52b17c214ea733c52b18ca399a5a2cb4517f52c2e29d84bd07b614ac1c1845b18ca0eec5858a3b152e27845ab49cd939a090c68c49cd8a5614d42988be10a753bb629a8531185614ba50ac3bb09fe0bcc17b8a9714293a0e74185310a6a3194295838308b614b4143896f157b14b41438edf09862af45084e839d0614d2695c52d1dbe130c6954e838a5e14c4741852b1dda0c742964eed97c214ac1c18db30a7214dc29d8eed035200c462689cd1a66360c5f9821315e63062776ceed0a553a0e29785370a5614c42968be11dbe14ec741822f063a14e41c18db303522fcc18e83831b6614e477781a9006231344e68d331a7a2e6472982bd07c22e9c561825718313a0e77f85329ccf0f6c7338ba314a63a0a4e7c9cf19d1341e2618d06961b230429b885b161a217c6214b7384222dca622c32117d126961c989a49a3b14d469e8d351a39325e1438c96957b0f8455e4d3d870a0c745f44c1b834e306a654c4c30a7a12bc5d98319195139d673a8d3c9b173b7c56d4ce18a5a0e2c5334ca98852109c5e78ca8969f130c5a74d818e6a1cdc6c08ce101de362a576c53b15da23044648c4510d62e1c621cc43187e32da541c713150535f67138d7d191d34f65bf8aa89b1705ec0be8546976b0e5c5da4cb7996e362c460853b11922bb469e4c4d94962ec25ffc2f117fd30c62668a54988b31144378cb7186231346c58e209a7b34f47104c4f905a2dfc61e4d3d9a7a313a618c875110931164398c4499fb33f46184aaf955e14f24d5c9ab18dd335666a85349b7336e429b4a899512336a726ce4d0a712bce12b8af2935f26bc298497192e214f26ebcdd715062a1a665cccb19aa14b2665cccb185614f466c847916362ce421485391c0e14dc0cb83db1526342a66cccd9018614e40348cc30a7614b41c0831d1c1e34dc0da820d1b26355c51481a91dca050451a8a131a662c0c11e825503fe35040748ef29b27383c106852d063a0e0466c80c3199614e46c98eeb159a32ec5334acd8a5a0c741c08ccb0a7a330c6158e0115922b344d482d105a62ea427684e919fe3b7c5338e13193227ac2688ad49dd714e466c80691dd6216c3898a7b19ee1a8c5ea8a890d1e2a446a68bcb19fa2a2c6188c3319b21dac3ca8cb51b3e2bdc68f8ccb0a6e330c29d8aed1192241c44588c11562206c4108cb110be21d47678c471b1629945318d3f167a308472287130a5a36ec3928c229c8b39146148753191d33fe29b853b0a72065c0da8cfe9b27330c29d81b500d230ac6c9824f1d4e35a2558c5390a6e383c034813b1c9d299e533852c9c1f2f54296853900d23364665853d198614ec6158e0f0a6e364c20f8ab11ca2391c6ab8a291d45391e27980c3021a14e4034853b1c8e351477484430882279c5968ac7180633041508b469d4730ac6c98e51049e28d265ac6a30e262a24296868f14f632d2707ccd91c1e20b43518d4d0e262a245ea87951d462f2c71c8ccb0a7a14b470088dd063a1dac66c80c3198614ec57688c90a7201a467b8907111623046158b7f07b6130c6638c3d19f231d469a87250d1e39f473a8aa916c6364c1278ea703b52d8e351852d19ee39f4389885b1a3e2d8c42f8cb110462f343a98c8e97ab33646658cc30a7630ac5ea85371c92337a67fc5370a76047c67f8d971306264a724c53900d2355c7248a29035200c458b8a350376265266fcccb0a7230ac5ea8537032e2a4c665853d18562f5466f853899b333644f9852c99b314e46158ccb0a662f5429b81970a7a01a466c847916722c6c2148a5314ee06a47718cc91df929de6658c2b0a7a11e458d8b390852294c2888a7709d213b429c8bd50a6e065c5188e9715aa0f6c77d8e3d19493366661853b0a7230ac665853317aa14dc0cb8cd91526376c578852d0062069c0348cc30a7630ac1c0831d1be22b6474e8c751e063202578c5391856332c2998bd50a6e065c5498cdf0a7932060b08a3499bf14dc1ed8069032e330c29d8c2b0a5a0e0418e84c31c02331c56c8cf918ea121c7818cdf19022bc45988f07156e2d3421f843d15b62e3c55189ba9a0f133c6834ccb8a5a332c18e8e0c9997330c29d852d098614e466583db15be30ac72a8e071c2e01a46418ccb0a5a0f6c5dc4c838a72320c4b34ccb9c2e330c29d81b70a5a130c1ed831d19f2262429c80691d4d385e72a8e17199614b46a88eaf07b62ee26a8c52d09860e0472a8c2b0a66145429c806907b6133c56f8bb91aa2396c5af896703f208044d78b771b7e30045c74e178a5a14e418e8e991496130c661853b036e01a41ed8cf9034e385c1218cdf1e0635fa51ac2131469332e29683db0a72332c6ff8bb89997) (ReplayFast.packedGroup 6 0x2c346a38c290ea6389a6e2c533152e14ac64485350a5a0c74298838315fa064c6e2853b1dfe397c7698be89b8b096c29a831d1b8a2de42388e4a979314d469e8bc916f12a263468a890a553226298852f191230ac29a4c89952e14ac29b8c890a5a37e429d81b7048614bc4b285310716322c3468a590ea630bc5c582a910b22bf429c825b04a6069c5b9898516a6237429a87950d46349c18e89af1b66222c3928c4d15063afc3ae8a811c723b744168c4f15ee1c4c6138dcf1a3e2bb442f8d47185235f43b48e1f15a231846084edd9dba30646e04dcf8d1a14ac6e7895d1779322e2968afd0a6e14c46318c8a9a4f14ac29885111a4e0e0c5d18d531a6a12145d64c898a6a14c46448c2b0a5d3226298852b0a6e0aa41c18c8916ba14b2644ca970a5e14ac29b853905520e0c296831d1912096c5f48bb11ca60af460e8abb1bfa299c695845b17de3b7c68483af13aa2f92644ca970a66322407b8afd1c5614ea644cc890a5d38ae29c8b531c552a5e298852d0a7a14ac29a8a971c0614d4296853d0a56393c69a8b229c9f393c29a8c650a5a07f41ef8cc69c0714dc20f8e031a6a2c8a727c5350a560e0c296831d15fa32e47274c65952e14d429e852b0a5a3194296852b0a6a0e0c18e8db318362bf2632c537083e380c69a8b229837306c29c4d878a5a0e2c6c34a978a6a14bc61585309ceb20b473a4d87863e361a5dac46517692bf6295853515fa14c454b853518ca14da54bca9715ba360c29e857d13d614d42968d070a5614d46c1853d152e2b742be8531166a2c3c5f0853a9a0f14e41ed831d0986341c56f8b0092bb25745c24d8393d6360c29a49eb95ba27ac1ed852b0a6a14c429780c312e214b45f08edf050e0c74261853b19c206dc7258c5d19f227c44c48cbb15422cac5108aee92e314ac29a853107062b744f585390a5a2f8476f8c65063a14ec29b8971149e3a824f5c52b0a6a14c429689eb16452b762988add0a6e319429a4add8a5614d457e8add0a6214d429585330a5e375c6908d6307260e5c60e8cbd07b614b476f831d09862b9462e8b99078e27dc4f88ed91b122a8c1fc845f147a141c5734d638a6214d4295838317620c742964cbd87b6103c2668cbc9a4334846b18b3584b614e26b1cd631626348429585310a6a14cc54b8dd7166a14ac298853515ba29446eb4b35857e0af41c1853b07b612f459a8d9517be33a41a88bc5147e34ec16582cd078e27bc4d54ce98a720e0c5518ce9139e3b6423082cd15f60ec469d8a1b05e6316454a8bd294a314bc1c1853b07b612f42998a5107260e5c60e8ed517be33bc5518cbd09522fa2677c38306a233bc53e8bc5147e13dc14e8ad513d9358e2958dd70a6a14e469085310a66358c5278d731dbe34ea6b9c3831ae62eb26b1c52b0a6a14cc2988d630a75348629685310a6614bc6eb85350a56348429e851107b6130c18e8ca9164234d42438d7318da307463e4d218a6214cc2958dd70a6a348415f82bd050e14f426183db1a6a28c418e8e11157e3a5c6184d218a6214cc2958dd70a6a0e0c6904c3198622ea26ebc5310a6a30ac2974bdf85462f7a5c2cb851bad2a266138a8895bb2b747408531152e14ac2978535070614e45e7810d0a5a3b7c5f084c3063a33545918d3b0a7632e415e83e116423b7401881a91a563b0c258853d1d3a022c63a8cc1043203ec4b58a34979f14bc56e85350a563a042988c2b0a720e0c2998d4f179e095c12981a90a5a3b7c5f084c3063a392c29d8cb91a6631341f08edd1d86306256ece810a5614c429a852d063a3b7c29c81a915ba291c15e89bd1a763a444f88d2a95bb14ac591852c9d033a0456e852b1bde2c8c2964e818a723a0455a852a9d0314bc107852b0a6214d41c18e811e1214ec29e85330a222fac77a825904aa14b41438e351ca6291c15e8aa5036a352c5258ecd192631e4261895513b227d44f88aa31db13bd629585350a6214cc1c18e811bde3482740c5310a6a30ac2974f098a5e14c429a8f0918552f3e29781a9006214f429783830a5a3b7c18e84c3164236cc69d8bcf18da10a47404bcf8a5a3b7c6368bcf183a3bd2690cd2117d12a5e29785310a6a30ac54b852b0a5a29547298d8a93d714bc61589eb15912956644852e959314b41c18ac893d70dc429682870a7a0e0c69a83db0986384c5338ba9157e133426889eb14a9348629e85111a422eca6a5c03103523b74043808b1a9604a40b081dc9b1714b429e8d8b1a3938d629e8e53050e14bc6158d731c6a25846ad8aaf15b627c44fa8d91098613b427489a507dd2fae15d8383072a2faa55ac52f006204342968b23156a37ba5d9c53d176631146814c658a5614b4143838308b631944b78abc9b2b14ec25e84ff08b60eec6ca89c51c122eec76c827f13fe285254bc5390a5614d457e8a970a6214d4295852f192214b45298c2b18a614ec5278c791d96388c4fd4c7d98f231f45084d0998f228446848daa93f714b429583830a6e27ec154845b18ca13cc5f78d2f138e2ffa629cc531a29324661582bd085235cc648805916c1294e296852b18ba3b7c18e84851731358e2978c2b070613c46298d6308522eb45298d3b183e35d24fdc53708b627ea54bc539152e14dc2988535147608bc73f4a97952e14ac29885351dda27345608b0a939b3bb4297852b0a6a)) (q (ReplayFast.packedGroup 3 0x14d4296831d1a7a34d45a74c89991237146c38b130a75361e298853519122a5c57e852b0a5a361c59182bd184a37426e2c5391b8a2a5c2958c890a6a14b457e8d3d0a7230940c98bc90a76353c77f8e5f1da5353e29685310a56353c35187250a6a2a5c644831d0a5e14e41c18cb904a6095c57e8c2517921c4c544868d184e393452c8a83151614ec6888cfd0f2a38e46198c4f105a23740c9888b17161da47348e7517ae14ac29882a90a5e2a5c644852d15fa309429a831d070632e47268e991856307469e82bd1d2e2ed452283db08b63b7c62e8287098632f468489f107ea10346d24bd790b62f5c6dc8d1f1b02) (ReplayFast.packedGroup 1 0x14c42978afd199614d257ec53515fa14ac59182bf057a2c642678e130a592c8e2968b230a552bf62988afd191214b46318e009913322454b8ecb0a56)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a000000440000000000000000080008400000410100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a000000440000000000000000080008400000410100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a000000440000000000000000080008400000410100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 58, 82, 87, 103, 174, 178, 205, 207, 218, 235, 250] 0x40008000400a000000440000000000000000080008400000410100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

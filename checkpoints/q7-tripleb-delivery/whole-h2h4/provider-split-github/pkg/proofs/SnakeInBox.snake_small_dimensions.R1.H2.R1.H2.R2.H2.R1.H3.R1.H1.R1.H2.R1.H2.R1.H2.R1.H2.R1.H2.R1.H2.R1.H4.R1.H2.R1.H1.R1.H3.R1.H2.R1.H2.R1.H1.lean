import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0x10815f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac568ab)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23346284d)) (.fork (leaf 0xd619431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1b235c6a8d3)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021842c821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xda1942682d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1d239454869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ee3cc738e3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1bc33847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1101d9)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426811) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc758db)) (.fork (leaf 0x17a2b45588d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x131832))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x13623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1d239c728e3)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5)) (.fork (leaf 0x1822c456891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x15222414809)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1a233c668cb)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc54839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x10716d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1101e9)) (.fork (leaf 0x14224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a163) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x132834))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462855)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10914b) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc2d7e23c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x114195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x10d19b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619431823) (leaf 0x121892))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x105159) (leaf 0x1ee3cc6b8d3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1a433847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c440871)) (.fork (leaf 0x1722d454839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b47586b)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbdd742e6)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6584b)) (.fork (leaf 0xd619c32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x102151) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b44682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8d6a236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x104177) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c53867)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e80c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021842f821) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea394718c5)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1942a845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746688d)) (.fork (leaf 0x1c61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc728e3)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66891)) (.fork (leaf 0xee19c31827) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c48821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346584d)) (.fork (leaf 0xe61ac32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10d1a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac678cb)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1b432863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10e1dd)) (.fork (leaf 0x1021e43b875) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b435865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12781e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10415f) (leaf 0xc357f2fc)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0x10915f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61d439833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f871) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622b45582d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0xe619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x102159) (leaf 0x1be36c6b8d3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbd5732e4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea39462865)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1b432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15a2944682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8569236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f63cc758e3)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc157b2f4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xea1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b43582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da3ac728e3)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x85)) (.fork (leaf 0x1822c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbf57723a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xce19431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d452895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac668cb)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10a16d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x10c177) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3785f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10115f) (leaf 0xc357f23c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0x10c15f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6989b)) (.fork (leaf 0xea1cc32855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x10e1e9)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb956b236)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x105177) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x107147) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b45588b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11e88c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021842c851) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219422825) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45288d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x11018f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11b806)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x15626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346288d)) (.fork (leaf 0xd619431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3b47586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1d432863) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10f1dd)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b435865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc3d802fe)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3c28b0a8a2321745ca88608a172a1c54483848a0b21b443382d489ff2bec2dc886d107113e647784f886cb24bc4948b0a86c70d8c1b282ca89f323cc16a42db85b60b2a27acaf90a52024c0fc44f381da03bc16744ef95422bf2273c88b111e0b320ffcaf904062cdc0ff44db87aa2bc226cc09315f1135e1ad83570595135657883e1099f021406344c785ba102a25ac36106be0b2a19bc337067a0b3a24fcf6f1efd0f8e1f18dc8893b0f8c6e3449b87c6371224cc3e31b85124e1f18dc086870d0c66e448d8686336a233c34319b111961a18cd688c70d0c66a4147828e333a22ac1471999113e0a38cca8893051c6644435828e331a1bdc37b196110ce1bd8cae88630dec656442f86f632aa215c37b19510ea61d48c56884b0ea462a44238752314a210c3a918a10de61bc8c3886ff0dfc614441f86fe309a1d0c3a118350dae1d08c1886cf302c1b3836b17f910461b38bf8881f2bbc2e6440d95d616f2157caed055d04b6574812c81372bb404d405995da0162205c3cd0775102631e8acf0ef5101e578803d018d100e334866b1615029605282ca87fb0bb42fb88950be50fee0728af287c736f40008dbe87bb32cc3488cb487b3065c57a43c3810a01fa1d8c983130a0b321d1cac913f906260c486e080bf2bec186805f06290df630d8afc86f7329417a8ca6828f330c662814715e90dd66598b3119690da666f8ce1069b05dc57a434399a20bec669400b98b6002c1d283a9191a0d0c6248c5718ce002c6478c6d18ed0d0e63f8c7d187e2cac620400b87620f0c1d48c59074a312c1d18c3d06fe30bc1be834d06d20dd41bd834300163df47bd8bbe8017002c5e6434386862f6a1bdc37b17c90dd61ba8bf286d30da4601434d869a304a1bec37d18410f0e62d8c6a876331b463d436786ce2f9c1738be886cf0d9c5f543a9989a0bdc62743a586f20e8c61d4379874a0ea41bc836b06ce30346078c0717f62ff45fb8beb03a22fa21d4c3a118390e961bf8c2a87470e8c1d0837d183d0e8e1bf8c2c874330540018c1686ff308c1768c2486fb0d341bc8c10869b0da41a68c0086d30dd41b48bf086eb0dec1ba8be286f70dec1be8f7b1ef22ef21bec00b17950dee1a18bd886f30d341b58bfe869b0da41a68bee86d30dd41b48be086eb0dd41bc8f791eee2eea1bcc00b17910dd61a18bd686d70d341b38bec869b0da41a68bde86d30da41b58f771eea2ee21b5c00b178d0da61a18bd486cf0d345ee836706d23dcc7b88bb486d3002c5e1436786862f421a6c34d06ce3dd47b98bb686cf002c5e2434d97a60d0e5768bce80172ba45e0400980122dac005434180122da4005433580122d9c005432780122d9400542ff80122d7c005400780122d240054005800a2c6c00342fb800a2c6400342f7800a2c5c0034003800a2c54003400180022c4c00142f580022c4400142ed80022c3c00142e780022c3400142d595de2bac58342cf95da2ba458242cd95d62bbc58142cb95d22bb458042c995c6002a163cae100150b1656d800a85872ad400542c19566002a15fcab100150af6520800a857328fc00542b3947a002a156ca3b00150a9651c800a85232584005428f92be002a144c95d00150a1e3f88006850b1fbc00342838fda001a140c7e9000d09fe3f3800684f71f9400342798fc2001a13ac7b1000509b63d6800284d71eac00142638f52000a12cc7a3001509463d0800a848f1e7c00542418f3a002a117c6af000d08b6356800684571aac003421d8d52001a10dc6a5000d0816318800683fb18a400341f78c4a001a0fac623000d07ce310800683e317c400141ef8bd6000a0f6c5e7000507a62f1800683cf177400341e58bb6001a0f1c5d7000d07862ea800683bb174400341d78b62000a0eac5ad0005074e2d3800283a3168c00141cf800e16840024193800e167c002418d800e166c0024183800e1664002417d800e165c002416780061654000415b8006164c00041598006163c00041578006163400041558006162c00041538012160400541518af200220a7c577001105362b980088297153400441498a8a002209ec4f3001104ce208800882631034004412b8816002208fc40900110476167800482370b3400241198596001208bc2c900090456162800482270b0c002411185820012087c2bf0009043615e800482170a2400040db850e0002061c285000103061418000817f0a0400040bd84f6002205cc15b000902de0ac8004816b055c00240b382aa0012058c153000902be0a88004815b053c00240ab82960012054c1490009029e08f8000814b047400040a3822e000204ec113000102660888000812f02e4002408d816e0012043c0b5000901f6059800480f702c40024079815e001203bc0ad000901d6055800480e302a4002406f814e0012036c07d000101ae03d800080d301dc000406780ea0002032c0710009018e037800480c301b4002405f80d60012028c06900090116033800480870194002404180c6001201fc061000900ae02f8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13de2308afe88af115c57f445d88ba2bfa22dc45b15fd117e22f8afe864f0c9c27b419983322bd2039c00300e519f617a867c83f707ec57c427d800e09f2100c20115f11bd618a8afa86270c4c57d430f861e2bea379c99b15fd1bb64ce8afe8dbb267c57f46d3906a2bea367c34115b9197e41c8afa8cb7239457e465991be2bf22f9c71f15ed16ee4ca8afe81c7038c579457f85da17ca247c65f15e5122632c8af28863196c5794009801215fa211c489091e2c2201ec03d0b762bea1d0c4310846326c64e8c93192231b457880f518fa320c6388c5b0741108e2118c6d18e2316c1d046cd84c20912361ce830baa3a12296cafd0fba14b22a7c54f15fd1576004855d0afd156603280430ab1039e0738af28d7f018c16746878d0e30222c5c58b1e851ac62c58f408847108c64446798cf230d20cbc19718851abe41b8afa8d5b38cc19f8e348d573a0c47a8e848d53024c57e894d15e5045657d830d022a0c3a353c4d707a20f02352c005059d1a8e6d182651b411a866ba8d591aa11a7e719886f1c691a764f489ed14e50c460a2847a813b2bec18a8b1f0621026604e809907b1136e14f8384880f136c20345cb95f208040fc847b00ea17aa02bc0570b962bca34dca150c611446430851108f21f7c57e46618a0a198416a419f833e2bd234cca8114fe2c2a2fcc5f915e20f440634697877e2d4c1dc469391e223b4585468b95fe0a6c241845c8b672bc40678b1f01950e96272816509750dee35a86bb059909961328af8839b07340e582ca86f31af435f82cc86eb0b9c2d9434395fa11ec23981130fbe0aba0a3c0a701b60b2a005c3750d160d0c0a3837f19820dec0058c5b06f2318c6368c74801731b41d28c771916002c651468b86d233aa1baccfd19f61a2c1ba8cec8d170dfc65e8455091a10ce1b48ce886ff10cc345842319160dfc1d28c788d1732842118c8718fa31fc64f8c93165a3242211c37f18da31d21d0c36718bd0dfe1b3837918c90d9e211868b0d260dfc1d0868706cd1a4e33c8c368d17065c62246878d0e2bcc60285cb180d1a1e6028057180d1a166d780071b611a066f680051bdd16666fd85991bf60b846fe459995f61ffc6fe43f58b322bcc75983f51d69166675985991d6919ee33d8aff1e2a28a478b467b9e2a134c78b458b8b163cfc3048f3c8b17162c57f44259ebe0d047b043a99ece00247b443a586f231a41d48197074a31221bcc4250cf619e41bc467b832e311a33ccc311866022c578467795fa377c3ef8de083f307e457c467595fe10542a0467395ee2a14335c68f0e3d066e57a81a9009214aa0cbcc3f012a3102055caf5032e02ac0cd466985aa0bdc16746618f7e20f232ec937126a2c2a32bc00105b2190a327c85910c6171c32782d510e62c2a327c8710c55192655d8a1913fd19165178a0f1405190e14a828a8c672bdc3478af7150a1e1c3924631940a2e744ff462f8e4a2bda316c68f0e4918ae43b82d48c5325bc311ca151405183630686228c4f1fec5098a02869f0d3c312c86f15f5188e40788150775188657f899b1722267230fc61b0ebe15ea30ec71d15ed186e3b187670a0918661a88347059d185e6b28d670ed62bda101c20315f1184e550897914e118464b88973059918363fd83d515f518265498af68c072bec18a805f15fe118422c811b0c05181627980390191180e05982ce8c03043c16745ff89e60b3c2fec03901a117c60a181f88bdf203440982cc80af015c57a45ed95fe106422d85eb8906121416741f395e6196c0f986568bd3265c57f45e79436285450f8aff053e0c32269c4d3143a2bea2f2c1290aed178e57f84850252117a2f0c47d166a11da2efcd65042a359a2eec8b51cb1176e37686e91615176637586f116151536455854c8baf200416645d5920a23fc16a45d39006260c4ff45d18c2a0ec22c2ca330b0917362be8a70805f00bc57845c591c62bf22e0c97d12f60b322decd191a5d16c64a789268b5f23a45b988e281d303a457945ad95ea068459a852a8b573ca41938f2a8b532d0411d45a784be16022cacafd0fba2a842ca45a595e6168e13780ea8b4303ac57940e595e62ca4072437d877a2d6c1dc4095812a0df4579459f9cae39a22cecebf05fe3b022cdcf490b3513c6579826701c90ade27882b6866b0cd47a9459b866a3d422ccc95915f90a8e15187c715fd165e36d821b0db1162655085888b2b15f446f45938f9e239a2c8c389169a0e2a2c7ca03176628022c6cef9090e3bea2c5cf3d0a3a3cfa2c4c7dd11bd0cd67a683351e9d161e45283b08b0b286c3fd85848afb22942be4585959a25e450341f183e20b322c1cafd1292239a2c0c1c3047115f645182cc8343068457a457b90d221ac5854579952a2a74585457788ba2d3422f457395fa239c5d288e08ae335941058d668ab3051427181a28aa3216c5cc88588a9f1f1454189968a9b22a4166454b8ff628022a4c56d12f228122a3c3350a9d025604a8af88a8b0b5c16882ca8a870b5428287cf10c1150657f845908c202cc24182ce85c72bd40a284e307b10b6e17182da8a7f237c13d88e48a7b0514239453b8e0a14de5438a7282732be409c82028a6b1b8c37484f88a672bf43ec88de8a5b2bf4550888d11bd14ae0cd8af48a4f2af45408a2b15b914963af86eb0f4d147e3ae85048a2b) (ReplayFast.packedGroup 6 0x1fa636981e70e051f9e30a857e84ab092412a823e83fb17cc0fe862e8fcb21f443c8b0a8fc72bfc3478a290dd918ae31587650ed21f8a315c7610ed21dac3b2862b16151f8e43d82d48fc3021c03d80cc8f9b07240e3873c8d1b1a344e885ba855b0a3c1568b0a8573070c30442ad855a0ae450047a58a2e1e92083c109020e2c223dbc7b70f9a1c623edc6b70d660b323ecc5b706e91f4e20d841905951f1e1878b4b06251ed657f86dd0dda1f0434682d485071bb414185e88f6725ac4b682cc8f631eec38c47af8efe1ae43bd46618cc22bea3d6c51d0a2e29da3d5c9c113860b52216c42d082a109c57f87a9950a29ca3d3c5010f4b147453947a38d722854504478985ba1e2212dc25b04e22c223d0c0890b211e7e14987088f3b00c40b1802c8f37070c57c4799852e1c2209fc13f0df11e5e0d281a9059d1e5657d829f09a20c323c8c6b9143618c23c7c5170a19136e28e8a8515fe135c1e684da8c13097c125816104891476304851d15fd1a6e35c869a8f1b2a0c4b78a728f1300cc0bc802c8e7f18d42bf473d85de0bc4165473b92ea25dc166473992ea149e3ea8718868324c41a087850a4d033e57880cf164e032239bc08901951a8e72e8e788d0f397473946859c72393a340ce0f1c4519ee7078e288cef1a1433b46699ad635fa302cd6b1b09173e69f8d548b5734fc6ad446388c634ba1b4c3691a1516666788d0a8adf0da4682449399e23412224c41f0d4638ea20fc41f0d02389220fc56f083e11242498dd28adf1664708441f8a72107c39f8d968a73149439e8d808a4b149439d8d6c8a4b149439c8d568a4b149439b8d408a4b118c3438d3088c710d42318d1a896b1e0c00385250dd614143ae87a6886b0da421a8d0687870bb400984b507850da6215836919e5127e00e801b0c0a2bc21fcc31507f101fe1768085038201fa1a3c35110ea21fc1a38668880b1e141a0893714562a3c56e436b95ae1e6a13bcad70b9d017613b805c85f3101417c42b58a720ad204fc539013d0d562b78354843315bc10c412f8ade04ba1b3c36719060dac33d8c9888570d9c215849f1909162e2d5858a8e8b16ac3a247418e821d123c0cef51e0d1de677b8f048eef3bd478247759daa3b9a3b8ced51dc91dbe751849a8edb3a0474a47679cfe3a523b1ce811d251d6e73f8e928eb3395c73547579c5e39123aace311c891d4e7188e468ea3119c70d43e39b160f8a3a7cd8d07c51d366b18d788e9734dc6a5400b8016349a3a4c00b1a490d9e3a4836718c11d2662e8c7287533d5c1d4448d9eaa0ea222acf571eb510ce7aa8f5a86ff0dfc687441186fe3432005c37f001634421d0c41119e90dfe3a48433091a11541d0837f197d1d262088cf88e8f104467b43a99eb20ea219acf4b0669162e79d858a8e8b3ce42c546b19e6e1ac23a1cf350d6116ae78985aa8e833c442d546799e1e19e22cecf0d0cf11276785849c89373ac424d44999d5e12621facead0b3a0fd475c459d8b3a3b12351ce210d03166470644679bb6119a232cdd908c9113e6ea844e8cef37442244599892616643408dcf0cee378a340c6811be116662cc8dfe87c7367c1f1442f9b3a10ba210cd9908411a166ca841e89271cfc24986851b261a8c6d246858d0a36ca39fcd7d0e7b35a439dcd530e7334f439bcd2d0d0f345c231cd03086b0da4677442b992e0daa1b4c67b06d2118c21a8cb7192a10aa1b4c36919c519ee640849f98ba31ba0cbcbf7032d10965fa81968753127c1d484251ec90ea61d48f6c893f127c33d84251ec519ee1d48f6a8b5716ac793867b1e3916ae2d58f308cf319e4792867b1e3519e62d58f2e893b1274791867b1e3112762d58f2c8937126c1fa8ebc89371674764449989320fd475d44998b3a3b1a233c467093219dc6f544998d0237e2233c5991c0d119623284670cee37a2233c6811bed11962cc8e04889f113c23286771bcd11963408df4889f166470144498892113c33b8de4889f1a046f944498b3238021f1c3e308921a8c6d644498d0a36ea217c49d085e1a8c6d5442f8d0a36e2210c49b08421a8c6d444218d0a36da20fc499083e1a8c6d3441f8d0a36d2208c41108ce0e8465d844e88230da4673436b86d61194224842f19710dae1b48ce4832f10840cb8679083e0dac20886868c0300f4578431592aa2bf2145c00115f60c5402f86010515190e00087fb102a190c57d473586822aec56e454b9436152a230ca8515fe2a2414f846082430bd420d812502411cce176809300fd17c657c8aa70be105ee0df82610ad205ec12245e595fe12142f2473180020a5420c828a8e5f25244aa83c08e5b0bd40b7814102411cae5508aa70a7a2be22a4c5690a911c9e132879881d72bcc030804101d508ee11d8b3d047d1c9657b872716e21c920aec2fb090a04ec0d2812902b9039607280e88a7f14fc57e45778aee2bfa05dc2f701751c8e3918af68e431c8457b471f8e4e2bda38ec0070f4d1c6600087b48e2f266457f4713800a1fd22bac3410ae9032e0658af08e23239c57e470d91c22bf2385c8e915f9026e04a809a8e1300041454703907a2bea37dc83b15f5116622c8afe8df30bd4090441385fe104a37bc2ed00fd033e0678af0818f031c57840c981922bc2066c0cd15e10c361868afa805b0b9c016419d833a2bd2185c30b15f5))) (q (q (ReplayFast.packedGroup 6 0x28ae019830c884703c4079842309e523e625f88f8944f2bdc54385fb0c39288e01682ca944335943b48d66943f130457d48db950e236a50ece8f1e023a7c7788499142f137c7704a1189c611ca506c4e308f518fe320863f0599282e14e89e693e3025432c49ef89f22bf2093caf7024e1dfc2f942a392921962150c2a105462bea4f3c38d164e0e1a46dc9e7053e236c57f49e787c20e32025c04b01c9022e0458af093cb1c045438a7c93a3274457a49df950e17ca4eccafb15fe0a7c301419d95ea0674590819e93af2bc401c83e1019927560fe893093a7286c50441f183e22bda4e8c049133b09bc1ec4673933a2be20f8c7010ce5075e0eb827503e1272670f8e3d1c7e1a7c7058680938f14a42988a78938b0f441ae880a938718dc3f349c18a622bf444e8a76838b071457c4079818e01e406449bb950a142c14f8afe93732bec14c86f4936f03c40798b08826f04dc37c49b58d1e285436c494b9dd21ddc3a083350e8e3bc4780859d0e86166c566894a88570d9c215891f18f926c626b8838935f18e435b89a38b921f62441c5650f1920a617d82d4903f0a8457d476f8546257438c47479052207a33bc8830edd1276414849c87eb220c1fa43dd87ba1d1a292c8430ced113e421844e832f0f740cb85251b09119642184648ea3210c3a8441187ba10421d0c3dd07410da60cb83dd06d10dfe1ee837e883f0f744218197083d11260cb83dd10861124727456f832e0f742b7453987ba065c29c4887832e0f742928d7e88c70f740cb8462886b0f740cb843488570f740cb842a86cf0f740cb83668e97002c3a5474190521d022c5c8290b151d1641487448cf320a433c459d905216723bac8870ee91dc644387708933220c24c449b91063a9424d499f910e3b4226fc8871da509ce29784df07e609cc2ad8008933b050c37c44ab8956134c2c7499b82de05cc165499995e20f54022499795fe0b3c2f5829b08b526560a2820093271a8469c8d428ed31da43b282d4931f12e4784498d819a2c740654899912e226416643479c660d1c71a498b95f600cc3e3498995f60cf401c8312930315b4565823a92ff0b6416f82ca92ef0f442c844c78ad2131a4a0c73b12820b324bac19707ba3404231497386720cec584496d9292249a45ec8bd15f9170e2e185b506e925ae57a825f12cb05140cf49638e022be40e2825f048525863568e271c12384a375c6eb1a25257e19a87430b36252a4aec7f70ffa0b324adca1b106925663fd8a0292af284c50349558efe2bda4a0caff15061ef42f44749862a25241be400b87ba1d244aa8cff12a2250400549558822002a4a8c1ad19d9221e76589871d990f761ee8af6905320a457a4197832e2bc2421c843110e2bea441c88315e1252e7ae83a892830e841bf493f80e201bc065493d95e2092c01880c6927713842394933849e10942f9436f86e60dbc063493193a2273c16a44ed89da138c500492582ea05dc4ff468d8d1a2bfa490c4ed09c6281a48fcc9301ea324248dc04f129e2bca48cc3d10789245e31b863b05991ed6166837b0d060792381c0310059011e57f8afb05aa1ed43e082870e0500be01780470059245627184ba9227134c57f491189a60dec2c7490f95ea0514430886300ae13b41ec490d852e2422485caf500a62bd4275814502e60f62484c2ab0e11199608e839f059d1436287850c8cc719943318b0a8df71bec38149078a521432480c09300fd23f62f58081811e020247cc4bd161120fe12f883e907b0fac43b41f78cb220f438581f705a923de04a81f891d7163478048e985be0b6445648e79dda3bf2472cd1303763452471cd010925238626688de8a8f206c28c854691bf146c2ba48dd95ee1c845bd872286cf31b41b348db950a2bda46cc03d018d10963478af6832f109401e819691af344c3738d1491ab3be44e88efa808b032c02280c6835b344c0d68d1491a3185416645af8b5e2bf2467c5310a5221ca463c477169e11ea461caf7049e214c344822b0dbd230634486e70dbd22f6479860f0cb522ee43687f48f73260c3dc48b7943627fa459caf70d121e0c31747b98f721c62458c4ed15e922be0fd847b090217ac23f8209161122b60df81c1059502ee04880ba915321745c9885e9143171c42e48958496058411e48918092066240fcee90b1a1ddc7788f01103d221e6e582a31b99221614b82ca91073a9c1f38ea89037120440d48818e1607dc32c487d8f8a268243dcd650eca359a43bc24d04922c2233fc67f0cf921ce53b8bb314e91bee5b686fa8c5b093c3168af690e3022c063485395ee093c344862e81ff324c64880ff020a0b3a10ec21d0c5d21264248af284d309a42748008909f1374584484984ce038a423ce7b1d1d020604086f6908b3a3c74f48439b960a846e6483f82ea08e23cec0530f3907361ea83bb05be0b640e6483d95fa1f3c385828510c520ee28282d50f9e218a41cc3d10775079636c81e50dbd20de5078a19161520d61bd89fe90673b847788f00905b0e6416748299e3e13b4790481f8e82167419a87430866166c246481b88fe2c2240ac7d50f7625c438c481184d22c22405c3bf16aa0eea400cd431ab11fd657d85b914361abe3578b8d0cbd1fce2fd88c88fe311fc26e847a8fdf2bf427c82d50f9e1c2a3f6c3d1077d1fae57d8a130f8a) (ReplayFast.packedGroup 6 0x22a228fc61f0a3e15ea01ac0351651112634885f2826b04d437c441f96fe2e2462d841f0d0a2e34224495f97161d144af4609915a18225caca150d7227fa5c8cb1d08e90e8e45884e307452e3e5bf8c5b0ade16f44a884628c0b1814210411d942625bc4ff40b9823a02e4167403f807e01842d64b8d8d7a387a5c5cf4512823d1a5c4ce4906ba392a350cd5f0d412e16565897914f11e9628b851d0f4a2ec453b421d845e08725c1c21315f12e06092813e96ff34a40e28d2a932735446ae899296f30f541dd4b7580c20b3a5b9c56d0aca29ea2efce8f0bbd2dc650b8ef094570f845154b5f9a722d7a5b3c3e116cd2dae3408b698cd214925b3c039062d2d966b2820f1acd2d8e0b0824b12c52d7e6a1883296bb2bc404483e113192d5e1e08b57077d2d6e4468afc8ce315a441f466f99263244338866f16152d661f883bc96ab0fc41e04b5398b62bcc63f891f08692d46166889b0e312d36453889d079a0f02215cc5b08552c566a28d59162920264cf8e2a8bbf2a4c2ef48039006202416646ff8dfa1bfc16643d387d20f2c1de43c987920f4a5a4caff059e0a742a046199c66186471a4b47884235bc6c14b459c6620a471a4b43816a0b3a5a0cb4114e101f61c2807d07192ba60a1812088432ba4210452595d21492217cae9085d1d3e574874e87c72ba41f1441f95d2107a224cae908912d065c38a7a96772bfc3e98b358bd615da599c08b0afe1c1c57b4b31898212ea596c7df10c52cae12f82389653013c0164b278ac620fa591caf1006e033a449ca87111a29d229bc8930a6d2126579805510912c865678b1f913a29c2330cafb0a0a19842dc86ae963b125424b82ce96371da457b4b199a261bbc68a487b90f62bda58bce3310fe38d258acd711a72173a51fc1e5147e1b7a589c6e116da1b7a348c69115ed2c4657b85f70e0e17ca587c8bd0fdd2c3600282d4915f22bc24940b3816613da583c14514212c164588a330a792c0e0bb85a694ab024452a43fd8e0e0ff2580c7050e0e0b32577c8a714e12bb628e851714f1134e2698a1515fd2bae57a825f02ea0b8a574cd910f0e363a1bfc37f1a023422573caf7150a17ca572c56115c70d6441c4ae18b762ea42f446678cce19b416a4adf8ad20df227dc51d09f629e256ec7d50b920b3256dc10d02220e2a08bc11d022e0e2a267caf1099e0b2a384c2a70e112b663bf89b48e2f1f7c15588588a7b14a429e463995fe1c5c5c786ec8c6b18d431c82cc835706ac0d38b0895af2bf432c8ba10e19248e49182e10775281e5038b8113f92b5657d83cd053e017a569c03f00c20662566cf01158f39ec7788e8f1526285a562c24b0b5316a411e43d787ae2bea299cafd114614ca3efc7df15f9229e4538afc87a70f4c5844abd9dfa19e241aca1510691d363a68d5d1aa12ae657f8a850bd12ade4968893124d2ad657b8a8503f9297e31a8639076122be63e8c5b06cd210e404886b145e1dd62e488a88ee322bc57c44df94be2bfa24dc49b09bd113e24d8770884310842274411882234821bfc37f1a45137e26f877488cf137c77143f587ea3a1c74e446588ca210c2338e1c946f119470c499f88ca385a1fac3f5133d12667508498831318040c449418a622be23c3c78715ed207e0ad8a368edf059c4c185ef0ede207c38c40bb804202ea488c94115fd230e12588c2921b130448844db950e136a172c2e506ae243246dc51d11b5220e2b68882938314a44e04ab395f214c44ca424f8496093c21286de9387092c12784250db11ee640187b8839b2d0c0e6481590062052470c4c109a61ae431842b98aca0ae23f1c4c10fc51ce645187388e7f1bfc2fb873e862314a418843c3801a0f0a381c04f0e05227e44f89c2905321d430c887f10511abe3578afa87bf0f7c470411b821e046c23a467d8dfa1a0c359867c95631bfc30385f50e7d1f1e3e38afa8ee707141a6877304711f261508aeb0f911bae3758d148b330f742cc47378e6e2bc2557caf30122039a556c7070e0a2aae40c881705992aa65508a7a954f0c544a483be954b13342648b0895072bfc541828295472a1c53b4a9f8e0229ca54dc7c51522232254cc6830be52a5e3e28afa95273a7c24c453b930a14ea110c22107752a36029802c95132bc401980cc94df180406648418b6e2104357433b86761bd2534c077012e29a40ff8af904be2bd2534caf900ee025c57e81c3038a2d0457b888d150e21cc29881fb028a2bd2532c2e711591b3e54786ce94bf116c27b869109a61b6252cc1c3120d1ffe3ff8afe94af0fc41e240e995e6039c59080e88cef19dc3b84a399c16384a381c1630e0525f64be8a391611295657980e716461682529c96714661e8a528ce8b1497267c74d83f49493344c2ec8d149487344c0de8d1494832bcc02a84f0947f08b416a4a3d9d060e7c7424a3b8042007c07f8af0908b39ec4228498947338cc1a78e34946f18443de871892fb38d4719834b100f1a7c57d46bd9c662d6471a45d7900e175a0b5c6bd12fa27f207ac0f515e105a60b4816b059526364c68af08fff1a3c50a85e885c30b843ff8afa8207206c07e81030bd5046608c82ce906735646b7442b95e231b421545df8b3a137c41945718bbe15c458440bb89e602ea516c473022611ea44dc89b113e0b32484c29305a22422511c0331445)) (q (ReplayFast.packedGroup 6 0x95e12b8810976323040cc4a5391e2294a122c87704892dde57b86890dbe08ac3924537947e1bb2218c701159e14da201c701150e2ec20f9c43103e6100a244c48f16ee1222623c81b08f1311604a8710988705145064c4182ea15a425d4c3f83660b3a61ecaff187728544b785e8987302543ef871094a723b427c85b914a52a8e3808aa2835f06bc5844c37828a11e25e2c26f05c5123639286df03ca1232473cee90b1a239a54cc6fd1531139e2738bc482e305e40b840ad815a02dc0ce46fb8df62bea61ac6e50d2530ce57c826f185130c64718c2f92a22f5a616c13b08f130ae09d8a0c94a7176c36d49bd95a226f24dfc3ef0779170e2e182cc937b203c52947e38f561f8a201c9bd137e100a614caf90a52309e0a281f8932b2be42948994906720cc3df43a5898a0e92471c59911c628aa612c7df0cb1295657980ed14a91a5609d8485118d19fe34a867e82e305c41654c23911a2bf25d8ca77176229ca557caf301da2aba610c3d512fe1cba60fcd6f085d30260ae82ce860f0c0c18383ba881f267c604427784ee103a5a9caf118da2d4a60ece410eb12a5e34f8e0a8da72a5c36943cd9c3e1a7c5e143cb87960fac1df43a989ae0f3219ac3350751306e4028ad11401171632d8b930b893066568863d151d305e6a88196982b10bc23245b18c7a16c224cce8b093105b60b68ac4982728dc7154c119d1a1262399c1c90e651fce47987f2981f08ac16a4007800e1f92246c22b09f110ce219848c981b16f42e786848ccf324c3338c9092e325c42934c0b86ce124a604ce2b17eb39045ce4ba39cda1a1a5c5c359079b0f341dd40c780760f5406341079926041c6484b17901a2e2a340cbd317462c5c3408a2116d12f764db898c97ab1f543dc4b9b9cfa3a3a27ac1c909e91d3e479871089eb2be413784f488cb1d3c23243e387c611923a8c74f0ea111561f18750866b0cd422a4433866a10ca3accb9b0eb12e865cd8e66973b2e6c732441188222e821bfc37f174110be6c4842e9457347c5ce49af8ff22f7226fcb2f09bd222e3fd8bd48c3728cc30d45279116149a40fca2b15f51dbe0ac881e82b7056c3b740bb803e02ea48dc41502ca130c48a47a7930e1e9a179c2e105e510de4c38436912f0c54013891b06f90626348818885cb106417247fd8ffa26ba3dcc8970f71016602b8058855f1f7c157412d8d2204b205cc097017114965fa85248bbf39ec2ef40e7936e0fac0734c078df22f12602c92d12d9300e57989b701cd012e57980ef00952f9e6498c9117ce03fa01ac2df0069221e0e381c912fd058e4438524806b058c01a44a189423be2600cad1101e27f25ffc1f900ea08025fecd6f0c092c566a88b14884339b473b4197832e10825fdc75f05a92fe657f8a130f8a17a25ddc7dd17752ee61e884d710152a3e4a68a8e8c2f35946b3861717712fde2de85aa97eb34e44434bf39602224a5f8c96715fd2e8e71f8ba297d70ec45f54747942e1d1a0a6c987082e2faa0a4c14d02922c22102c20511912fbe1e683c097b71d6c73d8bda979f324c6488bcf01fd2cbe57f84f7165e116a5c0c15f17012fb601d84d107aa25fc18b4beb95962a7a5f4c56d0aca2a1c53946698cd214925f3c0050ccd2f966b2862b1acd2eb66b28d67041f083c5d64be384de038a109cd651ace2884109820f0d4901a603480c697c301241fd4b7f88ce3bc2207c057081d19a63588668939338cc71a8b1716fd1af65d186bd13912f7e7138bd297bb253c48b8ab6974f0a1c5d341018202040a5edce8f0cee2a4c50b894a97b3361c2174b1d9df22c7477d411980ca04625ebcd1d17392eae5008bab13f92f561708bc097a738f45d14bd1950e1c1c5394bcf85f6199a201c4030f5512862508efa96d716f46a246b18b7a173a2cdc6b10b351a165b58684979b19a42928681168a1a125e5ce7714a11efe6c184208a732c0429b44a38a721492250c4a109460b3a313c9670c4d1c4e27c883b05aa14145c987bf0e252f2631a82cd0b920dd230dc979159616fe35c89d28a3f186c28f427784ee16fa5e3c77f15ed2a3e4968805124d2a2e5478a8b16152f16166873f8c2a1cfa4f2c97915962a844f24bc38d021a125e0cafb07aa0c325dfc7c313412ef65648536953f2a1c54f4bbb8bde1be2335caf7152219aa5c1cd651706359a4e9c7fb13a52c3e57e8953161d112627b845d0a3a11223e8c7d110ea216a5dcc76116152ede3ad8676976b13e438845278f7a149a55ec777142e2af25d6cb83059d2ea650987fb14112af67788edd1e023bb455e895e974f09fc5b74b8b8f7a1ce2298c5310a5229ea5c4c94d124d27e617b82d493e727cc4fc8a728a43007c414450d8a4214325b7c85f16de218a5bfc87505a91d0e12b823c87932bec1e48b090dea04ac1e245138e86166a09ec13d07922c2409583bc8a1f143c2898b0892972e2c4a5497596fe316c4ba474797161d1a342cb890d09065e62d8b7f032d1d665c487588b3f2e242cf436998b60da22b7cc5b0add14e662d8b7f0a71221e62d8b7f110d118e62d8b7f08c510d662d843486cf316c1b345bd96fe16f23a5cb7f0e95002e5bf800b1a6e353219acb8b0669166e5c5859a97472e247294ba196fe34d25cecb7f1a652e6e5c48e54973302440fd4b9792a6171c41d46f992a6172442c461f80ae) (ReplayFast.packedGroup 6 0x30c64b47e98bae318a0cbc463032d1f361bc8c5c88c7118c62d47a180222a323cec889151d1d1e4a48caa8e7f05545dd41f192aa07c2359cc8715fd1a365e28af48ceb1acc579463591122a0a063c0c715e1173644689e48ab729e45d28a7286c30d8464442d185a23212244c48915e50bae175879c8a03223c39f44fb905a3a0a277c56105ba2e2a0b3c15902ce2a842e644a9803a006447244a78046007c472447d95ea05844b543db84ca07e21e7c0bf01b611ca1d3caff1db21d1a052c69914ed00a606d802901490e26260805e870f0bec36142ef833e32545a1429989de1c2a149c1e518d1094e23e8b3708f105b62b4816c81ab0de416688030c6a1f62023cf09114e227402382e90c022bc2023caf515f222744538f09008e03543008af081ab3c2417782f1115a19c2023caf915ea0514784825f09c60e241498afb11462234453889d174a229457b80470efe286c1bc8af51e12035412982f7070e0bdc3bf829315f6286c38088a511460de4565889d174a229c78485b70afa0ec457886830dbe328c63281bb059e0a646458aff15da19d21c3cad90db2313c57f8691082a17ac2bb84a9094e0eea129c8a3114a0de457b888d114e22745d28293008e2bec50d877f04a61fec46080d515f22bd412f8f0915e232ac2a1898f070d0e260ba819e870f015c17142538f6a16d40d3c6ef0db503561e88af0808f1c041bc8acb15f22bd40a28afb0ff63c240b28ca70352069c271825f008e2be47848af502ca0b8c02b84e306f22b2c0a280d50a3a25bc5d484fb14f228cc280850317fe316206acaff15da105428d89e912f22bc41e88cab0aa21f7c2398c370a5e206c2f583930f41011e06a896f14262ea45428a3314f2271c2b08427120e0c443e68c59078e01bc48d82f707120e1c1ed82a10fd21a3402340d595f23c2457a816505c6015c3fd80d514661f7442c8af107a232aa06acaf503523c2457f84c3034a10545a48af9034e094c297852301aa2bc2129c41509c611ec1e3806f0b22094c2ad891b074e0022037c07b00de07ea1e3c09700ee07ea129c3cf078e206a06ac4c307a202242c883930356094c06a4cab862a2d5a654c29d165d329e7848af502ca138c4b54ca585420e1246fc2b7055d20b67428a3d105918062b48838861f0fe415a83fe8527227478482dd114e15a45bc8af084fb1804187419b815e09f2081caff011602242f5844882030a4c1c240d995ea099c0cd40d78206040407d85ea81ab154c46f40ab81da035406c80d701a602aa4c7cf09096e263c41c4ca39e1212a42538838994303b439b4c9f898e2bea64ec11715b611e264dc3d1010a0e12627c1a9189d326613088ad04712eee5198bba9833222460c4b4f918e2d3c64a85ea992f0a5c05f828a945325e45144c95833e01041ec4c8f8bd617825d7cbaf14012ce659c8198871b01f408c838c991b1c045428a7499172bdc3808af70d1e1dfc55a4c89810a1cca0f8c08b03e1321e3478a850dd932161558730850b261c4b7865715fd09ee13d828510b522de35c88b6990739f43b686770eee1d0419a85130b3a3c047788a17152610862108e908cd719ac57b4a29959228cc4078a06922728a4489452b9d0a3a0c3c18785190102ae055852b01d60b3a640c8fb12062c2a4dcc10f13712e265c482ce851b0a34384429b95fe0b3c14d854098f72bc401c80ef019130ae16785eb185531e64f885a098ef3a345254ab995f209bc55945f3811625542f946b384de295214cc2a105320a743598ab893bf022c4ef8af68d671acc57f4c7595ea1e5c167813b033931ce02b885898e31a3c55c4c6f98aa0b3a635c0891319180e042898c842301f43014209817608241088b08956f1fe455b4c6983fa087416a4baf975e27fa330cafb0ff21982633caf107c201e2546c99b1519312e57a8161189530c61ee8af51a0234246184c6583662bd2631c2cd122e1f62630caf110ee033a62fc17512b524e614f838e87af24e41eb43b980d60ee262ec5ef1791316e21583dd1a122f5c58a495f8b3a257a52bc3d114ad316657a819f145a1e5a4aeca1513fd212657983f11091149e4ae85268e4717ec3914c579aa2058a5f1caf301262f8a2b7caf318fe247c2b743cd9c120f324afcacb12bd0f6e1ed8af0987f15345648a7291cb344c68a8af511ca30fa62ac0a9015e0672629caf300aa099c1f883fa98a307145958af8989f06ec36d4c23915a2caa602c7dd12a621625fcc7d30bc124462ab855f161109761ac8aee81ef2bcc2f5881b0092097407b83fa874b0ba4565891115ee0e944c38a9f111a2bf21d2c91115ee2b2c1d28c2308050e961d2891115ee2b2c6118aa3128205d42728af904be051458382e30556013402988ad0b952e262f582a908f92b96032819895071fe4602491991122e22488c91115e102ce0598458922324441ac856115e60fc448c4a1f918214aa488ca1f0ac20e9420e84e502ea244457e4a1f95ca2bc2488c8890976306450f46b3944a2bea1d2caf715960e9457f8c230e021e321d2caf70efe2bfc548868f16220e9435b86b3142a24421d2caf715fe1dfc0f885fb15221a3c2b18a15084e2bfc4b78bf91506188457d83a5147d29ee5398a7b038a2aca26cc4d903f13136155872a989706ac0cf4c498f2e068a335c5f70cd5204646b8b1905a9)))) (q (q (ReplayFast.packedGroup 6 0x22de45b8afa97f72bec14f881e97532bdc3bf86890e4a08ac3704b0595e601545f145a587c226ec1c282a1053e1ffa047c0490b49020e041808f06b6070437b40098a5e0022130caf304c229524f2cb0515e906ee57a81bb1121253e57a825f038605d45d4489195ea09bc448487b8c7a2b3c4a747a3807a00ec36c46bd8b721b6a0b1cb6902c621ec3d146a39cb21a8c4f246038c062bc20f1c1e310b1125677c8efb139e12543be46218d7a2f4a10dc21b045a18825f8c9830c61102e009800d09ae102a080c08b0bee0f840804bdf95ea0154275899c8c47259c3114bc79756000c3324bc58d222f1c3704bbb811623725d5c5d515f92ba61cb8391035512ee16e85610975207640e882710b91f6e4568ae9059505660ac8155144a16dc3ed4ba995ea2be42718074847f1e1c3bf823e8ad710cc2b5833481eb324c07a8c90923b0b8448e83c08abb073c58d44e184c213841fb852f0ab92a8e4468aa296732ce41ec4b7d812e01ec1c544d9928213625acc3d505a62d625bac1911a02344c36e4a7993262f622c3c51d14f2161c43948ab93362caa199c057066615422c1c0950b05038e5798b1718e6038a1c3c8ab0be9044e1c384fa80eb2bd4188853d022601d2411c8231d050a8e57e87dd05452d6e154848304a51d566a88d588ea71d4c3aa8b8d1c552c7e2158492939b05144e6483b8ff620ea58bc05507e2038a4cecaf5028a267236ecd0917ad0b164bf83d507750afe36e8afe85130b1414482bf16151afe5ad8530826f106c09b4115810a1bda064c0c9022a1afa573caf3058603a2570c41714b12a665708afe87130e2457d446f9cc224142374a7d8726104a4fccd5d1ae51846308895c92d3387c34f8bde88db036463a446988d211b41ec477d963227e2237cb4517a511ae235846e83e707cc57944098efa10223f1c96915ee322c54287e294e701340d481a280eb2be40a28c95132a30a403a86cc94e32be40a28c2903f2250453849df828a015c37982e3175527364e68af483c7078c43149cd89d60f624e5caf70e0218ba4abc4d7121124d63e082d4910722c44fe46f380ae22c41ec46dd8dba2df437948719a72305a412cb651691208e6408e848feb14641c647eb8bde2a0a3d8ca3318011e8e5b28be68d4b2d943528a208f2b325416740879436021a394c82510461b6209bc123026d1c8626089148df706d458446d389a6130450246b780a20c4a346c8a50fcd1a064c283b10afa1f9a32ec51d0a2e156a302c1b30db50e6e57d83e100761e52057c51907360e0a054c0af015207ea0cbc9751a72173c21588e3162a2bdc30281971706288400288e489732a6457b44918a6a30d2204c78b0811122e294842395f205142e54135824604d21b7c81906e90b1e51285ba8587108c2458491136d0b06402811c857b389c143cbd30d0238d212ccb830d6d05e657a8179009e1a32128c47b15fa250458f420595fa2bec10281c50e021c1c382825115e2200c12c82870b6e2c5c5804287938608ec57a42598ad215b408e425186f62c5c57e420595f61fec102422f86b21e3a102cafb150a2bc410283d7125a24dc49a822f15f608145428b25058e1f144b784ff0f8a1a3c4d082bd050e0b04128868f0bf61c82128c2d5139a22cc32e422f8d5e1fd43698a85164a2bc416387c50d1e25bc4d082c3045e0dbc117803d12de2c9434782510ebe096416a827f0f6212e4335837a89732b644388ae686df2c2c4e582a505aa2be42fd888315e200f449988d906de07c44ef88390b521b2425c858e8da700f4347862d10e21c82160c2bd050e0b0c1178bfb0cb908165428b2515f60b1c3e2868f12de26843f586d30df60a1c160822f05aa17ec10242c18f8a2a14347896f13422c94160808b15e20f4431688d8858f25bc5618a7d14e60b1c57c89570f4628242b08b0315e90b0615e88c90e520b041488514964b223457e46b794422be40018b65059d175e0aa85d70d6d021e4028086816f02dc5ba47a180661e820fdcaf5033e2c940d040878d722b445d7407180e2021c0fd49f991ae27e447249bf95ea13a40a28ad2902f0b4c4df4539902e206429c4ba38d720d345958af497170d3435c8af504be090a35fc0790d7e1f1a2bac24d0ae9049657f8125083611725a1c96f16852d7657880ed16b917162e28afc96931b0c00184fa8d9b0bbc09d82ce82f715a4366817b03821cf44d8444995fe0a74241844896872a142ad4a1387a225524e3c5e5138d1c0e17887028ab30b7462041a5944a284a01bc1a9009203bc01b855900e5062e0d28129031529e628e84fd14f126a64d48ee8967f21b44504b3795fe1a3c50a828295db2bc406580cd007a270a56cca15049d2ade4cd85a69553134c5d78a0909822fc2547cab30cb12a362538346950725e451989fc84fb2bec42c886506ea0cfc13e4509838a1422237c46f07b1284e6388afe90eb2a845548b8714e11a065e9868110ea38ca2cbc7870496165a4f2cba31d191f66456883e8a13142453846b78d6e1f624b8c80d12e1271e57f82cf0bd632a23edc7db0db1263e56583b1116d253e4a78ab692cb09bc02a81a292ab2bc42798c6b059d225e02b889710b1223e57d82dd15a9181e57a84e312c917d62fa86070afd20b60b2891488231044689837f074233b459f8d14881b2bc401e840c8187) (q (ReplayFast.packedGroup 6 0x257a60acd590a1d2f363488b12862f0a7c18b433f867e1f1a163c2c715fd0f9e04583e6909f15944274bc9884e158457c8529038608ba07ac0f5083d2f160ba8914977f2da462e8524818f031c57847098596135c38448078f761ce2262c4c50975186630c88068eb330745c68758977b2bec167833716bf0f545af4bb5853e0b7c40f4ba18efa1ac25cfcbf512ae2e365c68e2697232bcc1f8804a805701440158198971f257457f45a395e6024c02a84f30b452ce60af82ca95af0ba42728c40939707140e18bbd15ed26b657a817512d60104575484591622bd4137814500922112483c9ad172122de17082d3116d221e2158a2b1a022c7a427c26704710d8e2b283628bc7178c14d484596722bd2287cd390a1d1efe3588bfc8e673404605450f8f7e3544358450d89d2213a08bc11715b611d2212c25917990d8e2128ad70a5225fc17682df06c60b744438ba30d362bfc20b890715ee1434341850f110e25fc5cf8af48a1f2bcc2878af5028a097c42280671851143e56582e1116212bc4fe86d113062f22286c42515ee1dfc28e897f05be0d8c16e869b15fe2b5c20b8529110e272c042873315e6143413287930f162bd44ca81450fe2082c3b58845095e13a441b82ff0a1d143638082dd1596105c294888705c22bd43bd814504be297c4fe88b10a19211620b850d8b9601d41138998884b2bd415c8565110e08ec3c38af716060b741708425174222c457a825f05b215944438ad7028a0b7c1b183d505a62bf455382550a5225fc0408b8f082e143442289e506860c443ef82b10bd6121410c80031852080410b80950aba2ed25d0caf50aca2c0c44382df06c614a416e82e10c522bfc20b878e884b2bfc2128a85142a25bc0f2828313fe1bb45358c68973f024c6194ad78aca0b7456b8aff1466221c1708b9d9746188a56bc2df06c625fc44383d5171e2bd412f856515fa1f745538aa115ae02546144b8f853e145c64d47ab96ee07f416a87ab177d2d7e01c87c6834f16e40d345858ad216125a5cb6911ca1ac258bca4b16923a2a58ac57d10e928de4568b8a9287250c495892692771ac44a885ce885310a4155893a8e9f2bf4307874e90fb289443e49df90e2264a4cfcafd12a62b5a4bac0570331117e22f8b4b08b509460a2831104a1149e4a0852919190b3629382cc92db382c57d8bf512ae0d1c71384a716ca384c5b5883286cf0d9c5158d0118151d2e3a58c848b0f20bc438874d1326321a27ec4fd0b0d0da6632836892af390c5ce494f9c862e823acce430eb1238e7208ba08ea728dc3a9489b946e38b244bc99f0ea510be6b8842e8f7f35c43df44118822351a005c41100150dfe1bf8d4690e30dfc6a4482f86fe002a2d5c9750b55173e4ba85ce8b3325d46a2442b885616621eec42b07b90d9e1b385988fb7277c57a407580ea2be2231c46310e11b363668af481870304061416982d21f6a3d0c01712ad1c8620a87208e7f014c44b46a5929e2be2094c12917891a8658b8af2870f18dc1c345d799422bc229ccb9f0a710b5e44e89c4834b069457f415f85ae1e820abc1570bad04860af8120895f0b84257433391620cca284c9870a111a2e0ab873e8abb060c2ae42a3812a0a8a336c94d1136249a2dec831105e1b622c4c7f912d9124e2c48afc87c70f8c57a8493130e25bc57f84c109c61562249c3e309261ae457c816d0856238a249caf909260f8c0b6842b11c5124e57c83e318d6382c2158c310cda34042088d4918b6264c60a8c7905ba2bd44588493150a2bfc26084151881124e2158c3115ea34e46a18acb0e0234046a88d591ade31742de849319da0ae42ad8afc8cdb34042088c5b0d422c5460a43e39a0210442158c3118b632ac1f18acb18d6382c50d86b90ba61dfc3808d01082231b42158c3118b62bd4336891f171e31fc352898712de297c4c2877b15f23544638865508ca03542178ca907aa127c64883090f461a443458bad16bd324652f870102aa17e43408afc8d4b2b2c3c8466d98da340457a8af318fa2e3c6498c91147619b40828d01082210ac6188c5b15f2354463886a508ca10bc6b78d591a72350a655c6a108ca2c542174ca9849633b469c84931a8616f46ac8c5d1add0f8e6808411085630c46a48c5b1af60f8c5ec8992994f342462e8bd699471ae41a68ba30b52326447483570441325e36386c119da34541d086dc9917147446740bb878e02ea644c68b0f2d32163a68c8491c735ec1ee837f19da238c62d8d4907c62f644c94c8797b20f8a642ca7907c5050e57c835706b6135c3e988ad0286172a63aca1b18e931e656589d298eb2b2440289fe98e335244c94c6b98d60dfc21583dc98d7002c69c8d470e9a1d446358992965300cc0b982df165131ae2158c30941328bc5044c6586ce0f72350cd491a8a1a8234dcacb12de1a6a631c3b10ada18c262ecb8309522c643524c5b801635243a6418b89a2062a627caf318fe247c1b44c378e7e17bc51985c113f930d620a8b5a85332bf43ee8298908b223457e412182820482063c24b018d0f361e68afa8ec7387c7138620874f3b643b18677108a0e9a257c8b1095e163a2c9c59315f926fe04a89410b8909c606b8af515f209c40a289bf00e217aa071caf304de038a1f3caf107ce032a60bcaf307e22c120fbc1e303ed30061fd831518f1) (ReplayFast.packedGroup 6 0x3e40e38af315f22bf43bf868f02b207745488501074a254c15f87b30fba21f4166867d045e269c2a842bf95fa14043bf868f02b21cec29341dd95fa10345e481dd01f21dfc3478159144a2a1454c87bb0dfe15d2115cb1303ca303a0eecaf915fa138c115840d07a20d6429483110f1e11440ee422b81f22be457e840d0e022894347877f150a18bc0fe86b916260794115893509c61a3c542831113aa0b1a07ccafb098a2bf420682bf074a071c5798afd0a6e12fc37e868b01f112fe15f8537142a1a3c3bf8a9112ce1ae425f453795f60b7450a868f0efe2bf40e38af3057e0e944a9850115220f5457c84e30d7214f418887a30fbe1f8c2dd86fd111a1d3c2f7853713d208bc42c45bb857e2a443478afb05ba285457c84e306220f543bf86b90f461f8c2dd89bc8fc72bec2608451061916ee3e189cf0b750afe57d84c515fa103457d868f150a201c16e8a150efe0afc54c82a10d721e8c0f287e31781201e1ac83d50e0217cc40342bf95f22a141ac868f0efe2bec1ea84e30e021ae41888a150be607940fe8807126225bc15f454f92a62182293cafd111a1a3c54885270a9d26f60f281fd16ee0b520e3cafd038e10323a3c5231885071e0e382b915f1131657e84c50819071e57e81c7081913be4a08c2504a5071e347877f0e020f4457e835914ae2a140fe862f0e8e071c3fd8a250d722c5a0e3c17506b2295c57c8afb09de26f40e3403782ca09bc01b4cb191820672601c09518050cde19b8973011202ba58bcb1303ca08ac11785428fb7235c3be81930a8513d657c814509e907260ce81a1116231ca07ace1f1c1603d20e3cafb084e138c29e83110a5205145168563038d02b64e880ad059d071e57e89490fbe09bc0a284e3101e274405687db059e216417b809113d230cc3bf81c9038e0b6c3908a850a6d0afe15f86ec81eb03d446b8b1683d307a436b4bef8bd614425c0c1bf08362e025dbc4190fa62e3645684d892bf0b4c5f7491b9c3e31fc5798b8d01e91eae04280d08aeb259c65844bf83ca1eaa178c56912360bc430444a19db21d4444b88090b3e2edc25043e5897e146c1f2857489433b6457f86190942257a330c4c10ab1095e57d8a1b0cc1091612b8244997f01c439b4abd80161d3469c84108e671ccc60a440f9c122bec70f869f081d24b67478e13152625a47308abc8cc32bec4968660997b2bcc48f8c7f0ade24ea5d0cba116d12f2e709896885c7015c1714abd97962af249bc9370d9d2e365e1818316ca0d1a0f8c8d7163207c2509c4351275253e4718b8d129d0066010801f0032284c5784b23807e2c8a5aec2d91979271e57f84d116ba271a281ce1f1826140a65ec03b09a20a545e04a598aca29621cdc2e10ff60e6a65dc20f11b92f6e57f858d1db2387c78487531826140c2cf8bda99732da465bce151c4e18820c5c24b0076062a0cbc19708c5102638084088307359c2ae8d648047008c010861882fb05f40c189c8839f064c0e789c8995b006400d8618832f2c640cb454f944a153a638c0c10e55153e43e854f090e10546214c2f888210fc64d442d94ee10b44a08a2c961b2bcc07282730585140e5fa8a97173d08be1178afd081b1c046564277985e221a0f8cb0d11c9077628181f1070907460ee81d0845f08bc0e18af883b3359410981d9011d058e6368b1f15e21ac40b141d183a209dc2064b95993625fa117cb9506b208bc6388afa898b138c2624b9580ae203c5688af912de2bac5ca44c5884e131265ac9b7180108be57c8529045e25bc5428cb515f20ae45784cb58efe1a3c3ff81590f7632d2117c417045d32d637f8cb099672b4431f863499631dfc34781fd0a6d295e1748a56995f18e41418c68898b059426244bb89c6130425d4c4997fe312229bcaff0d7228543478b370a6d1d9655283268c3b1d94344861c94b3105c52c4bf79542224a464ca87111a2322287cbf70a1d32b65658b42982b354460a4cab95f60b4c19e8b5e995331944ef842f035a33b42cc8c5a8d6f019435b4ca583fa0b52217cb6b085d328660b82ca99272a8c72c859f192529661ac8a5899273ccc55183a71cb22fd252cc51714b1324635c8a1b1596280215fc2bf0a3a3292336c8050cd9223e04685908fef223c3fb8ad497130b743fb46958d2a2e220bfc18102fe16b23cfc2d90f3d32367098c8498833214730442f9aa23564620842e8dcb1b9436147db901e2b4435c87da92af304c4ab4c87968e317428748019aa2200457c4c859c1632125cfce1318d525b66a88af91c1620244b68b9f11ae143c7094c85951a0af446b86b0951b382c57d8e27057a2f4c54686b089cf172427341e183c2077436d46fb9d063a14089839d072a1bea60acb6b18291b96372882298f307840ee86d681f325c427340f795e617ac07c80f698e3131c34d4c6b91362e7a618c6891625200669c88011861316e6a88d5915f2307c2178c5d188334e43584c318a1e31745a34c27945e283c500416b946605aa4afc77717ea257a403c29f0a2e0e123fbc2e1146627f22d0caf3012203b42d0408f803a006c57984f3011d12963fb880680c3261c25284d30c610106020806101c92c5e2e78b691c162bec5e18a8d083d287657c826f184d1d5669c8d430ea91a1612c868493df27bc2c14961962e3b724abcbf512c2255a4afce7b143a))) (q (q (ReplayFast.packedGroup 6 0x641ea824b093d059657d87fb192100d61a8862480332bcc02880190e06059457c824b02f5006657e80f915fe2be424e8acb00322a8c446814d006a2bec4a08af315fe0f4430f403595e6014401a803b07aa03e457f8af9028a127457e8019111a05345658aa3128209bc20685eb0bc22e040b0818b059e043408782a7171a2fb2092caff138e146c28c838117b900660288af901f2127456587011e66006457e40d984962bfc1cd814515961ae450d84ed01b211f40768089030a0342055c9870fa619741ad8c9a803339647848e1f035a35440a28aff0b1a3ba463f8c65105e2bcc48f8e971db231b400c8c4f04ee21c44ef874d01562bec704869f024a1d443ab842f16d6167c2078d59190639844b48e131cda12845b28bfd1a7224ea092cd010add02ae57f80190bd60a7c2688035024a135c2cd803515fe00642f584d1053e049426b83d1138e179428d851912aa0c1c0428603193a03c4079850c80a32be40a28af301f22bfc0558273082a138c0288b910cea0fc461a82e90a4e0b3c520837d0a46154c25b89b703622592028c0ab15f212742168af30156138c07c8aff082a2be4139814504de1a7402480ef01ca0fac2b4817507ca068c0dc81b500a21a6c630469d9cb231fc6328ced06ce277c41788710e9a2d4c579891f18da32a42328d510b32356470f80ab09c603e457f84150d721dfc2c68ee915f209bc24e8acb1e663a5c76c8afd02ea198469c8e6d15f63824207893b1cf61a7c4048897183a1db433b867d0426044c5fe892c885b138c07c8aff082a1ae43bf814515e609bc565870115fa2a8c4468a87153e250439589f30d3a10b44f08c430fbe121427986a30bd6000c0478049012a039418a8573176213e2351caaf0b420c54639469b90361d1a33eca1b034e181a055c0ab15f203e457f8af3182e0b944cd8bde824f2bf4446867c81572be45798309093a2b2c57e80ab1546250444680f915fe053454383d10e02187c57d869b01de127c4eb82290446089c0458373058a049c339469b81f22bfc24e8af915e60f4457e80ab111a05345658aa31282187c70581450fe209bc799869509d21a6c5578a690112175c1f5824d04111a6e70f8ced16a62bcc48f8c7f06ce31b4654880918ca277c41788710e9a119444b86ab1cda3c246808ced1aa23a5c0cb8d5115fe163476c8e130eb2389c3ad86771296285c5498e8f1cf6253c5e98cb700462eb44728d390945187e35c814504de2b2c50d87fb09da142c34a430986b62402183c97f0e110c0e4c38bb70fa60974480411195fe11ec645845e81572be45798e6d07a231fc632882f19da0d9c438874d13be354448f849d15963ccc07c8afd18da2d4c30f8c7f18ca33b41b389df105e21c43a68c6d15e6247c5a98ca908ca396435c877f1aa22be40a2826f093a2b2c7998e9701f22bf450d87fb09da340428580ab06ae0d6c736899b12d6065c46081a70d862f6a055ce5918fe3194676836713be20bc438874d18da2bcc48f8b531952119470f869f0eae167c24e8acb1a023c246a880f915fe16347748f331d2e3b643518af901f22bfc579826f028a0f4435c8a1b093a2b2c3fd84ed0f22261c34a8e6d1282340463f8c6519da0d9c4ef882f10e21d34636891f16a632a42328e590efe35447998e9715fa065c0558bdb1d0a044c46688cb03c21a6a055caff053e0f443808a770f5a236c03e85410bd60c1c181830904a608dc11483c1022202ac06746a39c12103c6418e6112d2065c709461f8b3232a457d8e0b1ab2187c1d3ce5908ca225c2cf8e1f10123c247748e9708da2ff40c18b6517060d1c2508b4917ea127c11483a6894313ec250469b90da218234ac47b084617ac11185d68cfb2b2c57e8aa3029a250429346639aa234e4642461f9a72284a307c97d1925170657f829f0cba238403e8540803f129c46b84fb0942007c51e85d7068e08a464945bb8af625143ed84830a21142e01580ef13a2057611380ce82430b9427583d105d6057453981210596021408a897700ee0b3c14e8c9d0a16261c2ad459b930e1f4c32e8c9a88df138c330446d9e12396444b859f1c3e2bfc2c68ee91db2140c5ed8e1319063a0c7428a3d1c4e11ba0cec8b10c3d03660b08aff143613b406c846d033a17ac14e81870302115c2bb89870cb90cfe4bd85010bde254c57d87cd09ce00f419f88648b1728cc4ac433994361dfc560893684b70514463848109d61fc419c833d04b6108a2bac4f90b260b543b48722862f0f4417283168ac328cc4708aa9102617022a8caf301de012460045378ae219a2293c4eb0d291316282871303c222a225fc4c30e7a20b224ec0f915fe296457c44219a72350c6a88d5915fe16347748e0b15f6396476c880112da384c73d8c850eda398433b84211cee1ddc5498a171de23c042ce858b066a166c24e88e71dba292c3518e8b1d0a23fc482839904b21df4244cb45181903a657980ed011203a403b897688a31f7c23b442790da14421b4c36917ad0a1e1328bfe839f2f4c14381cf179e284a206c06f0fc202ea18bc60305950c0645888a8859b0cac19183c0858f134418b42bf86022e5207cc0f90d3508be36186e30dc9077657d8e09179503e657e80f90ac210320e3c60f0cc6122207cc0f915fa109c20640f995fa103457c82b901f105664a9855081f3) (ReplayFast.packedGroup 6 0x39b40a2858d15961c047998e971db20f8c3308f091a72350c62d80a909f60b3c07f808313362f7c1ec8c7d00ae065c3a9859f0eb619dc4a58a1715263a3c73d8b9f18d6382c70a89530ffa0354251857d0c2a14fc3be41c795f6286c0fd83d91182069c02b80d50c2a1a3445285f5119e0b545408a7f0e3614fc58989470bb1061618d83268247266c11b835b101502a6169890b15fe121405482530f5a0b5c5a6823706520f6206ec01d09d62be4565870101f22bfc57e80dd05d21054575860115be0ca4395825c81bb007457c825f12161ae43bf83d115fa0514565870101f22bfc45b80dd08361f4c05589b10106021414e829f046e08a41678afb03f6236450d860481bb2b2c00e88b715f2097c57e870101f22bfc2758b5b01ba1e4457d40dd95fe0b9448588ad0cba0f4414f80a9059e020c044807d05960e0c12e80770be102a657f848508be048c05482371361007657c8145003212745658afd003a0374446853b153e14042f7898306f21f3412f818502c21b542768c94830b006406e849d15fa22342808beb030a2bf400c80dd0a021274565888d0a762a7c4c187cd007a2be412f801d049617bc551894101f22bfc0a6814507aa06e403c88b10bd6114460341858ffa2bea06ec01d01ba2be412f816104962c8a06ec0dd15f6007407c8aff07362bf400c8af90e02092c0c28aff1596071c57d418594be2bf456587010d721ff450d83b10d0213b423e81850bf105ee5c0841502f5071e5c0801f0f2205ee2b482f1002a12fa06ec01d018f03e457f829f09a22b2c3808afd0efe007c08180c6803f1054030401d95fa03e457f849d15f200643808acb0d721dfc00f888d150e05342808aa312822a5454e853b0bde2a7c4c184e717d60b9c3fe8a5f0ef61e2c3e6803d02f632b457d83e31c3e1d5c7058ced074234046848c6d04ee277c58f84a9085e202460e801d003603fc355825f028a16347998e971db203747848e6d0eb619dc4a58a1715263a3c73d88e317a6389c709846318fa03bc28589d709da1b442f9417b95f60f5435c8acb053e071c45884ed1152243450c817a838f097c211814311d208d45bc41b988f6108c2f5822300f105ee3f2830a803f2be400c8acb04be1ae40a28afd07a2037400f817b15fa03e424e801915f20514565825f01ba007c0bc8d511c1639646568e1f07c61d5c2cf801d003603fc2548f0907a233b41d0882f15fe16347748f331d2e3b64636842b04ee34e44388d4313261d346ac8d01163e316c358880917ea320c7308bd31c4e384c0cb8c7d1cda0e9a0bdcafb0ff6152c3c887fd131e22c452f8615114a2ccc569802b019905e635c8acb0ff6152c3c887fd131e22c452f8615114a2ccc56989d681bb0f4457c8019093a1c04565825f01f22bfc57e841509c605d43308afb014600dc575817901c203740bd8b5704460d7453840a394361ff43fd82e30d721dfc3808a5f130a27a41d8857d115217d430388c10a0900de3bf86b90cfa286c3fd82e312a62b2c380855b0b7e2a0453f8a2f146a181c46081c70a85007e3808acb01f22bfc57e806118da33b41d0882f003e31f41b388710e9a2be400c849d15fa051479980f9014631b467683a1105e007c63e836710e21d3457c8019093a2b2c0a28f331d2e03e457e83e31a72350c4c980371c1635446ac8d011816316c0dc8a3b032e39b423641b99aa23a5c7368f091cb2387c774846d0942129c5b287be81472bec70489df0ea200da030c6b9130e01843c88afb053e2ed4055405195fe0a7c380865d00a2028c47089410bd6040c0b2c3c7070500de67683a106ce21c469c89931a86396435c895315963a5c57f87fb0a961ff44c78d011162354430a88a51816008462d8485090613ec07f8e6d032e2f6a010c4ef08f5007e57c8acb01f22bfc184801f130e1f4c3c88b2915f5007e57c801915960c241e886b90efe2bf44a9814501f22bfc0b28ced074220bc215827710e21d3478483d115f2006424e8acb04be387c7998e9701f22bfc57e83e3053e2ca469c8d43132600dc7058d511ab239b4010842b04ee350c6a88d59074221c44c9882f0e9a3c2472c825f1c3e05147748acb1e663a5c57f8afd11621a546808941163e316c44b8809074e007c358402180420b8440981b9147a2e0c04880890bae02bc60f822904920934111889710120df41d483f30be2183a0dccd431aa2356467683a110e2264c417874d15963ccc57f85eb014626141d8857d156234040f88b1f085e1ac41d340219aa235647848e590e022b2c35c877f19da254c70f8ee91d2e27f452f877b1a02195458f885918b61f3c1d386b1094e1df401084a082cb2bec3fd854b0f221ff450d8037116226141d8861f05420a5c2be86151562250427f899b0a7e32c416a40a38e02156c470846080a32bbc2e0403787a21c0456586b90efe006457e895315f203e457f87fb0a961e443fe8c27146a297c4c283b10c3e1dec2be8615166625043c587ad0cb6233c1c188fb0d31006624e8afd003203e44bc87011596059c30988a506f217341e88aa115de2bfc32e8b850c362bec2b0829f0fee01f464d85eb08c2115c051897f17f61f4a00ccaf915e609bc07c8aff028a014400c8b91182e19d427586a105d617ac3e9847b16b6077c604401980322bcc0288af9108a00dc0b28af300a2)) (q (ReplayFast.packedGroup 6 0x2ffc02f828b01622cea094c12901de0da2094cafb16520c240a2826715fe0a7c1f08103025206fc396813517fe112c167847713720ecc56d4129901e2bfc57d829f07c2135c165897f12ee048c5e083c70fbe030c01e8b3b039206cc094413380322b3c35c880f184e2bf44a48af9028a2bcc13380f915fe012c57d83e10e0222743bf828f0032203c57e894915f2051435c8af304ce03e457f804b15f60a7c1f0889d159e05cc0b782330612135c099899b12fe0c1c03e84d3024613b43ef823712820b0c211428f86122ca41f884d109a623842768bf1140226144e88a350de618fc3d7892707ee06fc39684230d22111c36f8511048e0a3c34c89c081e329542758af300aa149c2f589410a4614bc078825288a72bcc1338a5517220c2417282cf115a266c09b8ca088a3134c229844309da04421fbcaff053e135c165830700fa31bc2f643f195e62bfc57d829f09ee120c05984f307c20da40818541070a0eac55743698092017c1d680e485871adc44842378aa2196416785ed036b0254058813882672bfc57d829f07c20c2426b80eb92fe084205bc3e1070a2424042899a80e7168c039404b8c36012a043c551059d012e57980b7010e139400c80f915fe2bf420a889d15f2097c0a28175026613844b281a3009606d4075831507da025440d8020834729545ad8af300aa149c2f582cf1282148c12981b101e31f7c65a40b78c36006457c825f016e03c41d58aae81e3006457e8087113a252407c8aff082a2be412f8133016e2bcc2b483b307562f1425e80f1046e17aa078caf304e605142718c430042148c60140b795f2021c07c8aff0e020064567825f15fa252444e83d1082a0514099817515e615a413980f1090a11fc241848105860da42b484e302ea2bcc02484f103460eb40da80b686d30b3c074883d0e6d03c6579827309c605143fc82531886094401087df1282148c04a87ad099603c405b83ad13d2038a164cb190fb508de0248b0c832f1ddc22840f795e62bfc14f84610a8203dc5f040d986361a1c2278c11081902de48a83c507d623e2043caf300322b3c07c8aff010e1ae450d880518ea13b44c3826715f2051406c805514aa314c1f88bdf16b6066458280b681b300640438af9028a1ae450d8c1b159e1c0463a89850ba618fc3d78d0105922bf444e880507a22bcc133898701f22bfc2c684ed1dd21dfc784834118fe319448f8e591db22524613858901b22964636850b125633b46a8861f157a39b42b783690c2e233c4ef8ca914fe1a64232846d1492091c69c81970b3e2c4c36d84a30a061a2438d85b70b72385418d83b1022625a42bf88471cc2182c2278e770a8612643798b71046e0fd205bc99b016e0aac129432192a21b720d7c6fb000606ba0a0caff082e17ac2a0831109a613b2039cafb15e60154275833d0072262407780730616151452081b5099a05041fb83ed0642311a1b4c36712a20da21bbcaff06ee139c5d544fd985a0b3a265c70b110230042a884cb09df02241cf859089cf000c2dc84df8bd6137a265c05710c2141417d82cf0732282a25fc75d0e3d12464a988d10b290fd63c083f48753294c344849116250d4658986db0d0616dc2be43299dba0d4419488eb05d20ea21f2c777108e0ba45498b7107c912de5b883a68127024c08a44a1810a136a22fc84708bd127e2ef8276893b11cc297881a88db387c3ab8a97112d06be7418e8509f60e741ca81ae88cf382457d89931a862f64207831b08c619dc730877712d20ba470983350a1e09dc25484a70b3a13ec5664463863639dc33b831708bf1ddc549845185d22dc419a83a79e020e9a217c75b108e10ae33b8a93081b1ddc5b883f585d20f9678083a988660e9e2ce8276870f1c3429f88ff06ba1642117c6c3045e30c21c0cb7716da2ea21bece8b07e90de66848a2a86a3119c3bc4329942e3bca193ce7d1d210c6e73d8766862f39ec74842f1905e1d32005c00b0e990ba67998740853b3ccc3a242779e66144a11ac08b0afd054e0a985468453295435141c983f60722102c941120d077e2b684fc831705840c541c78c3a2bda0d5c80115ed06164e68af482cf2d7c57d415f80221e820abca15040904ce2aa83e482470d5c3cf412188be2bfa026c04d0b550376383838681ab00340af40bd8c82055a054c56d124501464ab8502809b221c2cc401d9ace2e0c28f8bee803303e457f8afd093a1c04565801912f2184c0b388a506f200744bc8acb0c362bec2b087f6803f01f40418884803b127400c8af9028a2bf42e683d115961c044bc80f915fe1dfc30d801f04be014457d401981f22bfc00e8019009a13ac57c814507a20b9412f812307b1006600e84eb00322be424e8acb01f22bfc57e825f01522a8c4468a9f029a14044a0872b0762108c1558a6481532be412f8afd003a13ac0a2849d15961c0407c8aff07a20b9409180a905d62e040b48609115a0c5c26b807f010602142af8557024225dc2f5814b017a077c09981ab122211d408b8c4909960612054c01d15fa0f4407c8aff05ca048c57c825f09d6051400c8acb0e021dfc35c80dd130e297c4c289830f5e242c3c988ad084625040e38019093a037407c8aff003a13ac57c825f130e0b9448588ad084625046368ced1a022c7c5ad8bad07ba221c43889931aa2260c4c28e5915fa) (ReplayFast.packedGroup 6 0x16c449486b9184e1dfc4a6863d04be1ebc3c5879306ca2a2c4e080730f3601844ca83db0ed6025439286890ae90246494863d15a21ebc3c5879306ca2a2c03989c10f360a1a039ca951545012e00c8af30036012c076807315fa2b444448431154614ec4c18af91282099c659814517fe01bc57d82230b6501ce579804b15f2024413781c31851012e00c8ad115fa006c44480f915fe012c2018af900e62e44093407380362bf4025801915a222245798431130614ec31f8949101e18d44938afb07ae01cc051824b18f5028e00c8ad100362bf402584311306222429d863f0c6a2bec0398af3101e252449383d701f22bfc4c38aa31282100c57c81450fe217ac23d84e9024901ce00d801915fa22244078ad1009610c44c1853b0c7e2524493892f12520f5c31a8afb15e6100c5518941130e2a1c38080f915fe1dfc35c8c270f5e2ca42bc8241048e01cc2f580ef00722eec066407395f62be40a28af315fe11ec2f088b109da1f7c0f188591226074437086910d1211744f78295115a2872025caf90572012a032caff09a2178a031caff09a205fc64485ac80971ae4579801915fa006c444804b0f622be40e189b3054630ca030c529000617ac18885e111621f7c0f1404b80320f4407c8aff0a2e2bcc4078ad10d722be4137814500962bec14f8141009203bc01c80e5075a179c35b805389da0662025c529028a006c07c8aff00322bf4444814d101e1ae43bf8ad114360ce42a584ed146a279423d83a90fbe17ac2c1808e806f022401b893d09ad00de044888f131900ae5748a0a80372bf400d801901f2186c039401b80321c0457e889d159e03e457f80370036261c20a841708321e9c5908af912821ae412f814518ea242c4568afb0fa607e41f0829f010a01ac1c2401b806e13ac00c870115fa227456780f915fe00ac0ba801b0f5a2be44a0872b04be05140c28429169e014c4568bfe803700645678701003618f43d78265006e1dfc015817515f2061402b84eb135a25ac48587930d4a1ae420480f915fe2bf41e88ad705ca19844568afb101e012c05e86f100fa1114032402b806e13ac00c8afd003618f4380889d159e03e457f87af15f209940a2890b00c2147428d87ad13821cac463827107a20aac22588ad0b961cb40158c950596089c3d540618032006c56787010c7a1ebc132803715f2242c27580f915fe2d6c0a28afd129a22741e882e5115a018c051870100322b3c00d8af901f22bfc31e87af04ca00dc48582e5115a13ac0a28afd113a25343bf80630b96270453f8a810d7229644a08b2100c2134c1e8879308122014648804b124e0ab415980a507a22be457f829f016620c426f40a580ca0a84222865f004216dc2e8406195f222b457f8acf14b20f44380863d0f5e09942e5894113822c8403083d115f22bfc14f80b30a81018657d8a7f15022b3c380863d0f5e1e4c57c86b90812253444e877f15fe286c4028c910096249c15682b300c20a8432f85b70d020ec438d82ed02d21b7a051cafb053e0b4c0598bbd0bd600840da845a811b0f9c340407d828a253444e82510ba20082032caff00ca111c2f5872d09ae01f2032cb2f179a116a031c02b192a2b4c0ae406188b2040c2a081890706023406640378e02006457e8acf01f22bfc01b841500c100de07c8aff00c6006c57c8065098600642608afb07a2296457e870102ea097c0a284e3192a028c01b8b2112821a5204bc383073e1712032c4e30e020064567817504be2bf431e80f915fe1ae440787af08121a940bd85590f262bec50d804b01462822031caf9028a1c0400c8acf0efe097c57e801b129a22741e8863d01f22bfc35c880f0f5e102452c8c27124e1e4c0258afb00ca147428d85190f5a270454a845115fe05143f88afb053e025c01c805f06160edc1d688e905b20d240318269048a266c43b808501a1025e57f81450fe22bec14f880f184e040c04b88b109d213b450c8837055a0bfc5b788770fbe32fc647409795f60a7c05285cb0bd623a40df83c7103e135c1c5406581f22bfc57e8019159e1c0400d863d101e1ae42048af9113a296461387af0f26012c57d829f129a249c0a2825f07a2019426984ed014a121422380b3132e00e45698c95044e033a032c0f908b21a4400c87010efe097c1e880650032006c31e8afd129a2b3c44e880f124e1ae43bf814504be16f40bc80c680cb025c01c805f06160ecc16c804300ca326c4cd85ac812f1504081807d07060ecc1ab8077012e207c45681fe8167022403e838306ae01dc04b808d03fe088c456803301a10296129847b0fbe25044e082890b5d012e44e8341128615e4052401b80322bf407c804b003601ce44e8acf15fe1c043d28afb053e0f844a48a29082a130427b80b305ba0e244ec80890706199414c401b80962bec07c8aff0036138c20a84c10ab1006e57982670e02006407c8aff15fa1ae457c81450036261c20b8b21176e05cc027880f0746267200dcaf915e6099c07c8aff00962bec14f83e10e02006457e889d159e04a452a80f109d62d6c00d807281e3149c2f589c108c2132426680f082532be40a286b900962bec380801915fa2274567877f01f22bfc4a4880f02661474467845115f62bcc5948309159e2bfc3d68145053e0f84094826715fe2bec14f816f0466266c26b897f1572))))) (q (q (q (ReplayFast.packedGroup 6 0x28f408985eb0b8e109a108ce1f1a0216347748ced07420dfc14f801902de05cc26b80611cda3a5c0ba8f09167a35ec5798c7f123e0d9c60589931a862f6457c8901060e063c287805108c6398465b8c6d18ad033e01c8ad3019d063e68988e5031e16820e5c16f060a13544bf4069803205bc0b983d5047626c4182806912fd03861ea811d0ada26c418282d9099d034e50d817702ea163c0b9816f044a087c06981cb1db228cc069821f04920894126878715f234e41ea88b102e605bc10880e1102e0b4c1e98227077903860b9816f13622bf44a980191af633b41d0806115f20dfc0ba8d01036a2f6434f81451aa2286c784817302de25fc115835b15fa254c00c888d167a05dc6768d7b0d2e038446081a709f22c3c042872b18721bda115c3e308da387c2c68ee915fa22343558e6d1d2e304c60e875b0cee0fd45b88a93108e03cc65b84d7061204540418c7d012a302c09480210bd6120c2548222844f206c195825281c334041d08d1303321b7407088af1829088e12c866884232be457989b1061225fa0e5cafd111a2a1c3c38a1b0b1e1a3c4b787c5023a093c2de864910fa1fcc56182b3026628fc54d827f09ae1fb44d8808b062a25fc62286f681a733b41d080191a720dfc10f822507aa01841f188b11cda2bf474b8a1b02ea3c240b9816f02ee35ec72c84d70fda26c44058315060a25fc15f82fd1c3e0454042851d1c6628cc04a89770eae340477480770b3e16340e580d30199072e5798c7d06ce302c4c98d4317b2072c76c8af9028a3274472850f00a20c6c33b83f516e22a4c42383171d0a39dc47f8e61179e32dc6368c5683971e1c57e868f138612940f285b71602230c0e585d50f9e15ca0f4c9c91785079e28a81fc8047387c00c8d7b0045074631b83fc82832afc0a041cf922e17241b741b392fe288a09dc13b0366067a0e6c787049626f20e5c787049618b40fe822a83930c8444341c38f0e092c1494179955605e20dacd5113be329c4fc417f81de0b3a0bdc63b134505363fd881502fd01860a68afb143606d43fd8afd00c2254c00c856515f2097c0e18b27160630a4318854b02f602544f287df14da298c32c41bb8f9e0e1a0dccafb0ff622ea0dac0190ace06d42d38af8836b159c0a68afb02ee058459e8a1b15f2070c52c823f149e2bfc347896f03ca29ac657402397a6008c0e7414d95f2053452c8afe829b006457c81c304be05340da8ac9029906d60da8a15101e25bc49241b58aca08e20c4c5f9113d053600c856515c62be42b2825f029a0d8a0bfc37b0c2105ee4c38417171d05e648b85c282e30f544bf83c482d7138c16d8b3082bb2b743f4414d82de072c11c4141925e1e1436741338d261e0c29a86de82532bf44778592824f25c4092c68f152219ac092410d8bd630ac2f0810d08b504961bd8a15137903ce47180f3129d040e60e875901e71a7c51c406180322bcc133806102ea158c2c08af881672bcc1f680f3148101d60f381e880c3006403080b315fe2b244b78af90206169c2838a2915f2070c5798267142a203c03a410392de2b2450a81770c6103e65b48c6d0b9d03c67058c8c81df0e441cb8b0881db0e4455240c7853e0f8419b40bd942a286c489821081773a0c7428395073a21da03ac92100e902ce2b2801915e6145c57c84f515c20d7c55b40739d063a1451e8687120a0e64472848880c30064579856500c22bfc0398afb016628cc3138b0315f102ce0308af30032159457f8a1515c62be41b08b03028a14a455b84af079d02967748f011e063be477d88d51dda125c4b0407380322854347856515c60f441ac83bf04ce073416c884f047e05dc4cd87a30786021406980cc80c30d642b2851715c22be2025ce5914a231dc7418e85147a1a1c1cc8b4b0799006e0f28ca48033006c57e80730a0200644a6863d0096222407c8aff014a006407c8aff009601cc00d863d00c102962188acf10f6261c57c840315462bec4a084c105ba0f5458387df101e2fac4fa89e90b9209f2030c41d15fa2b4403040a38eba22ca048ce130eb232143ad894f00f319dc22f407395fa006c2e680f915fe012c380807302f62be2039caf300322bf4025801b074a222456886b90efe138c07c8aff029a099c57c842d028a14a429e831100c228b43ef807301f22bfc24284f309ea012c57c8529028a1dfc00d801909760f540b88a87000218fc34184b90e4a022c06680390bd6083c05d407395f61ee431f8683162606ec2f582f70702095a030c1750c6a12ec57d404b8036006457e804b18322bec07c8aff00c22d7401d84d115f20f54280888904960ae40c58beb05ce03241db860880c3006c00c8afd0096306457d806101f22bfc1ea86b905a601cc60c8ad1101e1f74519816b067e1ec2039c70100c213ac00d80f915fe006457e8889029a012c60c8cab15f2140412f807310322fac3cd848a80e71ae43bf801915a2012c31e8af904be03e457f801b00c22bf460c8cab1112053403984eb028a2bec16983d5123202445078a0105661b6c01e807903721f1c12682490a5e148c4b94073824e14a429340618d72006c57e804b0a020064568880f00c205ac61b4061809600645688afd0036222440785b10d72309c57c814500c21c04048406195f2006c07c8aff0032012c380814515fa22240a68ad1101e) (q (ReplayFast.packedGroup 6 0xec40bd8af280a301840228341003205dc0ba8c7515920b0450d8805175e2bf444e89490b1e28bc51a83d115f2065c7368e590d3e387c1f187570b3e35ec6808ced074206dc1bc887102e62bfc0b78d3913262f640d5805106360a7c26b858d1dd222c476c85d31e122cf44cd830702e2195c3ef813901fe023429584fb000608ba046c847089e0fd45b884991cee398465b8251143600640bb880502ea2b245d78af9028a35442c788b105822bfc63a89850ba62cf46bd81c5043e27041ef87f108f609c40e4817b122e023433642518476093406f8941138219643858b01012a13bc0bd808f059d091e7048af908aa1d5c0d581b50b3e07747098bd90eb639846358e7717361264227840c83b714ac411822f0dd21af206fca1b003205dc022880502ea2b245d78af9028a354468081b705822bfc59e8ced1af62ffc3f881f911ca072406f86b118fa31b45df41c995e6063c1f583f30a6d04e657c814515fa252417d848508f600844a089c1012a22040e281390a0a02d44ba8860832f2bfc14f817302de135c57e81770a3a2e1c53f84db11b6291c00f8c9b0116266c32b87df0e1623ec640851506ee1a2425f40e19056038208ec2e9108e0cd454984b6814b113c0cb406999da0e840e440458ff639b457e80191d2e286c0ba8f0902e605bc0bb8ced074201846bd858f00d238240228aff1dae1a3c0ab8a8512de047431c82831cb215b456182a513522ee44438e1f10e21a7c51982f11a02115458f87570b3e076c3ad86771a72350c4c98bd9081e211c5498b7107ea1e0424a82e90a1e10cc13b81dd0b3a398473b80a483b73a0c742852b120a28fa0d1c1c5115a3134439404580d201140ab8ed915fa2be44468a1b003205dc0ba858f11622cf467683a11af628cc5178a351a02068c2af85570ada101410881b706f2277c5ec81db1096215442880550d5e1c442db861518c5076e70480191af605d40308d01157a115444b858d1dd21a7c57e86ab1cda3a5c7848e1f101230743ad86770eee0ba419a82770b3a3c045b88a93108e238c0d581dc8347018457e804515f2286c0bb81750b1e28cc0a28d0117aa1a7c03481571db222343558a87116205cc59e81a310961abc2db8b0110e6233c39582ab06460cac4cd88ad077207e20d1ce09003235ec55e845519da0e8457c8d3906fe06d45ec8897028a16347748e6d1d2e05d4784817302de018470f8809183a1d6c33b83f516e22a4c42388e303ba26c40e5823b0346076a122c9410e15076e63e8367181606aa0e5c1c5115a233c1e7404587a205bc0b984d7143605dc0ba858f11622bf451981cb1016215442882e5059a157c2ab8231044a266c3958115010a02544bb870d00ee0e64065804501ae13f20e5ca1b003205dc0ba80610b1e28cc2c68ee91a021a7c72c80691c1239b474b8f0919da0e846bd8e1f039615b408e8ed9036e0de443882f108aa1d5c2cf8d3908cd072e70f8a1b003205dc0ba80610b1e28cc2c68ee91a021a7c72c80691c1222c47368e971e1205cc0b78ced074235ec4d881cb04762be455e8145115a115469c83cf0eae0dfc0ed859f036a35945ec840f06362c7c06942419aa230540288e1308c6389c730862116d234e435841b799da2c7a077cd131a2a290c47281b701dd034e69c8d511cb233b41d0837901a5089e69c8d511cb233b41b38c0b01a706ac06941cb9c3e286c00c817702ea01842c78a330b1a3ba4680869f1cb201a470488b11cda2bf474b8f0919da0e846bd8d3906fe0bc422a87570b3e2be46a881b503462f6463e840f06ce302c18d81ab03ba398473b83271526126c1fa8b7f009629440c1882483470924126817302de26c426b87ed07960fcc480881b133602fc12940d383ba398473b832700962a4c5bf849b07e901a650d817302de05dc0ba824100c22bf40348af9003205cc50d817702ea163c45883d501a62a1c44681cb028a15b42028231167a28bc51a822710aa2144108870b034615ca113ce1f143600640bb817500c2163c51a8a2f02de05cc57e80d300d22be445883d5150e22340e582310ada089c08e8ed90b0a05142e98405167a135c3978245019e108c4a088cf117a2c042e482470fbe048c12988fd1335091e57e854f0b5e14143448132848b0a7c00c816f02e6135c34f806107c61d5c0ba8d0115fa2be42c68ee91aa21aac7368e971e122cf467683a11af62bcc63f891f12020d9c605830713be063c5ec8c15182630743ad86770eee0ba419a82770b3a3c045b88a93108e03cc65b8c6d0a49090657f868f150a25bc2f4882b01c3270c0704233828a0f540b9816f09ae1a9c0af83151336020408a8085012a008406b85fd0bd5068e4a088f680ab05145798b9100aa068c0cc422b819e17aa113c3d5060a0b64267421191da23c428a83a8839708ec0e288e9115a21cc63883ba80d3286c57e817702ea163c069816f02e601a42c2823109ae0f5445881cb0e5e084416682d110a21cac4cd8115010a025449f897713321c342f5839909f908461ea8afd003205bc0b984d701a601840ba8177143603842c780690ada072c3978d010d3e16142c68ee91db233b41d08d3906fe39641f188b11cda3a5c7848b3d1af6387c3ab859f0422221c58f8af9132605145ec80cf0356014418d86770eee0ba419a82770b3a3c045b88a93108e) (ReplayFast.packedGroup 6 0x32ac118816f02e6135c57e815f016e266c042811512ee01dc29389410201052e57d816f02e6135c4af8bb9044a08c42b6817702ea0cbc5418af9028a0f540b98b3d02de135c0af82cd1336094c040822a82732bfc4b78a150c61041e57d884d063a1b4c04e4101901a204c58081de806b05bc0b984d702ee05d401a8a33020200d44bc816f02e6135c0228afb07c22bf40bb8175053e041c17080a9101a204c58080c2820f05cc0228afb02de0a7c57e80350fba2a84519897909ae0f840ba81770c52281c3248645095615b40758aa716f214744bf809f038a299c4f8811482032bfc50a86230a92183204fc08512ee2bf43ee8a3315f60f842b68aa715862a8457c88e900fe260404a8118806b05bc0b984d7008a2bec1f08afd167a05dc0ba81971dd2387c00c816f02e6135c74b804515f60f8472c8e6d15fa01841f18e0b02ea3c2459e817719da0e846bd858d053e34e41bf803515f2051409c82e10c1a2034409872f0d4e08c4112855f0aae2c045a18ed9018626141d8857d05da266c18386430fbe040428e85190f5a233c55987f117fe07e408388e502e231f404d8367013e31b44c983ff086a2f641fc846d0256167c0b38bad0481040657d829f05da0c1c26b83e115fa007c4f380eb0202047c0cd86150cb2052c547419b95e608dc0a58ab8832f2bfc3478a8512de28542f486ed050618c4150856d154e2de44bf80850716063c0e28a5d14ce08fc08a8a3f012a241432d418f95f6135c4b78a150c6215b45bc868f150a070c4c088e915f105c61f58b090416081c46e808b0bfd052e523814b11ba082c55240c38c62197405e405f95f60a7c0b7817309ae0f8459e899b184225fc398871713621a9c02f809d0fbe015c2e482250abe04ac43185a115e60d3c0618b3b136e2c24058819a827301840b8896f1db200640ba803519da0e840228afb1a720dfc2c68ee91c3e3a5c72c8e6d07c6382c7848d7b1a0206dc1bc899317b211b42cf8d51035604e20b8caf9028a00d467683a1003205cc0228afb02de34e41bf829f0b1a387c26b8e9707c239647368afd00c20f8c0ba8f09167a05dc6bd8a0713fe257445889131db23404075865d038a35440da8bd908da167c0a880690eaa05c40428309010225dc63e8c0b084105c672c8afb07c611b42cf8d011dd2387c74b8e0b19da0c1c5d68b470a06384c2318e61163e32120a8cafb00720c2c0218ae481d72bec1f08c9b01d504e628180cf9c2631042314035808a2bec14f801902de05cc26b83e115fa2cf40bb81750ada2b0c55d8bb301522a9c5bc86970c8a25fc0428c9b12ee136c28c851b023e00d45338ba5019e277457c814511d201fc4c08255012a04643ef808f01fd046657e81e30e1a32045d5875d10a503fe24e825281bf19dc28183e4819f2bf400c8177167a01140b7817309ae2bec2b68b790d2e25fc14f8c9b010a25dc26d8035174a299c08f851b05b20f8455384af15f2051418488e900fe32744c08255012a230c067852f07f2206c20088df04a5033e239847b0fbe12145e3870c812719dc73083f51cee2dc41938a92806b047c28d851900322bec1f0856d154e02a414f8af9028a23a403f80811302095404a8093122627740478afb004217ac40d803902a20c2c23980351659024e57d84af004212142f5844300720c2c02181190331023e26e84e910ed021e48b879c80a317ac010404580a2011450d8177100a05d45648baf05822bfc2c788b118ea26142e9885715f22d6c043408d8eb601e2043c17302ee0b94229899b05da1fa2028c04515fa227450d8177100a05d45648baf0b1e22c463a89850ba60d045178a3500a208c404389af04222be4579855f0aae0ebc04787df04a61cac0468ae6811f2bf44a4870b0b06250450e408780c20114564880515fa396400c8051044a08c40bb8a1b068205d42c78a2f146a076c67683a11a0206dc1bc887105e21a7c70f8e6d175e0b0457f858d1dd23b647848d7b075e0ed457c808f1592201457e889d12920f4450d817702ea163c51a8a2f175e22c41608aff0ba631d41a08173167a05bc14f8197019e2984580817b15e603a4049899b060e195c3ef8139010d033e0a28ac91382033c211408f9c1211543ab859f0eb606d45ec840f108e113c3bb82e9066a09dc2ce8f0116e2126473b8e6103560772046c0950b89014600c817714360184022834115fa05d4402858f145e28d40ed8ced0742340463a81b706f221c434f8ac9113a252470f8e6d175e0b0457f858d1dd222c476c89850ba63c240b9816f1af6014454389af04222be46a881b50b0e2bcc5ec8757123e34e40d58c13183a1d6c1e884d70612023457c814515e62bf44a48173167a05bc26b8309133605c432b83eb07e61f7c38585831282023c0fc8771043e0f7a046c99b0372077414b80f3108e113c1fa8b71093239dc73183cd011a2bcc00c8309028a05cc59e816f1af6072c0ec870916d2063c358408d811a25044e0870b10822c02046c019008a2b2411d824d15f234e450d8177100a05d45d781450b1e22c451683cf01be0f12028ce59003205dc50d8061008a0d0457e8175100a163c5178a3503b633b41d08d01036e0de443882f10d3e2b2470f8e6d175e0b0457f858d1dd23b647848d7b048e05bc0b984d702ee0114402817518ea2be402882ed1202))) (q (q (ReplayFast.packedGroup 6 0x364112855704650366275814504aa036411d415b808a00d46558afb05a60f5457e8061000e22345438b3d02ee05d40e48bf7154221d451987dd038a1c1c3828b7315862d6411f83bd15e60c744cf85af0f8e00f42f7815a839300640308af9111a2a1c0b98b3d028a13ac0d1842312821afc5b9898104aa03620cdc55712f20f5457c82ab00f6094a0adc88d0c921914255809d0d26056c29a8bf30dc217241ba870f0c8e193438e40d9877a0f4c126805f865603fa01ac04515f6006474b806115fa001c3558e6d07c6382c0ba8f091af6387c06c858d006a12a465687571a0225bc76c89791dd22ecc67683a1036e1b7460a8b6b13be384c62d889b0eb2389c3ad8bd30cee03cc22f403580c22bf40038af901b225e40a2898513062ecc4468a87008a2bec0b98b3d02de00d4118805f15fa065c57c405f80be204c2f78b0105da17dc53b88cf13362acc5ff85eb0bc20a9c65d419792a62bcc26b83091841038e37c80e280f717ac06b80cb127e01ec101417185f61f7c0fb413995f62cf40b7899b12fe0a1438b809d0fbe17244408863045220a202fc035046203644bc8b3d00be00640308afd000e03644bc858d12de3b647748bb31c3e011457d8e971aa21aac73683e31c1605d47848ced074235ec5ba819113be344c6808bd9036e11b44048c151c26040c3ad86770eee0ba419a82770b3a3c045b88a93108e03cc69c8c8480bf108c4a0806101b2260c0038a8715fa22344398b0102de05cc26b804515f605d45d98177184e00d42ab823115f225e40a2896f167a108c291805100be276c51a810880bf12ac02f405180fe020c028410995f2051457e888d150e2cf40bb899b02461f7c38588810cb223b445f88b511e2025428a87351616080c29a81c7020b1b6c2da87ee806b018457e800715f203644bc81450b1a25bc76c8ee9008a2bec1ea80191d2e1aac4468e6d07c6382c0ba8f0902e605bc67683a11af6135c4d88aa70d2e25fc4748085120201fc0418255047631f404a85eb049a0d9c010803513be24e45ec851908da02da06cc16f008a2bec00380d915fa22345508a8716e62be40b983d515fa135c4d88aa712fe03ae296809500fd03660228afb07aa018457e800715f222345438b3d02ee05d40a280d90a762f442ad85310c6217bc0e28913140e07e4458842300722b4c0a882951336019c06640e988f211ec3ef824481b3006459e806115fa001c57c856d028a1634774804515f60f5474b86ab111a39b41f18e0b02ea3c240b9816f02ee33b41d08d7b053e135c4d88aa70d2e25fc4748085120201fc041898104aa31f404a824d06ce277c5ec846d006a24e428c80d9142a1134257802081b33b6405b8021088605442f540b79c3e33b41d0836713be2f644048d391aa213a40c8897d1a26340460e8c0b0eb606ac35886771c26023e15e83f501e62b1a01ac09515fa223447a811f0ae617144df87df0bc21cac274881a800f2bf40bb817500c200d456480b715fa00d4022808f000d02de57f896f16862ab44ae408f80c201dc57d8cab02de05cc26b889d09d6057c4cd8af91942051403f8083129a014203bc89d159225e443a4051812a0142003c035003205d40308a2915fa252444e880f008a2bec1f08173167a05bc0bb8d7b09ae01dc4c1898515f2051405b8519000e0bb4042807f01060c241d8809515e6172448b8375091e101c5378109020a17ac0478020800f00646bd806102ea05dc0b78173008a00d459e8afd09ae01dc05b8afb1a7228a414f889d07c239641f18f09133625fc18387310fbe001c11883af01b203a42778b7d156616ba06ccafb0e621f7c28e8af912de16347748afd1292203c70f889d1592239407580d914c21c2c4408b450eae167c6808d5115f225bc76c8ced07420dfc70f8e6d15fa382c0db81b50dba2dac28786b117b2384c2818c850636398473b8327089e1ddc174833504ee16747808b7109323044741868711fe1a1206cc14515f60a7c44e8ac914ee2704559847b116212ac09c828a800f011457d801902de25fc01a817500c228a40b984d713361cc43ef8d7b02ee2cf457e8077016e34e42c68ee91292227470f83e11cb20f8c784800714c21c2c44084ef03e22d143ab859f1a020362003c51b0a32147457c81451292203c57d829f113a2b2453b89c1153a2a543f88171116213a427684ab10c60f2450c8007013905c623d80eb01120f1c4bb414b9c26140c713831b08c619dc730877717a60ba4656817d066a044c24f40cf92da033a09cc0b10aed03666a88af912de3b6467683a106fe387c7368afd1c1606dc0da86dd16d6143c3588bd91c26140c642831b1cc239dc19380d9089e2f0c1fa8b6916e2060c5b28b49093103ae2f5844315a902de6a88af912de3b6467683a115f634e41bf84d7145216347748e1f053e2b241f08e591cda2bf41f18e0b1e12007c4f38c9b060e239468081b7036a1b745b5850f0d622f647098503182611b43ac8c850636398473b8327089e1ddc174833504ee16747808b71093230447428687120a23fc212407780c228a44078afb053e227456483e112ba27fc1d18b41122625040758af90cba05140e281510b9500d60ba817302de05dc01a8bb90ada04e401a804515f605bc0b984d712be2ee42b682d302ee0a7c0a5807712f2041a03bcafb053e) (ReplayFast.packedGroup 6 0x285450d8a071a023b6470588b100d2325404c819f132613ec5ec88970b3e1d6c33b877705d20cd413b859d1e022dc45498847018238cc3fa897c81832fd440480cb1c3d02f60308b41114622941bd835d098e00d41e8897f169a2de418a814f0aae03040af86310186286c48980bd12c61bd428c8101049204ac5038877103622c4379834f0a21041640780d9140d038e2b4816a81b322c423d8c950bd6108c1e38089038a19741c140cb8662257a060c2cb0066179c31840b9940e1fec40688131c162c044048b4317ea3b6403c408d828a22c44e8842280f70ccc0cf406f9d2e33b41d08019000e2be412f8d3906fe0514030803507c60f4472c8d7b0ada2b0c55d8b2b0b52314402988e9037e09341248221115a1c841de8b3906ba00bc0198b29062a00b45798c7d00ae0d9c4c98bd908da167c0468061006a0064003856d165616a4110835d115a00bc1de83151cb20f8c6bd825f1a7233b41d0837f06ce264c5ec846d0b3e00cc01680570e42092412681bf1d2e051428e8a85148a3b64033881f13161324095807b103617ac297806e80f7048403d87df021e220415782b1025e0d54096852106a5023653a88cf011a207c4c580b10bd6110c03740b18256051403d847b021e0abc274830e811b051400c825f15fa001c0308d7b0ff6019c76c862d0a3e243c45487df11621caa037c06f02c901ee0a285e101fe14bc291813c80cf34e467683a106fe0d9c4c98bd91e1216347748e6d15fa1fec6808c0b0356140c18d867707ea2dc45498847147a044c2f5886d167e22c42884055959222745a040538022005c16c89b0808b2fd404640239c1631b4011403585420a7c57f868f150a30ea003c035000e00e401a8aff142a05d40bb896f0c6215b457c8ac9008a2bec0b9816f11d226c201ccb3d15fe28540ba817712de18c42b68afd150e1a3c14186ed111a260411f824f039a079451f821b14ba13e451381f50b8900d60038035007201140308a8715fa2be403b8ac9167a05cc275888d034632ac21189c10e0e1afc4c1852f12822bec1698b5b028a14ec0b7817700a608941da819b133632840408179161e0bec5de405380c22bf44468ac90a762a1c57c807700322cf40b984eb034632ac21189c10e0e2aac35f89831602148c297894115f60b4c1ea816f02ee095411d824d12e61f1c01e8053049a2bf44a484eb167a05dc4ed88510b2e015444081790fdd014e255809d052a073c650403980c201140038afd111a00d403b8afb07aa019c4b78ed900322b244078e1f15f205142c68ee91aa21aac73683e31c1605d47848173167a05bc0bb8ced074235ec02984a9195a1d5c68081b70dba30544ef8e1317b2226c713875917a61d6c0798847089e1ddc174833504ee16747808b71093239dc7318bc309ae00e44bf890115e631f469c816280a70184022800715fa223401a807715f60f54033801902ea2b240bb880f184e252470f8af9028a1aac5438e6d07c6382c7848173167a05bc67683a11af6032c02988b109ba13a40ca8b75032213b425589df1a2628646808bd9036e11b44048c1502061d6c05882250aae0edc1d783b500f602e4407806102ee22c4255819515fa223403b8afb07aa019c4c18ac90a762be45438941138211c43838b010cae266c5f18179122e2c3c2e482fb06de00f406440b983f208042f080950fbe04a432c81e30ae62a7454a8a6109f21da447688b3161502c67058e1300c225bc76c898315fa252400c8ac9111a2be403b81450b1a3ba429d8d510d562a1c7368afb1af6095411d823f1a7209343588c8501e6211c22783f516e2126473b8e63053e135c0588ac91c162bec29189c112fa0f243838bc3075a25fc5b48be302f2084a058cbff03f208042f580950bc215dc3ef80b10cb215cc1678a61117e1122029c04515fa001c01a80cb00c2223403b8afb07aa019c4c18175159205dc4078c2712922be40a28a87167a108c4a0852f13822c0402982250aae0ebc03d802108f203a404a87df11e623b447880e313b628d40a081331616145434485350209014e0308045000e2bf4446803500ee2bec1ea806713062a1c57c8ac900322cf4065842313822c044a0880f028a05bc0bb8255047608fc126805315f62bf44a4888d00ee2be44bf83b300a1014e0298061008a2bec01a8ac915fa001c44680cb15f201dc59e842307aa019c4c18a8713822c044a0817502ee203c6138949028a05cc0b789db146a135c028810880a7014c57c84230a5e250457e8949028a03041d5806b03fe038c3ef825301fe035c57380b908260d2c3ba40c195f202042f5802108f202543ef81ff0dee03640fb405389562bf44a48061101e01dc0a28afb167a266c14a8139013a0eac060825301fe17ac1a58775155d00e657d829f0072059c2f386b70086014a0adc5b50db5036604581c681970184446807715f60f54033896f02ea2b240bb880f184e252457c8145150e05cc59e81c511d2087c4568a7713820a5454e8a9501b201bc03880ca81b317ac23d85e111621f7c255886308ba027443c869103ce20a2033c80f15f205145648a87167a05dc0ba89cb0a6218c41d181f91226108c59e8ad315f600e40a882951336019c0664035808a00d46558afb05a60f5400c806115fa001c57c888d150e05cc59e815b12f213ac0d184230a5e)) (q (ReplayFast.packedGroup 6 0x28cc3ee84930532015c39f88810c2a09ec40689f70bde1ed406040c39682223445388a511460dec1e88a330196274c17a870515f600d44bf84c70185032e51987eb13a6327a060c67f05a902fe50d835d114a228c1dd837b0e7a162a025cd511a72006412f8e591cda33b41d080611af631fc2a8836713be2f64207831b0cee302c0d581dd1cc239dc19380bf1cda29440258b6509f502fe5498328817b15b427189fb004d02c602988e9115a00cc39f802c804f2bf439e89b10e921cfc50f81f680032bf4003806100320004543888d15f2097c0a280270d7e156c53d8bd10a7607143388bff00d317bc50388b1145a0bba008c06109d6068c008809a80cf33b41d082f11c12115457d869f1c3e1d5c2cf875b0cee2be478483f51a022dc40da8a9317b2103c423405f80c2035427581a2804f000401383d10032001c57e800115f215b42d48249049a2a1c4468c51119e01bc5958ac9028a097c02988e901c62ce416282cb077a0dcc017803316520c542f3802d00be015c00c800700c22bf457c856d0b520934543888d18a2233c4498bd50ff6019c458833312b222a440e88d306f620842fb88c880cf2be40a2847b04e22a2202fc98b016217ac0388a88804f2bec50d815707a22bf457c8a87111a0064003856d18a2233c03785a9159234e40a286ab0b1a3ba473681b9004a27b44fd8c430e7a284446183bb178a2b7c4d8874906e2111c195802f10760bdc086402595f61a7c03081571db233b41d0837f05e200646bd8e0908aa3a5c57c825f1aa23c246808069036a007c70f8bd91a861d5c4048d59183a1d6c33b83f516e22a4c42388e303ba2c7c643400195fa001c030800115f6286c0138ac9113a20145a0892112822be40a28a2d08f6006412f83d1004a32542b48c2b18a201bc04483c70cba1cf41c184451789009e0008afb15fa001c05e8019000e15b4013806f15f1009e0008afb0d3e006400380610ada314455d8ac31d2e0f4472c8afd19da35ec57c825f028a16a469c824d0492009c39e84e313da27ec56f89b10e9200bc6a888871a86356403383d300bd019e7048ced074234e41bf82f108aa1e1c57d8a1b0b1a3ba47368afd1c3e19f43ab822f0426167c3ad89f917b2103c4238a9309361ddc5a381dd1cc239dc5288b7f1e020a742b582770cf2239c76e8ed90d1e2a1455a88c31075009e00380190ada16a43c3825f1a72051457d87fb18a23a5c50d8afd1e1201a40138e09003235ec67683a106fe0bc422a8afb0d3e387c3ab859f00c215b42c68ee91cda2bf45428ed9003e264c6a18bd9081e0c6c33b83f516e22a4c42383171d063a1473b839911fe398412c8d5110660772013c06706ba229445183bb154e0dec2c784af11860d44379896b192a0f6437780270a860b2c17b80bf0bd6094a033ce09003235ec67683a11a720dfc178845515f61a7c70f87570b3e34040a2825f0b1a3ba4736800700c2233c0da806717b2007c3ad840f108e2a4c24d83f516fe294473b8e6103ba2c7c0d540bd95f2051400c825f14360f443fd8921192a00942b48c5100de197439e83bb178a09744a08a0d145a30ac222808902c902e645288a30143200c4ad409b84be242c165402584be051450d87fb124232541ec80610c62281c35d86b50afa2d044a0842308f603640df85eb052e0b2c0448071004a033204cc2490e85023612f806f00d101ee676888680df06fc595406992162ee2033c7f1147a02ec2748c950bd611ea00fcced110d00061e88afd000e018400c803515f2097c0a28001159222745a08941003e06fc3388104803f0f440718104800300640038af904be34e40a28061006a0f8c1e88afd1af601bc034806f1d2e2be40a2825f000e25043f880670002004400b82d902be0d5c029828d0d4e131c2af8557003e0714383870517fe2acc1bd85ef11060bba00fcf091c3e354467683a1003234e41bf806107c60f4472c858d1dd239b457e8d7b1686156c32e8ed911b6007c077811f1a0215c436e81b51a862f646ac846d168e167c28184631cc232dc5b48b1f0d61019e57c814512821fc457e806100de3a5c00c800704be00d41f18e591af6019c0df81350ce617c45ff8239048619c430c855f0aae02ec03d814505a6231c12d8527088e2d9a03dcf0912822bf40a28bff19da0e8469c837f0b1a3ba47368e1f0eae167c3ad807b1e12250457e8ced074234e41bf858d1dd239b40468a070ff620344098e0b16022d0c76c888713262f646808809163e2fd40d584631c26198c730407b98fa026c1b380a113260adc5ec8343116202e2033caf9028a25043f88afd00c201bc74b8ced07420064003825f1a720dfc1f183d11cb216346bd82cb12fe2ce401780331652387c2f3802d15e631f402b895306ce264c5ec846d0b3e019c2b4855f0aae3c2431886b51a02302c0d5850300f62d0c0e287070b9617bc490407b9cda0c6c57e8ee91db219dc3bb82e9066a09dc2ce8f0116e22a4c4238e831d0a28f40d788d300f61082033c06107c600646bd8d3919da0e841bf836713262f64236859f1aa2350c6ac8afd12a6387c2c68ee91cda001c628816b16863c2476c80671a02382c60581ab019d01a65a0835d008e229445184c7017a06fc09a813f0472090c2af855704920bd41bd8e9719da0e841bf8e590b1a3ba473686310bde) (ReplayFast.packedGroup 6 0x2a7428f890f0fbe17842418040803b2ecc2028afd12a634040db87fb143625e44c183b106f6210c2e484ed0a96325451a801d04222da407486b109060b22007c0150d3e33b41d080191a720dfc6bd806115fa0004006874b13262f642368e1f176634040db81ab182630747848d5112f216344b78ed91dd239b472c85030636005c74b804915fa00045d98983130a245c2c483d112a61fec50d897915f2051412f8007006a20c4413890f0fbe048c01f82ed02aa1c1c30a80dd046a014445884ed1152015c5cb81a1005a1a24373800f0dae1e1c51b4051828a2bf464a807d0e5617ac3d68096809307747308e77064e113c3bb82e9066a09dc2ce8f0116e212646088e831d0a1a1c482839911fe0f344088222808309645d0403f86f6057200bc99317b239642818e1f00b50056030800117661fec50d897915f20514003825f15fa2bcc00a8a87080a005c2fb870711ba29dc4678a9d0a3e010445884e909da22a402b81a10092006412f88a900ae16840a287f115e60c241e88b2900a22bcc4a488630fbe048c01f8bf880a3328c2ab805115e62ca412f8315032e03940df89b7042a2aca028c8630fbe1f3c0918bf9115a17ac55980031635012635786c50d922c42020cc9508f628b41078b990bd5005e1e88001176610145438af30ff6286c4bc8af9028a097c4c18afd000e0ec41bd82e70b6e13b42a58c2712d6325451a8211002e2bcc00c825f038a314453089630846157c2ab85c50f0e092429180950db606f40738910802f233c3f8847b0846050c2f588ad14d2022455783eb07e6082414b851b071d005634f8ced074200640038af91a720dfc6bd806115fa0004006874b13262f642368e1f176634040db81ab182630747848d510ff6286c4bc858d12de3b647748e6d1cb2140c18d80510e0e005445884dd09d213b402080610e0e006457983090ff6387c12f8d3912f205142c6896f1db23ba45d98afd1af62ca402d8e970682252400b8941148e2a7402488270a3e16240f688dc8093218c45487df00ae048c5fc85a1007e0682020c1dd1cc239dc193844f0eee0ba419a82770b3a3c045b8849918223a0c7428a3d0d0e0e6447f88e504460f3200ace6d0d3e00646bd825f1a721d2c4c98bd908da387c0d58c13183a3964281831b0ff605142c68ed91dd22bf403083d9192a015c020801904be05141ec8057192a39645798d510ff6387c69c858d1db23ba47368afd00c235ec00a8e831d0a28f427d8399015a31540884015908e113c3bb82e9066a09dc2ce8f0116e22a4c24c8e971cee0d044a48e61196e012454e8a95003a0054334404995e6006412f814507b2013c64a830907a201843d6887307ee01bc0df855f0aae0ebc1da81370846090c55780f711b6148c12480ed059d010623381dd1d2e39844a48e77064e113c3bb82e9066a09dc2ce8f0116e2126451e81130bd6109a01fcc990bd60ebc020401780322bcc594825f00c221cc00b803f0aa201243ef83fb02460ebc64c401795fa25245798b29006a0c24039801915e62ca412f801700de06fc51b8557075e0ed409b8249155e05fc46d40738596136c1838123011205c4167405b9cda0c6c57e84630cee39843bb8cb705d20cd413b859d1e022dc454988471d063a1451e839911fe239411140519cda1a7c67683a10032001c57c825f1a720dfc6bd806115fa0004006874b13262f642368e1f176634040db81ab18263074281831b1e1235443fd8a1b12f205142c6896f1db23ba44c1837b09da152c613896b192a28d43798051022614ac0d34051908e113c3bb82e9066a09dc2ce8f0116e22a4c24c8e971cee0d044a48e61003a31b465e8cb8805b06cc16540158dd62c642dd8a488027382c57d8e6d15fa32147308e77064e113c3bb82e9066a09dc2ce8f0116e212640398c10801b33b4443400180322bf4003806100020034009801505da00b402d8001002a0034003801900a22be42c28c2280a300b40008afd000e2be41ad801912022bcc0e08671028a097c50d82ed0ff6254c490895b192a228c028405b95f60f5457c825f0382308c12186710abe092402d807710ea223445388a306f6021401a89011712136c2d2897715e61a9c2ad8519023e1c140a48aa5067630da02dc06115fa2bec1ea8af9028a006412f81c10486092400a8013001a308c2ab855f0ce20214041803509b6156c382805b19560b4c29385230a6225cc5a6809d07d22a9202dc35b12022bcc041808505da00540068afd12a617bc50388b107b2325402c80510bd6016c4468253056a3274157404b82761e52016c001002a003400c80070ada308c57c400195fa018400080771542030c0308afd00022a8403b8019000e15b462883d115f22cac2d4806f0f0e00b457c800115fa018400c80070ada01dc0468af9028a018457e800115420064003856d18a201dc1e8806f017e29d453f87fb0fba28cc50d85a90f0e097c55d8ac3017a032c57e8061003215b46288bf71cb233b41d0825f1a720dfc1788d7b00ee2cac51987dd0ff602c470484550d3e387c3ab859f0b1a286c2d4878700de3a5c5508a75150a3b6405e8f091a02012c4a98c050ca6124a065c58b15e61aec35a8953180a2dbc2ca80570af6192c32884b5034100b657d805311d222b459c82c5077a0b9c0198b2906ba0c542f3802d15e6)))) (q (q (ReplayFast.packedGroup 6 0x1f041e88afb061a0e141ad897e801b08f41c2808b1265001e67683a11a720dfc680868f150a07f440886dd0e96264c5ec846d13d627dc50a8ac91d2e2aec561856d024a39642cf8b1f03562bf473685030636001c02b8c79005a288406940079152147c5da8afa80030064003800115fe01844b78a15150a1a3c3768c3d008a2be4028805f038a1c1c4b18c510ce200344d28b4104da016c580400d801a1524135837a80bf25bc2ad8afc80a3001c0008aff00c225bc50a8a850d1e1bb4141804515f2006412f856d18a208f4023878713ee27ac6348c7900ea014457e8aa105ae21ca028c85f0fae26ac0248872808b000457f8a850d1e30f4028826d008a28544b7800700322be402f81c50e0e2c044b1867100b5017e0008aff00c22a14022896f0ab62bf202dc37b106a074c4e14051808a000457f800700c225bc3d481c51682250400c8af904be05145ff82010e0a1c1c3388068808b2b2400c856d000e2bf4022808d15f1012650a823d008e24cc0f7837a808f070c11e4045803215b40038c5100022bfc5428a1512de1a3c14186ed15f216a43c381c318d227dc4f58c7900ea22a201fc33d16cd00863838834802315b42b48be913fe1aec35a8898801f1d6c113400d8ad215b450340018032001c030800112f22be4006800f04be2bf44a98021150e22340088afd00022be40068021111a2a1c00c800712f2003c4a984eb028a097c02f803f0bee1c1c30a88dd119e04a4100842300061da201fcaf90002011c006401195f606e401f82ed0bee1c1c30a88dd10e604a458d8ab3037e004201fcafd00c2223454384eb0032097c4c1800707620dec17381a304861e1c57e888d09d6051412f8007143616dc0c281fb0b2e0cb40d3872b161d008600c800712f2003c275814504be0f44172803f12f20b941e88019000e003c4a984eb028a097c4b780d505a600d44568b2b0486157c2ab8249008e0bb445286151672008409b813f01ae206c063844708960fa42098b6707260a6a01fcafb007e0bb404d806f037e157c2ab8243030a32541248044807f1fec00c825f1306001c1d8837b05ce22b41218787030a0c9401f40478032097c003897905ca0354456824304921e1c59585570abe0b4c1e8800f09d605144c2898307620dec2f7803f19560614022c32d063e0cc423c80ff0bd6035c53e403f84be286c2db817b030a1b641988691027e1a9a007c4eb16b6051412f8af31722098442480b312ca149c167852f0a4607ac0d888770485003602280070002163457c8e1f19da0e8400c8d3906fe35ec006874b13262f64236800f15f611bc01f806115fa35443558f09003235ec69c8ced07420dfc006899317b2382c4048afb12de3b644bc8ee9176639b468081b70356011c70981031d2e32143ad80f3108e113c3bb82e9066a09dc2ce8f0116e2126473b8e6300b601845d98afd101e260c4c289171232231449789291a0206dc6a8888d150e0f540a2801904be35ec1d8837b02f21724613836f007a01246288a6112c60edc58787870bce230402840499a7229dc46e8a9d152a15e452486170ebe1d74358804880b718540e8405189da067a024cb6903d101160078afb007e00042378f0915f216346808044808f35447058d3903560242022c06115e6247c63f8afd1aa21aac70f80191af634e467683a106fe00344c98bd91c16202457d874b08da25bc76c89791dd22ecc73681b70356384c0818c850eb603cc423844f0eee0ba419a82770b3a3c045b884991cee398c6368cbd01ea2efc62e891a808339b457e84a711ae0d1c5a48044807f01840008ced0742006457c8d3906fe35ec006874b13262f642368e590b3e25e40078afb08de3c247058e1f0b1a25bc76c8ee9176639b468081b71aa206ac7098503003b0c6c009ce591cda2bf40098c8503062d947308b491cee2e6c24c80a4802b387c736814b15f9003e00c800715f2097c030800112f22ecc57e8a1b0ff6003c2b4883f09c627a44fa8c5100de08f40e087870e7a0054543888d080a2ddc53b88cf153a1cac62187df090e13142fd88dd0e92147c4314015801e01840008979003215a40038af900de20fc0e0873d178a12f434f8ced0742097c69c837f1af62bf4006874b13262f642368e1f08de38244048c1d13ea08f43c3867d18a227a46a18d511ab21fec2c6896f1db23ba44c28983176639b472c8bf506360054171815911521f7c3e78b07144214bc5a380bb03ba211c730844f1cee1ddc24c8b711e020fd414e833504ee19e44738edd14a23a5c48b87e9008e233c2c487e70e361ca200ac0190ad220fc03089790b1a25bc76c8ee9176639b46bd8af318fe076448f8273168e02ec0ee88471cc2113c73b877709322dc4780829d066a09dc33c88e71dba0df434383cd16d231b42e7400f9aa21a7c67683a1003234e41bf8d7b00c22bf4000800d0e96264c5ec846d1c3e25e42c6896f1db23ba45d98f091a0206dc0d58c13183a003c446889d1d2e005a007c69f19da0e8400c800715f2097c69c837f1af6018457e8001001a1d2c4c98bd908da387c5d98d01036e06ac6098c1d1e1235443fd8979028a16344b78ed91dd226144c18e6d002a254c0078a870d561014043875b1d2e19dc3bb82e9066a09dc2ce8f0116e22a4c42388e3196e00742fb87070c2a237453b88cf0252) (q (ReplayFast.packedGroup 6 0x2bfc4c3803314ea105457c803915e6254c01a801904be15b40a2894107a22d8420c841b15762b0c61188ad0fa6135c4d88051156604540408255010a18342578519012a25dc08b864508ea1f7c157871105620aec5d58c81043201740018761042e016405a819880cf2bec03387fb0c8a076a02fce850d86234c0f1405b99da2d1c6438b6517ce31b421a404b9cb201841f180191af633b477480051db22bfc2c68001082a3c240198af904be2b242b68d3907420dfc4c38a7515fa00e463e836713262f64236859f1aa2350c6ac8af312a639b474b804b02e60b7c11e802f0f0e230c0f286c304261d6c5a380de80972bf412f856d0002106420d88ad0fa6135c4c0823f022a021446181fd03ca02544bb82d50baa164a01cc14504be2ca45db4033809200040028aff000e291453f84151e12163420c841b1db200642b68ee915f234e4019834d047a1e1c03080190ada2b241a68c231a022e8c4f589f719da0e841bf8e591c3e3a5c6bd8afd1cda01141f180b1165200e43e78af318fa1a2464b86c11816199c4c98d431a2a143c5ec8c6d0ea6304c081850318ae0c6c02340399cda2bf400c80610ada2b245d181c1069a308c68089eb13ee33b41d0837f1cb23a5c55d8ac31af60f8c05888e9165200b43ea8b93005e2bcc63e805706f60d9c605885d0c2a264c6a180750b8a2f64089829108da29242cf850f007900ce67683a100320184564856d1a720dfc1788001000a2bfc0038e590b1a105476c8e1f1d2e2aec5618ee9130e35ec57e8e6d007200040028aff00c22b2400380330e2a359c3448b7b1cda2bf467683a1003215b469c837f14fe147472c84151e12163420c841b1db2387c74b8abb15863ba46bd83e3006a01446118b2918fa0d9c4c98d4317b211b42cf8d511ab22d1c281831b0cee0fd45b88a93108e0c5c7418e850d8639dc47d817d1cc2176c5e986db1c4e16e451c403995f6382403d869f08aa264c3ab8bd90071012612f8af8808f38543b18092808b39b467683a106fe0bc472c8e1f15f6382400f869f08aa264c6a1875717b2167c207831b0cee0fd45b88a93108e0c5c7418e85147a39dc1cc88e51cc2077458f850e807b1d6c06f40398b3e003a019cced074200640308ac90ada34e41bf82f10002001457f80071cb2163420a8ed91c3e3a5c55d8ac31dd2261c6bd8afd1cda00cc7368afd19da0e8400c8061159215b469c837f0002001457f80070a3a396420a8f090b1a106420d8ed91d2e3ba46bd83e3006a014411c823d184623a43c38b29005e079463e821302260d9c4c98d4317b211b42cf875b0cee0fd45b88a93108e140c5a38d591aa100ce57d8e090d3e11543ab859f003e29e4007cf0915f6103c3fd831b0c8a19dc0ed83e4801b326c16240078836286c4898afb176a12843e9400580322b242b680010d1e2a1450a8005038a29745338c51130205dc0b781730f0e2b640f2800700722b2400c80010ada2a1400281c514ba299c6288af902de05cc0bb898115b22854347878703ca001c4c381750e0e1c142f7864515762b0c3e98afd0266171404a84d700fd001e50a868f130e0f4426b8839005230bc04281150ffe1bb404a82a1045a17145d5838a800b001412f8af8800b0114542868f00322b242b68001130e00144538b251072036c00383d1083610fc22080510019001e59b87ff04da001c1a68048800f00044c38061150a1ffc59b80190ada2b2445388390966036c3068a150d1e011c0b78173086e10e417c82f301c2063a002ca850d1e00642b68005069a08e411e8787126618cc0038b1106f625c457e400793d627dc0228a15150a1a3c00089870066018456483d11cb233b41d08d3906fe0bc40458a85008a087400080a713f63c2468089eb13ee0d3474b80190ada3ba46bd843f08321634220843d13220e1457e8e6d06b6135c39c8af9000e06d40c6827f174e2f6436180b118fe0764232846d081e167c0074033966e31a463c807511522bf2002c045142a2a143478019159215b4000898715f200140ab83d5007a0184564800502ae0f5400c856d150a00044c38a75142a1a3c20d8419088210f40198145128228543478173133622b457e84d9047e049c579848d03f2254c04a8592806708e411e80471846070447488c3031a064c0198afd005a0ef45e0888b00ae0c542a1403d966e011c0e18173130222b4474810b0775001650a8a850d1e0064564856d0002261c02d806107a200642b68145150a00044c38a75128228543478415083610fc20c8441087a014411e80471266270c56c8005011600f4576888b00e2280c458804a80b72cdc02381c302de05cc4c089b10382051a028c1731336135c64d4045808a097c57c4045800228544c386b30882106421f8a85003215b402288a7164a326c4cd83d1001901160008a15130e1acc20a8f09087a110420c843f08362a1434789a11df600642b68ee9008a01845428001130e29d44a08a150d66110420c843f0d1e26842b6817702e6266c57c8145115a260411f88c303fa079404281f905aa0f4403587c30709011611c823d0f0e18cc0fe804513ee27ac02887b70f8209e4140837b15f6217c1768057005901464f589f7000210f400c8061159215b46bd8af91846070400387bb04c602c457d40459266022c3c388c31386079401e82d50f86) (ReplayFast.packedGroup 6 0x400184151aa20064784858d006a0f8c70f8ee919da0e846bd80ab165231f469c83671a020dfc4ef8c0b17b206ac2368c130206005a00dc30916521f4a007c001082a000c4c380610e0a1c1c2f78a0715f2051412f8a1b12b602e449287d516821bcc38c80391042153c579400d80c20004001841507c200d457c814504be261c5428a15087a2d0c31887070e0a1aec1bd857d0bde12942988921176a05440a18c2f0fa500164ae86bb150a257435a8c3e8007000c00c8ac90ada0f44405835706b6266c57c806f0135000e00180190ada00040028aff0832105455d8ac3130e2be412f800d038a1c1c3828a5d0ee608fc45585ef0c8a008c00c8d7b00c215b46768001000a2bfc20c8033000600340e287070e0a17bc4c38af904be1dcc20a864500362f64628817311563c242c6841b1db2003c0128a1b1c1500961f18e1f1dd235ec236880914ba34e457e8d5115f222343558e6d15923a5c55d8ac30ada33b4184835b010601fc0cb8af318fa025445e83670b8a2d143aa88ed11e2307430b866f0eb62d1c63686771c26173c047400f8002261c00c800315f2097c2b6800d0ee6001457f84150e0e1c142f7864508320714455823f14ba2aec561800e80472bec50d800e80372be467683a11a0206d2007cafd111a0c241ad807f15e602542e2899f02661a4c3ea86890a6a2c040ad8b0e801b000c57e8ac90ada34e43558e6d0002001457f858d08361054774802500c22bf40018001130e224c00c8af9159215b469c8d51111a1aac736800515fe1054784858d16c2106420d8ed91c3e3a5c55d8ac31dd233b41d08d7b07c600e45798c7d12a60d9c4ef8d4317b23564236800d006a254c56483d5150e2be444688cf0032097c2b6814515fe2aec561834d13ee27ac5d18099047a308c05881c111d21e1c12687df0faa1f3c162802d077a11d41bd837306e20db402b84e90bee2c4442e88dd0d222a2431584570262054c552400d801a286c48989e313ba382c5da8809115a1f4c26b8115012a04a400d8c1d0206003c71a401b8eb619dc1fa8b711526211c00d8b4717ca2284510401b9c1634e470f8ced1c2603cc7138022801b01841f180191af6000c57e8ced07420004564800515fe261c4498af9007231f41b389df17b211b46a8825f0ada34e46a18d5915e62a1c44688cf028a1aac73684151e1216345b08ed91c3e3a5c774800d02e608f4461805b1826006c63e8e1f19da00f43fd8e0b1c262a346808c0a807b2bf4579895318fa387c50188b108ea34043ef8c0b0e9e243c28280f08037040c079842e801b01842b68ac315762b24002800115fe000c57e8af9130e224c01c825f15e6254c543888d119e05145b08419083622b43e984d7136226045598115047e183425788c3012a11d409485750fbe07843888861117e0032007cbe5168d003631588dc8007000c72c8ced07420064030856d159200040028aff00660bc42c684151db2387c74b8abb15863ba44c38d7b15fa39b445288a306f6003c00c8af904be0184564856d028a00044c38003114e18340028aff082a2bf445288a306f6191473683d1077e0c5420d83bb14b629345338e5919da00cc784858d16c23b6470f8e9715762b0c7748d7b07c600d447482c5001a260408a823f04aa0c24042851b0a3202545798c7d12ee0d9c4c98bd908da167c00d81bb15f9006e00d8a1b13ba382c08c88090fbe2334742875b0cee0fd45b88a93108e2fd44be84e90a5e11d200dcd39114a228c1bd856d159229345338f091d2e2aec5618ced11863404605866700361a0c2be8c6d009a321c281831b0cee0fd45b88a93108e3a14361890311f6176c0ad400f95f6382450d869f08aa1d5c2cf800f17b2221c4c94033874234e41bf400380c22b2472c8001000a2bfc20a8f090b1a106420d8ed900323a5c55d8ac30ada3ba44c38ced074235ec00187070e0a29746288af91aa217bc0bb8173133634e432284d70612021403f837f15fa39b45798c7d12ee02541b385c50eaa1d2c4c9890311f62f64337861708da2d1c636859f0a06173c18d8b69008d000e67683a100323ba40028ed915fe163400084151e1200cc57c8061159215b469c837f130e29d472c84191d2e35ec57e8e6d000601840008987006629d457e8a951cda33b41d080191dd2001476c8aff0b1a10547848af904be2b242b68d3906fe05144a08b610832106c74b8abb158635ec50d8913141e278c4ee8afb1c162ed41f180350072308c45687d309ae065c5798c7d00a22acc11f811504aa02141b3851b0a3202544bb899317b211b401e868900be02dc23a87df0e22078c5d5403d9dd207f4317855d0ec2193c41187df016e11d2001c003069a27dc4f58ba31a02308c02281b516520f8c0588bd918fa234c236836718163a142cf81ab0079000e0308afd1cda33b41d080191dd2001476c8aff0b1a000420a8ac90ada34e41bf8e591d2e2aec56189871af6019c030803315fa3544000898714ea39b467683a100323ba40028ed915fe163420a8f0915f22b242b68d3906fe396470f8e971af60f8c01c8af318fa0d9c4c98d4317b23564236859f00961a24001817305be00bc02d8503063610ac67683671a86356472c8847062e3a0c74284fb1cee0e6447f8b651cc22f3c5a380f9196d000e025868915fa00040308ac9000a))) (q (q (ReplayFast.packedGroup 6 0x147404f80950a662c02006c309165222b445540098c522e741a680b0800b000c57e87dd1542006457c825f14662b242b68001143600140ba84b3095a27ec30086710b5201bc1ae806d0f0e009a002ca1b00062bf43ee806115422be412f856d146600044c3858b069a1aec35a8773174615f40e08a75150a2bfc3e9873f08d5000e004806115fe2a1400089870006003400287070e0a17ba006c55b15f9001657c8afd00122bfc50a8001130e000c00c8925028a097c0308a850d1e1bb400284eb0ab6071400688a3168229ec2988c9517fe081415486cc801b261c0e28707047212c441a4009800a13ac0018001130e018420a8b61001a2a1c57c81450d7e2bf423a888d0fbe14ec5e8801315f601840008987000610540068b61000a13ac57c8145150e1afc23a87df15fa223429d8bd10026097c2ad81c517fe07e453d82a90836106459c806b001e0b8429c800907aa2ef405a820d040e005a007c061000600044c3800d000a2be457e888d1682097c0a280d5176e31f4579841908362ce420a8b6109d62a1c35f84750fbe14ec5e880130ab607140fc8bff14f63c247748ced001e0f5476c806107c600646bd83a106ce277c5ec8e0b112e01ac35682a911ca025457e87df0d5639b457c825f1aa21634275800905a632ac5de8bad016a08341038d390eaa2d1c709889b0eb21d6c00b86a918da15cc4778bcf0b9e2da433d862111c6211c227877705d20cd413b859d1e022dc424c8e771cc6340420f401785a62de41e0855707d20c643b28b0880271ee4050400987de157c004400d800a000c0008afd001a1fec406881315f62c0406a8035015500360028af915fa051412f80010832106c20a84eb0006261c503885110aa242c3e988ad09ae0bb4042808300fe25dc04a857307320034000841b15f2097c00284150006261c503890b09ae1f4c042897710aa214403f80950ae60e640418419115a2bf40a283d116c213ac16980351376169421d803f059e004c44e8531151e11d405a832d0331004e12f890b0fa602144dd82ed15fa05145b084eb130e0b344af8475063a0cc42348531013a228c62f400d95f6286c4ad892511460bbc547400580c200345438af9000600044c3801300c200345438af90002261c00186bf028a10545b0800515f6286c3fd863112421aec35a847511321f7c5e887b912b5004e57f87ff164a1ef43c6853b17a217bc00b400f964a25743b78bd106f5001603083e300021054784858d16c200345438af9130e000c35f81450032097c70f8ee919da0e846bd8afd1cda1aac446855b168214ec5e881c5001e00e42f781f917fe382c5798c7d140e02544a983671162277c23a8d0117b21f7c605846d10121d3c3888b4503563074709875b1c4e2f4c079884700263a5c00d888d0a762f442f789710009006e76c844f0eee0ba419a82770b3a3c045b884991cee39842ee88b912321c6448b401380c22a1c2ad888d1526126c3bb82e9066a09dc2ce88b91e021c645b880171db100160108004801b003457d8001130e000c3fd8af900c2006c72c8e1f001a2bec34f8e09003235ec67683a1143600044c380030ff6249457c825f1a720dfc17884550eae167c490814507b2015c64a8d011dd2018420a8b610b1a3c243188a070d761ad451a801d0a9a2d0458f894106f211d44c987df17b2103c6a881ab03ba398457d834115fa39b44a48a95063639dc430832710d2219c4368be51492044c358849916d2004a00ec00d15f6286c0018001130e105431886b50d763c242c68e591c3e1a7c70480191af633b41d087fb124a2be412f8d3906fe0bc422a87570b3e24840a2819f192a340477480611d2e2bf4736857d036a2d045ec8941081e0c6c00e81c50e0e08040a680b51db213ec03c401d80c200640008af9001a2bec50d8003130e1fec490825f124a05141ec8afd082a35ec67683a11a720dfc68081b517b23a5c784858d1cb2387c34f8e0905e211543ab859f1dd22d0c76c8015003e06ac6058c7d009e0c0a00dcaff034a1eec00b8b4315f9005e00c81c50e0e19c441a401389360f343bb868705d20df419a8b7f074d003600c800d15fe28540308a851dae0f8401a83e31cb22be40a2825f1c3e000c7748001130e33b41d08d7b15fa39b45a181c50e0e1c1433885ef106a3c2431889251242228c40a87731716340464a819f0a6229ec7058d3917fe02d41bf86cd163a13ec30c81b502361d5c5ec859f10121d6c5fa8847089e1ddc174833504ee16747808b7115263a5c1da83b7022e0314189400d9cb201841f180191af633b40008af9003631f41b383a110e2264c5ec846d0b3e1054784858d1c3e000c7748afd002600340078ed90046382c6a88e6d1cb234e43aa81ab12da384c00e40138032000457c801b18fa33b420a8003130e005c74b880f140e3404605814511622d840308afd00aa250423a87df113a39641f18d7b07420d9c4ef8bd908da167c5798953001a3b646a88e6d1e12163401a825f1c3e3ba42ad80ab000e0b9c0b98631121e1ad469c81ab0a060c6c00988271042162431b8b508027382c70980128047340460540179cb201841f180191af60004001841515fa33b41d08af9003631f41b389df17b211b42cf800d1db23c242c68e1f1dd2005c0078e0b101200540208732802f2bf40068ed900c2) (ReplayFast.packedGroup 5 0xed40038987130600340d4818703022cd2007c6cb0d8e2c441bd400d92922be4000801902c22b141da83b714361fec12f824b048607045b1800308fa16b4276833306f61f7c3cc81690062013c0c48af2801338246a884111cda2bf436e81b51a862f646ac840f002a0c6c5a3867703062d943bb8b490239001e0b089210cba25ac0158796800b0004125803b18ce000401d83d115f2006412f824b02c2090c47482c710de2b1450d87fb00c22d8c0018b43028a001c543888d0022233c4c38004800f000401d83d115f2006412f824b02c2090c47482c710de0a7c0c58ac514361fec0308b6300062d0c0a28009000200ec1e88af90032097c1258161048623a4163886f03161fec0308b6300062d0c0a281c1037e2b14453835709ae00b40178057059e17ac4548345021e22c4003847512821422004c00d113a003c4a08005130e1e9c4908008801f14243d6806300860192006c03b07a223a4163829f031605841e0812b000e261c490865d00130e344b5400780760f4447482c710de05142af855704be058400380630a46015c1808c4a800f05143f883d104be092c0b0803b11d20a7c163886f000a022406880af01fa03ec488400598b20674031400380322be412f80010ada2252000c061000a2a1c0018001130e006457e807715422fdc4468af9038a2dcc12f823902de05cc57e83d11362135c0148aa701d5001600282e1000600044c3806100322bf403b83d1000e002443a88a704ea2714452891d16aa18042c2837b062a003400282e1000e01840018afd00ee0f440008987001221d44e2858515f600d4453891d04ea22941bd8106801b2bfc3478a85142a2d0c3768283187a28143828b010f9228c40eb81d303aa1f2c4da836b0f061e1439381f28013001c1e88019000a00042b680a915f2042c1ad899b00de2ce43fd8afa800f01840018afd000a0b840008987101a204c5808007000a2034030881316021fec57d8afd00061f74519807707a2006455082e10002261c2b680a913ee102c029874906ba01244cd8a75110208e454280a715fe00b44d88057009e262c42d87d115e621fc0608490800f2c545a180090ab61ad457f80070c61001600280030002261c03080191466281c25884b315f220fc0e28afd001301dc5508aef0c01001600080190ada2b241e880051016042c1ad899b15f201bc04d400595f2000c5198019159215b457e800515f6014c0068af3180a015c00487890fb1002600180190ada2b245198af915fa1f740028afb00122bfc029800d15e6301402b868b12a600d4550825f157600044c3841b08d605dc0b9899b00a219144d884d700fe)) (q (ReplayFast.packedGroup 3 0x28cc503400580322be412f800104960584121800505d60b94456400580322be412f800104960584121800914361fec57e800100c22d8c001824b07a2001400382f7011223640058a87111a10143578a7710d621a428280a30af1002e00c8af90002058400383d104be092c12181bf006d002657d803b11d20f540c584d10191001e00c8af9000205845628a1b0ff62bf40a28b630006097c0038a87111a2f5400888cf130e316400784ec800f1a7c70f801915f200040b08ac51a0234e4208800b1af62bf40028e0908aa1d5c50d87fb00c22d8c0018b431db21634774816d1e12157c2ab81ad1cb2167c1ee80091d2e) (ReplayFast.packedGroup 1 0xaf715e22bd4030800515fe25bc542800300022d8c2ad8afc800b00144bc800115f20064001816d0736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000008000004060001000000000000080086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000008000004060001000000000000080086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000008000004060001000000000000080086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 103, 156, 173, 174, 182, 207, 235, 243] 0x8080000008000004060001000000000000080086000000810000004000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

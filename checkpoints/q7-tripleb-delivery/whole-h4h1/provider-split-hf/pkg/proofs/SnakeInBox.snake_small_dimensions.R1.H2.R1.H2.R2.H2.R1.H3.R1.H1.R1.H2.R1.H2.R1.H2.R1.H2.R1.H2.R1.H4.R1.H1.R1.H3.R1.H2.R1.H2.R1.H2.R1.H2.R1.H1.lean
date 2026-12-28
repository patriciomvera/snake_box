import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1121ed)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1181e9)) (.fork (leaf 0x13623c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b23542c855)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be35c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1141bf)) (.fork (leaf 0xe619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2344580d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xee19c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21842c855) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x10615d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf616c2581b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469853)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433847) (leaf 0x12789e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20238440861)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe15c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac668cb)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e851) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c434851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x106a0b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x20230440841)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x114a27)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac71863)) (.fork (leaf 0x104a07) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619c32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1171b9)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1341680d)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x114197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c668cb)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642a819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x4f01e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b849) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31843) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf21642a849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43685d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be344678cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x17e2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232463889)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021842f85d) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e23c4580f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346584b)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xce19431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45788f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822e45a899)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c428831) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad625b8b8909710ace4608adb145909fe13f8b26855f23b452d42a3964a0a6c5c6835085370d54592429588ca2c9208cc1190ee22caa148cb1d10d20a42149c5ab16590a4658e866314ea1e82147c2e905c605f2038cb2b096612ec03884f103010a2e1fe83f903010a264a4894303050a1e24585b2850b126c141c5e90b4d09ee4e0827a85030e941d3817c84ff05944c5827b938a060a13cc5e9013a08da13bcb7f102509d62f585a684e325a44b6817e84b3169c129c3a1073e05f2120c24116de08f2127c93b16490596593898702ca262a121c391071a05f20dfcb2905de06fa11ac35b06c20602119cfd91fd106d60da8e18846306d470b422f836a3852116c1b51c2508ae0da8e10833306646974229833234b2113c1991a5508860cc8d28843f0664693419d833a348210ec19d1a3d086e0ce8d1c8417067468d4207833a34620d0c1a11a0508160d08d008407068467f4201834233f20ffc1a119f507e60d88ca083ef06c464f41f5836232720f9c1b1193507c60d18c7e835306a463741ef835231b20d5c1ab18c106ce0d58c5e833f31440d9819f188507b60d98c3e83d72c5446541e996321dfa0f3cb190d9107962278b2883870abc4638b2a838325d45948461086d06fe2248438837b0e6c0be41bb964a15740dcc2c9069906de39f8741167106d670680011c1d06b64af89631671069e5078a1102fd00fe5918329007e0cc20d2cc7718f2024635c8091164d068667b818919f1067668a812b1a2d066e6828b671a0d0666691818d1a4903be3748b208187332c061400b801633746658197001606bc0d88cdd01de32446508cb30016337c65d8cc4832f32945af8ca681df332c6438b591911002e0da80ef0362328c0d78c95035a32140d48c75033606640ce81a1034a065c0058fe71fca3012005c00b1825065e0cb8c20834b069461541a1834230e20cec19d189106660cc8c588337069c63340ef836206bc0d181a9035632dc65c8ca7194232446498c89190231bc63081b7033e066c6208c43187a30c40778c2e836f31446268718836b32ec66441b3836630b40c28c2e8367066c61841b1992e062c64c41af834606b464141a3835e06c40d1819f0336314c62a8c4d1882310c61e8c3101da30ba0d8c1ab18c506be0d48c70835b06b40d581a718c906b60d48c728357316c0018c5c835331a40c38c6a834f06640d18c56833306740cc8c46833b06840ce8c36834306940d08c28834b06940d38fe51fc6300a0d3c00b182106960cb8c1e834706640cf8c44833306740cc8c34833b06840ce8c26834306840d18fe31fc230020d1c00b181d06860cb8c1c833f06640cd8c32833306740cc8c24833b06740cf8fe11fbe2ffa0cfc00b181906760cb8c1a83370664611819b033a3f747ed8bfa833b002c604419b832e305a0ccc19903363f7c7ee8bfc8337002c60541999832065e58b8c1480172c4c603400980122ef4005419580122eec005419380122ee4005419180122edc005418f80122eb4005400780122e0c0054005800a2d24003418d800a2d1c003418b800a2d140034003800a2d0c003400180022d04001418980022cfc001418780022cf4001418580022cec001418396322c5459a4181962e2c4c599417f962a2c64598417d96262c5c597417b9612002a0bccaa7001505de472800682e7238c003416791c2001a0b2c8df000d058e46e800682c3236c003415f91b2001a0aec8d7000d0556457800282a722ac00141519152000a0a7c8a5000505364518002828f1e3400341458f16001a0a1c789000d04fe3c38006827b1e14003413b8eae000a09cc755000504de3a88002826b1b5c00341338daa001a098c6d3000d04be3688006825b1b3c00341298d9a001a092c6a30005048e3508002823f1a7c001411d8d3a000a08dc699000d041e34b800682071a5400341018d26001a07fc691000d03f6346800681f71a2c00340f98d12001a07bc687000d03d6326800281e7192c00140f18c8e000a077c645000503b6321800281cf001c320800481cb001c31f800481c7001c31e800481c3001c31d800481bf001c31c800481bb001c31b800481b3000c31a800081af000c319800081ab000c318800081a3000c3178000818b000c31680008183000c31580008173189400440b78c46002205ac621001102ce30e80088163181400440af8bfe0022056c579001102ae2ba8008815311f400440a788f6002204ac4770011022e16f8004810b0b74002408385b60012040c2d7000901fe16a800480fb0b4c002407b85a2001203bc295000101d6141800880e704fc002407182720012037c137000901b609a800480d704cc002406982620012033c10300010196080800080c703f400040618172001202fc0b500090176059800480b702c40024059815e001202bc0ad00090156055800480a7029c002404d810a0002025c0810001011e03f8000808b01f4000404180ee001201fc071000900ce0378004806301ac002402f80ce0012016c033000100ae0188000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x166e0c288ef0cf2193a2caca5f17da295a2afc55f189d07d60fa8cd4860f0c1c7d64591860e3eaa2c7c1f519ad06960d28c7a8a7f14fc64545898292052c0de4041964600ec020832a887709241238b2303020a9c21d833088cf0bbc17982e508ce295a2c2c90d164516067c3856f1f1115fe10a8b69043115f6460898e8af73a041b18e828a5f061c1c8852e8af336d44188db68aef3b4c4e38ed480ff2c8c194807f065515d63f081d1030615ce00281808ae337cc0d78df08adb370c6e28db51b6e36a45c08da08ad73a044a58e828acf275459c432d865a2c8a2b2c88710a1147e5378510887b0a2428f8182886f10f45c9843688f72c94172846508f5158654e843514ad119e54e8b2488332cac15585d109650dce4e189bf16710d4e4b5896f05070a0c596432596560a9c27884b683ef028c2fa823683e325ac59341b1848a08fa0d7cb21111d068e23284670d8e1c8a0d0c3251659067620c89c7164d066e1a98b24823306143274117822e046458e4199964623b4536891281873a041b98e828017066c2b08199033a06a468981a103ee07c400581a3035e06c46798ce119ea329465d80c3194e338c3778c78818731fc64980c3194e338c6448714818732846478c9f196a33140618cd883e307c46578cbb198507de65d81f7198a336c0058cf48ac334c469d419b9a9e35342b08d3d033634fa2b0c1a91a1e087411482059a6234e20d4c2050ac207d466d81a903ee331a2b0ccf103ea33546658cef19c62d8467041f5835232ec66141ab833e32aa0d4c19f03e232c20cfc1f50ac215940d481ab0abe067a2b2c1a518f9158629f8c8c8abf2c7c626867d189515666ff80071c01155e71c80051c75154e72385531c8e39241798b288aa72c8c2a98e4716520bfc7244553964a23c472445499e1a0d0478744718a9211c45958f7f150e3df22a4cb230a9211c45958f7d15123dfa2a4cb1d1efa15347bf44719efa101c7bf4307860e3ea42388fa6860f2cac1838fa909063e9a183c307165915167e481951f9507e67e880091fa507de0f88cb503f214fc0d78c9083e307dc2a281a503e1151629f8c8e8a8338b41658e2a80e32cac244807084d336d41348db68a7f321c0528c888a6339ec7478e911d023a0c73a8b9b1cd514be04680868a57060c0c581808a4b19743d4451f9176244a289c00105d6144a28ac1770305142e4a6850a8a270a7c14b451194be2fbc52c450b92a2060a284ca6f14b9141e36f86550c9d14064b986ad0d4913fe5958b25117e28d40b08177126d13f609580a5105608da27dc46f09f31b7436f817e89ef23b45368a5c89eb2c9c35986df131205340bf44eb9eba13ec7af44e1963e1f1c09e811b0305136e59384d917e6263209ac12f026a1c9226cc985164d04f658f81eb027a1f1a268c38306f20602267cb1f11221df40f544c59646153401f44218bea1084260c069095f026c0c044218242108224cced31daa0e7c4ed8b26892f2c7c0f587c7025604f40f4449583a205a2249cb2d15862fcc56441bd872e06f2242c06100ba084a241c5bf090311c4595447f8b5a2cb223ec8870e4511ee592823503020124151407b87d201ec1f744798592137a23bca07141205fa23ac7a3163911ce592846d009e0d321d4c3a9165111c656f85c3165911be393812d08d71ccc0c1443b96460914123824b03020dd421d8b3688c721b41378b1c88bf2cdc1398245047911560f2870e88a72d4c10b444f848e043c10c4445824e08da21dcb230a620ddc198443983ae021a21ac8f911f605fa219cb2b0a6e124c259443189e213cc0c0442f92ba259c0c1442d964e262c5f3898c825b1c9c0968722885708d41954429930e2c9a212ca2d16551086123823e80d308dc11e8069083b09240c0441b84f60fac20bc9d713ba060a20ac9d713aa27740c187dd1671104653688f314b1101e2a48a771645044608882b483d71f1458f416596462c9c0b28987038607aa1ffc2c9164905060c684f3022207240a043e7858210241f543058bd60c121f2c6ad0e1100de01b8b1d163e0f6e590886907b50c1e7d38fa9060e2b8c59343cb8aba0f2a1f1c86910a50f864e889cd03050f764798a0f14b10f6e59086e1110e21521ecc8f312150f5e6b58d80879b36d41268db687970b241ac43c3978e1cb21e0c85b16410e9e4c78b268747047409b817e872b256c1ca41919f2206447c943a18ec605fa1cfced307fe3b521cac73714050e2e1c485aa87032ca421d8b9f086d0dc67528eba86ab3c6c0c78f1c86a32a7453143459f660d121a7cb29073210da1a5c49b0b4d0d265d085ae85bf0b7c7de434585be3eea1a0c9ff08de2c9219fc88716410c962d88b7b0b4d0c86190872882cf2c8c0b3817712110c865e2872a863f2c74434831e85630ac419043238de61bec3944321918a2caa18fcb1d0f46050c3d0431d88ba2c9218dc9ff0cf60b5a18cc6dd0d490c5e21c8b28862b17040ec85ac861f17042d6430d9eba13d47af4309963a1ebc3d143079f4e174c7d4430583b216ca17acb2312162fac48442df9f6e064c7dc42dd974e10fa16dc67b05a90b66407880d02fd0b464bc82d085af1c8c5e8872485ab221c370872285a72c8443488870dc22152091c12302fd0b464bb817e859f20d40c142cd886e2ca215cc43b16510ade5778af51671) (ReplayFast.packedGroup 6 0x193e7578ec28c9b3a1c74e464b83de39c2324ce5b1ce1156672d8e768aa715642a946479b763742322cdbb1bad190e22f8da48c8336446d2463f9b2236aa0ffc1ff1b0118f66a18d5c801f003c6ab45719a86355a2b3c55f0c9e3bba2afc5570c9a3b6a2abc5410c963b122a0c5410c923ac22a0c22b0c8e3a7a115c20b0ae23a22105c1ef0aae39ca0f7c54103de082c1158e228a83150472e41ef8a5607bc3228de88a5713ec3218dd289f713d43208dbc89eb117c31f8da688bf117c31e8d9288bf07fc2b38d8282a30394071813508de1b7427d815109e9087e5bd85b90b6a117a0ffc0350abe35b201ac00f043e3562007c20703fe3512006c00f001a0614027828f00690e564f0818f07290e0e1c1894f12b20de429545758fb607242ba46b19642221c37688508a8b2a8c3c14471960a2332183cb050fd506ce5828a8e833f067c66881b30a8a33a2103c19f040e11c4669419183220c1a32dc65b060d19a60c886688d5f196c33446ab9eb63db2354cf591ed91a967ad8f6a8d473d647b546a19e6e3d2a34fcf371e911a7677c82308d373b4477346999d9e3b9a34bced11dc91a567678ee48d273a9475e46919cfa3a4a347ce7f1d251a3673f8e948d17089c73341b59bba06d2344cddf03691a1e6d98dc68d0b36c46e346839b663722340cd891b3919fe6c58d9e8017002c6bc419f8cfe067c656467f995233020fccfc103f108a67df81f8843b3f047e242059f7e3f120cbc1971ac107b60cb8d5e8017065c0058d62835307b46a341978cfe0814114821d032e06a4688467f83da352a33bc1ed1a9107e67e181f885bf3ed416f43079f4a0c1a334cfa3060d16467d085908cc33e7c2c841919ef6064232dcf79032114fe7bb853e8ca73dd429f45259ee614922a4cf710a4908c67858230845f3c2411743559e0e0d542a48f1486ab0d54791464f9dae1936760864b9d5a192674d86479d0a15c673785578a823962113ce29044d088671382208437389410d45539c42082a2a0c22b0aa6155c70f85411c5d155e2ab8e3c8aa7154c72541b59bde06d2100cded040107ce6f581f28ab3379c0f7422b8c8a08ac2ac8de50ae237d22acc5591c0519166e786439b7219066d1863f9b1e18f66bf85679ad2157e6aa821f83fe3502103cce7036507fe2a2855f043e081c6848ce503fd157e6988d328a8b333c238cca91979069661e81a4846730ec0d241f9846607e42a28fce83f307e47eb4233846611c42a28fcc88e307e47ea419183223e3c2388f84832306447cc453f8a7e3e342388f828a7f06447cb45258a4a3e2c2388f808a4b06447ca42318462152478c423186aa3c9a117c22f0a923c5a117c3551e4908b611685491e2508b61aa8f20844f089c11685411c6d08b62ab8e44844f154c72942218442089c2a08e34844f155c72142218aa6394210dc21b0442150471942218aae390210dc5531c9d082e105821b0a8238c210dc5571c7d082e2a98e4c836b06d410585711bf9082e2ac8e0a840308c410085711bf508062ac8e0883e708bc0f985711bf107ce2ac8e0683df08b40f785711bed07be2ac8e0483db07b411381971a1a086a0f6cd311a6d06ce0d982210416080468541b39a6234d20d2c1f30a7e06940f781b303da157a283c43502fe19d4283441593b6105214ac8f711da0a541664259965a179c12c4439830e027421c44999da63b5424c8566832b2c9c35989d3131506260ca8b0a8217144452f856f164904160c4848f02160412280cb1d0faa1492229c1870a01113e123810f08a6113a279cb1d007612521ffca9f153a0ffc2744087830e02840434111965613cc0884051963e013c0288b25153a1f12004c00916210f9637283e48c370d041a74319830e0c62142c285165916be671873919c114e63858bcd0e2105be22681950a72182c30d416d963a05b45b1816e8b572cb42d78ba70b550ad615a8b2a8c77215459040bb831602ea31cc7c7163d18de3e68b1e8c6b16bc59645a78b4e2cb22d8c5b1165918ce3e48b1e8c631f2c58f462f800222c2316ca2f1655064e0c98b028c5700144744629926a2c92313c1950c3511062208b28887f10fc594462590ae2c82311c853164118860c586da8c3f2634593461d93122c9a14bc001052d079e05281e68c33262c5934617831e280a30ac9131645184e4888b228c0f24dc592460592722c92259c4b31655180e0c48104879f0f3c59343d387a62c9a243c18f090d0f461e88b268c03061c043432986522c8a2ffc18500690c9e1938b2285c3001417044bb89762caa258c4b1165512de25b8b2a896b12d459544b989722caa2fec16d163901e6001807882d305a458e417182e22c720f4c12b03d10a360c48758800f001c146433186622c8a197c32f16450cae1958b228bf31e9c58e45f392122c8a2f7c7a11639179651a8b2a8bc7242c59145e1832a2c2a2efc90f16450d5e1ab8b24869b0d3459245dd95922cb22edc009162117665618b2c8ba7216459045cb94562caa2e4cacb165917165638b2c8b872b1459645a98b522cb22dfc1870d49163e42d8b208407215459041f590a22c820d5c0090c4d065e101819719d633846718738832f163c0fa8ccb197632fc0cb81aa87c33b4c1f08ed48b6f214c590416b82d62c722d6c0bf017a05f22d1cd650fb2359a159c2b31655))) (q (ReplayFast.packedGroup 6 0x28c11b4123965218440df40f581ea054c09148519cd62c947458e8d0ad6395c32441738c2a1d2c0b98182909727942288b27070a1102424cd651ace07240e88180908f11b4422c0a307d111ae398846a80db05ac03685fc80df0844037821490872c8c1528330908319ec39346f3870e0b1c379483f963a1dbc53785ee907b3d3435186af05be3d547b386530cc20d143e747a58b7a1e9241dc1af110208fa3e9c18d03051ed65938ae10f711d8659387b50c391a76370858e846708cc3b0465b8466196a332c7d30d3908b633287d30459149611985248a9308cc2a443558fa60d5233bc5810ced154e277855283df160427781a503de39da10dc4ef043513ee2c081a509f6375a110c4ef04411a2e277868a835316040d441978b02065a2a0c1a509de16042a08ec28417160427781a50415192e0d2858109de192a321c581034a190a27ac581034a13d22abc1a509de16042ab422b834a1604277822b1d39003e0d28581001d14ae2c081a50a5520e60d2858109f637420ffc581034a07fa01ac581034a00d2103c581034a081a0cfc581034a067a22fc581034a117c6d5468180161a0233fc00b0cfd1ae62c084ef034a1ae2357c2330d5d064611981908cd308cc334453f846614fa329c2330ca51a8633286a08d3f199434f422f8fa608ba118c7d31df608c241bc6651e6517c63328f3485631b94373817e8387070c1588b26835717c42ad846904fa183c0d548358dca1b9c0d34833824e180a418c17d037a0b1c1f4482f90ce205a358cb210d62221c0bf86eb03e920b60b5803302e115962b28b208dbf1b7c08c48258dbe1c72411c3cd1b85202e5328a6b16711976070866d08dd140658e85010cba1f54405481b908e210c0c1481988ba0b3240bc88710b9204e30e8be30c3120464b8897302fd202e5eb847490133a041c18e828feb06bc44081d90481102e201840b166d1fce17582f102f91766596880715f217623f6cb1f164a2a743b88756886f10dc594473999c61ce4670479f964e3aac1cf879e8edb1b643b6817e8fd73da47a68f5086bf3d743e18f5e86bb0d741af8b368fd308d415f83568fcb39b45928e8f1d221f8e2bd8e750fbf395472f47dd9d163a342bd8e550c911f5e16f8661068a1f3a3d7c8eb11de05fa3bfc8ed14b91db65958adb03db22e4212400b8b0235440f6800a8ccb3ca42528f2a8b03341408b8d06846716045928f890f5d06963b681a50cca08ca3b6cb1d0eda069433382328edb2c8c119803d034913be2778b270eda1dfc59147d39dfe114477e47cf9f8e07e23e6c55d0a591f2e2d18d3e8f930b243e3c55d09bd1dee58f877b0fb618c23e2c9dd09b11f0e5228a430305029e053809507dd1f06164845d07e51efe39a873716711ef639886bd0e591ee659381c30d6e10a23dacbcd074d19be0c1866f08dd1ece5928b1f153a19ec38a46c18e621af439443198d820c623d7ca9d163d1eb654384071655062653881888f532c9454e867b0c51058e2c281630bc51d760bf87770eb91cf6162829688a31cf44f7845116451cf64f58b268e7700e42ff42d78d8e0b5a09ac73d0e762ce2094c12902691e9e1b481808f4b17a42d9478995ea1e223d1c7d103051c96052823682630c347b34129826204a439247a18b46354c2b8479f9d661e767638edc833f32ec0cf479b9d161e6672f8e748f2f3d745228f5e8f2b3b4c2078ed48f2717d416483e917560fd23aec1a70eb9139e2718b8d09cd1e467a08f508f1f35943f08d668f1b36346ca478b8b7a16ca3c2ca0f0f09105e76984171da904be09781290c3112e608a84b88f132a640044133874e04cc2144787965628144608a6d0ea11e1645a862e85ef0bf417b817c849f2c943028be9049d1e0e6b287db1acd1dfe70d82b11c3913be70d81c31c3913b627784ec8eb71d6c1464775964a0d04302867a826b04d430c4773851a05fa3aec17f0eba0a3208dcecb1dc103f608d80fd0c6d1dc607080dd01fa13823b6ce1b055a38723a9c75316491da67a287659eaa3d9a0cec19d03011d86357865305be19841028345045113b62768b368eb336546d447538ea62fa43abcb250ce22a7412747558b0a2f8c2ef4753964a19c454e86048ea310940a285e48e9f1cb45e787268e9b2c8c53688c10e97178c08086148e8f1cc435f87288e8b17042d44743964e230457684288bab2c8c3318a850bc515462a8852c890317542404741963a000c0e887e68e7f1c641f4472b8bd6169a156c1c3055a2c9a390c11902fd1c7e08c81a6862b2cb42f5831489072b6c596848303b211fa38ec65702311c6e0a4817c8e33029405187228e2f22cc468862e8e2b18a4302815d09c1129650984a516591c4e11d83e7048e0602388ca050bce0682386ca9d14ad1c1e1958b87065d1bfe124809b0475131601f84c515122c7237cc6b30e621c3221ec43d16451bde5378a628deb2cac08a8547055610645d784b08de70a7414b46f1858e0a5a374cb2d0b82078423f4315862a2cb2371c4a3094205f236ecb2d15b628142e146db86020c0c0be46d9941628340bf46d794161b5646a862e83bf077c08482108387070c4618b228da73b84771839f1d8e3aa475946d18bea049c26f45259ec21492367cf3d1ea51b3679e8f4e845b3cbc781822c8d933b6477646b98a823b2235aceaf1d91) (q (ReplayFast.packedGroup 6 0x17d442349899642219c2db498796421fec2db49859d0213447414983814625f24bfc1f31b7e3752031c063046d25f61f48b9d07d525ee01c817c92f3045c0b5497588c22c8c1c28449051625d403f4977824e04120f9c93703e5089e49b82268aa724dc2a94201926e0802344c9370d1106d649b81b4841724dc105464b926e192a115c937045512c659585d1022a12c45d784b28f7f2b3c3df497581320fc23e9c7d3030115363d6854d164525be443863892cf2a74531404d808e01341f4405787e6015c1f44965837a05f436d86f0888711241c284428a6339ec298485d8dc2219c42e4963963e19ec0f549619412235a3e7ceb31d9a1a6c33286a30d5e0b7c3e783450cc2194c7b38f55110a238477086d30aee3afa3c6cdc30ada15e43c6495f8ba20842281c5030a0a06024aec407142e1294259495b8ce624c24accb1f0cf6221c09e49579d0225647414955879a36fa432c50510c9254e2dc86268f4f3a0474180c30f4d1f5633887d50c7109fe13f8b2690cb140c43249518f8e1574035c06b09d12536123821684ff21d413f4909964e2704484494b84922154461812b109a07aa49fc24b048a2cda49ec2470242215242fc55d0215066e5928357169e066a400c85f10f6174a3ffca67152a298a3b8c7ff100205fa217ce81085e3a0a3a9c7710ea524ee2b7850d14bd1536203854d165629bc58e48a5914a2efc37c4939814611841f449379bc609bc6f04197832e35446ad49359d32242c74b49318dce1c72494c88116412496591803d01e20cb42a6853d14b1020e59282bd07e6020c14d449f83aa127c419492396f2083a48eca0516550aee15d8296922b2c74406880f0e4200f40b64607964a2a5c4aa86068dd71bac376817e9227281416c8acc92231ab42df405983021074047805900be015405d455196520e1422e8550921f34fc31e8d711aa215c2409c6191026238e0f28b228aa32ca417288e28a6714cc2a8490d963a043c0e48170913f231442ccedd1dbe15dc75f864e8fa32a7453145f9963a1f443b585f882bf0534593885915b6057c43a842890ff046438e889e8e6b21fc39a872c92170e745944909917e1d8244cc435113124162268b3691c7112422048db90220df2452c6b30e621c3a1e9c9f905ad0f4659383d116a60f4a44fc03d16451a7e56d869e8d0f2cb42de88a48d071a1c3418db51b6e36b45c08da08d43120456d83928587004400b81bd058611741f4469f965a170c5f085c88be31bac37681a680672cac25b817102d600cc2184231846217c210dc2310d3d07ce0f9821a832f065c6ba45f18be21a822b3c5f11e8d0d561aa8ed91de5089e11684ef034a16042b34221844213bc1138e6890ef088473248378442398a1aac355106d08be77b822e8adf15bc5928aa1163d09be13788771639215e0a688568fe311dc3f844ad802a236a1bec0d706f912ae25584ad113d1db63b68b2a905f1b844174711894a1c42412c45d16511ff61cc8b2880132a6c004469d9642221c34e465d81be19723c2cb2908ba0b9421f477591e61e12395c45d0ee91bce3fd8b2d0ffa1caa36bc9770dad0be617c88e2893b23d441242e389420b8a176c2ed093a1bca409c813164d1e264fb87888eab1d545914903891a0e5c16385128e0f1c1c591463d8cee18f21c3c38707e923fe1c287c091fb230453685e291ef2be42e248f1815a2cda474c7fb0b85239e14b817c91cb197c30948e3893a1cf2470cef5045d237e21a8b2491bb19ec0f547f182fe1df43f888d691b71b8c39e48d9940a2b6c2e4483f963a195441f48d78ece0a32412c6731049196633986df0e3a196419446df8ce61b7a469c35d066123463df87268eb71ddc3ad48cf8ca204622eac8c10ba9233623b8a588ccb199434f48cb9cae397a464c1ff1aa122be79c88ae8cfb19f458f48af9d6a3b347708ef5115d015602980550429231e76e88c5906e3bc41aa48c39642008400c82030c4606bc5ef809700d122be11785f11e8a1aac41b8355115e3bc245ec7eb03e922ce4558e8a80c328ec7af405f80ba018410a405980b2017c10a47a38faa1e8a3f5c805100605fa355cf391e823d5c35586af05be1f3c1a286610fd6194a231cb2108c622c61018bdf0c4522be76e86b507123aa21bec477117218ba1b6ce831d020db41be88ad964a15ac59148ab9d022e6c74146c98d9208b2454ce830af6240c59148a79642080c31181af17be08f2452cb2d0b522e9431a48a388922c9a17fcb2103ea2f4c2e942f385fe0bcc59288f1164522860418180913f10c402dc21100b6085a44acda91b7d1da632985f10ed114c629887e480132254004441d848e107244ec38f0b8216ca2c2ca9515360dca1c9cb2d0bd207642d542e387260a74171873c80e32cac2e882a900e103f62c2816301fa060a44dc49d0de1226633c88978caa0462447c5f50889206e6da881b1b6d0cae591832d170a0caa0e5c1cb039e2cda446c09f0c0101fe03f80410301222e77a8f55045e22162f88f4490fb024410948798f86049c27348758d66060a2e5c1170b9521ce4038af9159921b635682ad917205fa0e1c2ad03862c8a435c0a307dd21963e18003030121863fd8ae11599216e0018409030110ae59182e70855216659388b915b60e9a42bc6d70aba2c9242ac23f16aa08ea429c1af1102) (ReplayFast.packedGroup 6 0x27ac2204037806e010a19dc5570b4900ce0198b2082e3253c0c1416f964600e42ff833b0659041e36481a501db0e7c75440b5820e1d5a058c67910fd02a633082f480fb0ca419680a911e100ce01986e080eb19bc594405389022b6c25940338066219c51b87fb0b6d00ce0198b1f0ac900f61378622806728dc019897112e6145c28d851d0a32203401e8a37006625c416c8ab515762b044068bf30a2e143428d851d0a32270438e8b1f0cf21f34592403d807a02b42998b2501da2c7a01eca37006625c416c880d03b625ac4b98b291216045428b850d0a361474591805304de21a4426816b02e220b401e807d0b9a171c058851b0a3215bc21a80f3164a158c31c81cd00e902c658f86de80fb2c8c25e816f042e02c421d80b7016a01f22afc5f70f9d13be50989b7119108b62fb88ae844f24d44db8a13044d069649a89b7142624dc11684ef034a16042af8eec8c0717dc35545c58bee20f2119c5f70465169649a864c83df284c4db893703dd13ee4db8a1309f5166e49a869286e324d41b84541926a26dc50989370a81155e4db8a130c9514ae4db8a130c8513d64db8a1309e9130649a8a13136e24dc2ab400f936e003a25bc9b7142614aa22fc9b7142620e20ffc9b7142607fa01ac9b70069067e4db819e87af284c1eb4457942626dc22f43c594261a02005ca13001636246cf4345926a284c4db89370d710b7e2fb82de85eb17dc1a24223926a3a8207eca131b0d02be5098d84810b24d475140759652241459b84570881014e51f8b1e8067153c5948a37022a143428e8a4704de21a40b5805313ca199c0198a37022a143428e826f10d205ac333880f00ea069c3018b1e80eb28dc08a85170a1a203c40689a9011612cc2408a2f100e076c28e85c90bf6237a019c03300ea12042de85c31422283c58f86b080eb145c286851b0a3a146425985a5118229b401c82f50f9a2c92019ca37022a143428e826f10d205ac33389e5105a05c428b856f010a281452a8a4d163e28bc25b84b30aba131c01984cb09022c940c581050b8a166c0d3818708a6237c4b28881105200e43bd80fc80a728dc08a850d0a3a291c137886902d6145c28d8b230072014c51b81150a1a1474523826f10d205ac591803d101e2c7c03a8a55034e1c7c33c822280eb147428d850d146e09bc08a886902e2076c403880d101e0f1424085cd0b7a171c2e8884d02d62c8c01c882d0a2e15bc2e485fb00ea2c9421a88df146e0454286851b015e145c28d851d0a3215bc0488a2508a2127c4b281bd098102be10c855b0875014e02985a5090216f42e18a11141e2c7c3584053946e0454286851d105a145c28d8085140a2c7c25b84b3015e156c263803309961734029888105fd014e21d80530afd169625984bd0dba16940f081dd02fa132414b4085810a12f402d843091bf12dc51d80328983011418b40759646158c21d84c10662241403a81cd047e04ac31844c186ba0d6c03a81c50981014e029823a878b2c8c28b850d0a3615bc25984bd042e08440b78a45016210ec04883c508a2158c46f8a24948f2c7c51f46038b36088e2ae8b24811715bc5028a6d14c5021624085bd0b8501f61248b23083a022c042807d065a0fac1f980390446180c0de4a45866200fc042841c887709145918905007e10ea51fc63b110d28ee26586fe86a329b450288ed06a128965028adb14c6289421440ed886a03b23a1c9e50e8528e608a85bd09790f0e1e18728946f145c28c8b2d16520e642f381a08087010c2ff4a3588460ca2519cb1f110e19cc0f54a31862e2d7422048d3920a234a303c6710c0d003601c80bf001928be08a85bd096528b64ac822a8e4316b4166466f88c20d3a115c6e113f21d1c33740ed82fe0ac433c80ed0e4102be25980af096d082e5098935136e082c3268a1504551f5e2fb86690fad1f0e281818b0f8504de09b813b0849227e2fb8f390d6a3b8c4708885113e1aaa2e5c1170c5a2fdc2e54a2b94de2962514c67b025a1c52513c25f166d288658f867b153a18e250fc64503e5287609581ea9437153452c4a19965a2b744744a1794da281452c408b811601cc0c0495f822a257a50ace6b115639b22fbcfaf0bee3ec233fca131b0e19fa133cdaf0ad9098e1338263030103b632b80f101da2c8c43f85470659284e6bd81db1af9208e6d08dad1045282e092811d0c39280e59683990bd62662500c0c5164a19e44e949ff9642080c4434999965a26642d3462f902218ba4fbc4bb16d212da4f7c41d0afd081e4db8cbb040d27ae19c83308f1717ac3c549e380760d8419549e1807610aa4edc8851ea91c6e0a5871a93ab191c2a943f187e22d6c1f943d585160e241ea48959b1a0f346ca8894928310d44a049d391be093a4e8c5bd05250ea61d482cc9147242c4b588a3087d27364db8ccb0e7200d24e0c9a9024a17224dec207136f32940778ca692ab365c6d48954928319ec4fc8940936720dc73c49ad964e279435b84d889732cac29b84b8935323cc47a817e934b024410849a382fa02841f4478b892218441cc878a93432cac53685e493332ec423f49958fee1fe40bf425d846a09741ae4207840e1ce2436cb270ec221b42164993822e0454212498f82960524140498d96560a9c1928b690975241622389048fa710244eb87d2908b17d4422498b8592)))) (q (q (ReplayFast.packedGroup 6 0x143228bc03902d512be75f8eb90a2d0fbe1f983ef057a12ba19bcdd503e50b860c0823505c102260448600810f0284043807b011206020adcb2302b6043c19b832c8a572c8c01d83610659147665d8ccb0e7214aa28dc03b00f9145e765869b0da6199447086a3110a14367aa8f670ca61f5a197c32f1645141e59182e511a513fe02b8234899f09b44a943318ef6088a197c33116960cba25ec4b70aa510565958547037d0ea610d822f068f1a8c442876504650a261448562867f129418bc4f716550c167ae87c31ebd08e60d7888110a62de4051823884eb1f5458f40ed9d6a3b1c42c80ed1db9093e443856517b6080a0fec557041616940e0c57b1ca906fe5178b2a836319242d2405380a62caa0d2cb2d15c223a20c7c1a509823afc2bb86c8806700cc58e8b1f07b5057e0c2850682bb2c7453785f882a327dc595412981822262091c39904e902de59080a7932a262204ac805036100ce0198b288117372c4ea403d9aa21b7c58f40338d8a00cc01e8b2111060bfa028c67b099e10d201ec807164100ce59086e1007a1b140198b2b15b62814053851b0a3215bc02886dd1216070425e82cd164a0d0458f8959110e19ec096846f0f66293c27f40518d8a029c28d85190ade20344078051086a022c48581c1097a204416683410cea18a4302815d163e2564443846e811700cc59586c500a2203c406843503b600f456d8a05014e146c28e85190ade172404585fb1646025405b80a308c20ae4221854f0ab624f40918129030a127c0de4123862e24e4226844709ba048a094c80f101a10d456d82d910da236c1f382cb07d6103c0c0800302be2562091c93f10a902de58f80331656203c406843501162c8c2fd81db0a1a146c2b780b70cf202c44a5832d0aba24f4268824e812b1b140198b2b140a2b6c01e85c9163e203c4068051086a022c59185fb0ade298c5328a6b0dee076c053850d0a36147428c8959110e19ec51081eb0256025440685170cc20d0c3e34095837e1bfc340865908d611bc16c872d068227f445c88db014a1d84165841507d5014628b850d0a36147428c87cd164900f637083990f9e15bc362879b014e146c28c803d038212f41d48341163e2564395833f0cf6025201ec5190a2e01442f581d9113a05443e78033165615bc3628a050f361bdc56d80a70a1a146c28e803d0246028c230807b05fe06bc0fe4123963e1d142b7861b067e19ec1668129068e1c5205bc80d05b2215c46d40958f52057423740518ade146405387cf00662cac3628adb02a2146c4b58b1f140a1c3c591812312121d5418b844d0a9e0b3404a80b70f36298c5328acd15de17b42db81d9007a01444338109031d05461cc803316561b143cd808b164620343e78adb014e145c28d8519062e111c22483050bd6146c28c856f0aba153c2ad87c5163e186c3d4833f0cf6054438a47cf8a36145c2868519164a14743e647c58146087a3cdc3990ade1b143e2803316562814527851b15b6029c28c879b059a0d043708075163e256419f867b09fe11ba028c54f163e145c28d851903b224fc2d981f5107616d410f84dd00a2027447347c5964a0e643cdc5190a36029c22e82cc80a3143428d851d0ab601423bdce6d164a2c8c72b857b0f351d1622883168d8b2cb41cc874483631b1448840518bd2076402881b08eab0cfc51647458a322cb428b85e703410c4e189816c8dbf003c36f474384f61acc216473b8cf204620d8cb1f110d047608e817e80a32c8c39d803900a201f4095827303610ae622882b88e4705b40e6807c8dab22e436a471f8a7e1f5a38ec6b70e851c5e4f288c10bc5063e59085b703ea21bc431888916720dcc0c789df127e10b40488218814f029c58f8b2105fe221a0fec1d9060a08f403481fd10591c4e3ca818108133b4c2048ed48e1f29b44768a628dbf0f5c3e584ee8d8339b45928e611cea1f722edc9fb0bb51ae67698ed50f2a216c20b43198d5a0c62355c8c10851196623586730cb21b7c39684510892194409781828d27242413f465d8d661f12299c40f0301029e0538b2088471f6c3f0818282072c94299813912c5029e28b851d014e02f405f849f12c9029e28c851b0a1a145c0198b2b020615742a7855b0cba17d42b78a05101a2c9440784350dee2c7c1a88b23100e2b6c0ed80ef0a3a2564443867b144207ac09586ff0d0211ac23780a70e5a0d044858423070a029401f86590e261a4c16c449f8212127a349c8b90ec11a060728575122a25c438b40a788d611bc3968341014a110411d80a7089a24fa32ecb25163e0d44591880d101e10d44038adb140a076c077896b0cc2199c32e8423065202c416c866f91721b5a32ec65d14622154226866b888e24fa333c5fb0bd2172232ec12709ba1972330cb1f110e14ca115c8870455197614b85ac8c9b0394071846b0e5a2f1c36042639b6a098c6db464b88d619743368643979e1cb2081cb2d03b6145c28c8399020517de09c84348b9b19ac467817e8a672c944fc8b1f0cf61c8c08f84350a65040e59685e70b4d03fe1cc81a081ef03e438780f701fe18e207cc0f9020618e22e3c11f086a1c522c0cb2d071e1d122b1c7550cbe10f2029c11500a505d63ec8174837f0e140df4533964a2c7c33d89f9025a1eca25ec90b103110ee20d8760866f08d419b80568087) (q (ReplayFast.packedGroup 6 0x15fa1e4c7ef10ce18921b6c40f0cb10d0e304844d099d08963f5888305fd056e371839280a32c7405387cf1642395c69f81a9032e03f433f856f1ede2c7c6a8882905e62ca465d81d9137a243c2b880af1b361a0c6e581b50d160db472b8d3f0352065c33f80fd163a029c2b787cf16422c7c41482f3165232ec4de890f015e366c34180511b9606d434581d90732179c5918ebf1ede0b242bd845d0a561f040ad83e900ae02942dc8f39079a24e41a18ccb1cda221c39c86e10d220bfc2778203049e365c1378d8d04ce18fc6ec8dbf0402375441b81f31cf21dec3f28223010a3ae42cd8ecb0d361b4c10d84c9163e221c112881f0432085c0f583c9090203cc33687eb0cb217da264cda10c82191c2a986490b4a03b411788851dd223143018f9d15b6132433e80f30cda0a6c16c8659046a053c2278760899304f439680f90e021bec23586590c010db65928e6b11f223ec774832d1046376410088371cf21a3428e8b1f065a0f346d08e6b164a372c3e785e71cae2c8c44382ff132a0b646c688951f3a37540f98e5f0a6239d4042859b0c3e135426e84c905821bfc7ae833510923d3479c836c8c3f0e6458f8b2312720fc41f480a512b219ec370872d04061c0437d846b04de001445f89d70c3e1704224844f007e0162300c8bf132117de0a787608b73122c2188a3880a315bc58e80a70f9e2c8458f882905e6179c0288b2907321bc40ec87c701562c9428e8e571a7e06a40cb867f01fa2c742b787cf163e20a41798cbb137a243c0578d9b0d06372c0da868b164a23e447d832d1046376410088371cd639e43468da11dd207643e383cd1aa215c41cc86f10bce3dbc44382ff132a0b646c688951f3a16ac1c582831baa16e42de85b51d5202cc0f98f3906e2397c2988e75010a17dc26e84c905821bfc7ae88491e9a0db22fbcb23163a1f6401c8723144114761a0846105b6221c37085650cf6047c2fb81ea86db12bc1eb860104450cb6440832c81570bcc58f82c90156221c13786e1040501462b78b1d014e1f3c5908b1f10520bcc6a885e71cae2c8c69f81a9032e03f433f8f6f09aa12fc251848b09423d7479c8f4d16520e6465d89bd121e02bc6cd8683079a24e466588870e721b842778d9704ce1a2434580511b4225546ed8201106e0c640558b251cd623e447d8959144239e4774890d0d1a202474780850b36372c0fa8dd505b207cc7ce8e5f095e39d428e8222863309bc4ff405185e61b8458f831908c602ac0288b2481572c8c58e845d0fb2015c055432d8fd60bfa055c039065a01b411a40a796462c742b7836d0ade2c7459180ab1a7e2c842a387dd165620a40ac8d650a9a297c2528a0714123d345948dcb1f3a179c72b81a9032e03f433f8f6f163e35446ad8d6f015e366c34181b50d1607641c580a7163e1ac43f5881f1465029e6d088231bb2080441b80a71d52372c5918b251cda15ec73c86911d1e0dc43758085049e3adc44a8dd503e61dec1118ee90fa50db63ee8b2c815715342b78a5b03b215bc5908b1d1646209447d8b29015615342b784a514bd02ae41e80a79cae34fc0d481970cfe03f465d89bd121e02bc6cd868310461a2434583cd1b4215bc2a68b1d1646151c59588f911f620ec3728ee90732179c0558f6f163e35441a187dd0faa39ac7ce85ab071602cc7548f4d1b96029c6ec88950402375441b81f31cf2397c34685311cea0dc40428eb70fa6088c745851d06da1f1241ec54d0a8e2cac18c883b88ee297a412cb210ade2c74591854d163e297c7a685471656281c252882905e61f747ce8b250592179c69f81a9032e03f465d882503b226f41c5890f1d5202bc6cd8b2907320f343d98847030a11dc18c8da110463ba47368b23164a15ec72b8d3f0352065c33f80fd137a243c0578d9b0d061a24345869106e23dbc665873909de25546ed8201106e39e474780851d6e1f4c111877b03e619143208d8d132a20ba41ccd6f015d0ba617483289053296c5fb8a56903311dc52f47dd8a9a151c48e8a5e8a3b22cc28e47db8fe61bc23ecc1bd13451ece2fa87c70f651f5e1ad884289a7134c26381508d3f2cb4502869e8fab15342a38a5f0e222caa147c28f04a51f4e79c8ebf1d961a6c3328b2b1d661b4c76388e11e72157c4428f5d1ebe1e5c30185050d731ae446347cf9656122c0df47c7821220ca1c5c5c107151ece16481bd0e7a268a1bac5751acd0cd62a38a3884a7094c256817c864f3a2c11142e9866a0c9a0f0c375127d07760ee81e102f905be59182e902dd0bce1798b288f53170475441cb9da63b54389840d080a072a144c9e505110c6640283188f3711842d684368ecb201c17f47558b5a22323a2c21316c60852395c3d71b2d1c564ae8a5a8e1f221c46e434388ba0d0c4968927108e0fa405282d48def0f5c32046df870a0fbe14583ee8d8b3b4c76a87950cb1193635e864c8d831524355c59105e9147669f8b1d0a3a3a2a340c80b14bd19867308e748cb327743e9461b8d662774216457f812215fa302ca1d047514767408e8310a20de44a7855b0a391806428864113a917ee74582231d650da674083691d0517b636082228b932b6c355412f8e6204bc39645b79182268228ec51d0aa5158e43389868a3b1474323455b9aca359c424818b0845155e590854f91020bfa286c8851f3a) (ReplayFast.packedGroup 6 0x2442408214812b1b9404a42699b523ce47ce8b25163e2c8c172857b0aaa39b47748dcb174e182472b85770166152421f8ea9088e065c13486971b7e199419b8e5f1cea0c9c7598ecd113e11344ea864107ae35946b3878f03a20c147a6855e86732c8c1728339083e0cba134cdb51b6e09a451345cd89160cd42de84c70b55154e59185470a561732116cf9d1d6a08b4766855305251e4e595848b08290dd61ba8d648efb1df40f5478b9eba21947af45cd822a16f402d85b8884735942118d66869f2ca422e834e85732c8c0f285cd05711cf64e3842c8b9b0ce419743a5874a1cf2060c6e70182173216ec2dd165101960328b288d17034406c88da8d13212c59442218d1208820dac1b50441166e344868a85bf06d4345421d85be0872102c2df04090216042859a8ef7021475c4197810a3ada07ec19701f908066ed8200815f35c405746598cb22ca23bac79b16510a261448b22865b0cb45904771844a2c823aec7710eb916462c88b208b931724593438b87162cb21e4c3c91641093e1278b208dab25a436a4129818a04a2391c9e316451c760608a008de307643c546eb92de2c7a2d2c3fd0bea0e1422e809b05920fd21bec0d106f912b600884ac80e3008400e80708a97169459043438a960d0a35fc71d164d1ac65188b288b97172c595469f8a9a24ea33fc9710ee903b6076879e819708d406582a28aa71ea444f43a99dc23b741d445398b7a16a221cc08d0871024e1cc879a811302f4049808888bf117c2a944b78c8611ac426853886272c8c592857b1cda395c25b8553089a3ad46e5834484bf36d46db826904be141a045cecd1d6a022c226431186220c4a16ec1e505ba0ae2336cdbf143d1526594838f0a9114ce29989548203040429c41e183c2107232ccb2305ca1962325c64704de2d8c43e8708822f045c10844fb81c2192a0f9c4fb03e5184e5958a6d118210922f9c61317da17ca32cc38f0892010a323c44f0b820162310c6bf0c41190e235864308dd19161eb863e8c3f3d8c32982f48c031b0c19045f78f3a08ba27ec4fd03d517c622e87928b8b243c05742239d1a088a2d2c6e111060f222c8c6e1049d15fe44082fe8a67133c6df43e787ce14ca2b9cb29070a1526224843e8a3b0c940c044ff859213fa281c481085112ee336872c85eb06442a482df0b22087417a81f8896b2cac25d8b650969135643382b10c45019647682f300c9134e0c687a6899f15e46d0445588aa154a12bccbb1a7e332c39c84ee84ab36d46db881b04ae09542b944c98ace3d521bcc94f06f212be2a9855b08ab1bdc323444d9cae2c8c5928e6d0af606c20b8ce811d06255c0b8443b9eaa08bc442440d844622ac4284051881a0144590856f0b2a28445078b1f0d62203c16c89a912b5103e73a8326881b2c740288b29165a17d42b78595080a129447688f507262c9424085bd1656230423b89e50d5a10a44c88ba911fd10164148a5b0a9a1f3a200c3cd1b7d0c762cf858b04210c6607781f485c315bc502859482df23d43f541579da63b54202840d166d03fe59685e701fd053e0d3859480eb2ca42d68074814f37641004065863a0d3a028cb23029e2cac58e8115014e134c0328051165a2c842b78a57094a283c2f881510996055c5968883100e07d20abc15703b60b6437f8431163e221c18c867309e618e20abc565163d053e032856f105102ae7ae85031ebd01960288b2d16421b840ab80a700ca3d3458e8b2100a2395c69f81a9032e19fc07e8cbb137a243c0578d9b0d0602ac41186890d1636842588ea916462cac1868f3b0dc23e6c5968f6f0af62c7c4438dcb05fe093c6ec880f101a22541008dd5106e3ba40f98e5f086a1a3c3bd853106e2088c0a74157964a23e447d82d90aca2c7a0a7c0851d72157a055cb2d1106201c17f4065963a029c59482f316421ce469f81a9032e19fc07e8cbb137a243c0578d9b0d0601447cd8b2d1cae2c8c36e869f15b617d4407880d0ff6368441184351b1a22543448b251cda376c34582c90af611742958201163e354434888370ae239e474780850b3601940a780ab02de19041eb84ef1aca359c3c1878f1996055c0e48975014610ea0b7c80d101e10d45928dcb164615ec7748e6d079a395c75f8f6f0c8a07cc3bd82231d723b2c34d86d311c208c432385530c92169407688c50ace180c18685c481572c840538051165a3e6c59486dd0d3e0194000880d101e10d47368e571a7e06a40cb867f01fa32ec4de890f015e366c34188230d121a2c5918b250af61a446d087fb112a376c10088371cf23a3c042859b163e11741648ee90bea076c3708f6f0156132458e84bf06323d747a684af1e7204544bb816b00721f62055c45d05e62c8c58e87b30f8e00e40b78a3501550196406880f086a39b472b8d3f0352065c33f80fd05e632ec4de890f015e366c34188230d121a2c5918b250af61a446d087fb112a376c10088371cf23a3c042859b163e221c77485f503b61b842b78f6f05b2061407880f3146604f431c812b1e9a1bfc18c84c9163a14ac22e82c916460b8420084bf00ca3d743ec84af12063ce2200c4e30a0610c47af8f39095d0b8658e852b08ba15a42aa82c916461ecc48684bf030208d47ae82e1000a0cbc257840108d6113422a840f1e711326111877b03e6372c6ea440f927e))) (q (ReplayFast.packedGroup 6 0x2c8c594856f10521f7452f82f311f62c7c05c8adb12262bd45778a6514d608cc05c82d903b22c8c1a185e9032a168425084d7094616b442a843704960914234807d007205f413c81af05fd065605c8adb12262bd416c8a6514d607642f48a05113a0bfc43d82b706e6277c4f881950ec221b4511828d0eee077c34942338dc2221c4fc867b11a1077e28581de8353092c1228506817323e433740b396420c645948051163a10142528bb309ae02e426b8bb3094a2c8c58e83431cae34fc0d480fd001632ec4de863d139a02bc6cd868304ae365c6d7856d0b361ce466580510aee3dbc01f82e50ad215542bd8b1f03b21a7c12f8233094a2c7c34f8887164615ec25f8f5d09163ce47a68e571a7e06a407e800b197626f431e89cd015e366c34182571b2e36bc2b6859b1f3a3dbc19c8e6d0d220f4c17a8201106e39e474780851b960cdc77486591cbe3aa473a8197016508ce6d08955040220dc347824f1b1a190450f8e5f0a620214119833d13f20cbc335823a846739b45918b1d068615a42aa825f1aa215ec25f8f5d09163ce47a68f9d1cae190450f8e5f1cea0c9c3bd8697046600e46e582e913aa11242268ea91d6a0ea205ccb25163e27e4591834303b20ce416d823b0d3e119c20080a5049609140028237083a02e428d4405965200fc07f424f8dc2093a1d4cecd0d6a0ea2119cb23163a0d0c12f848b1e72128c5d98f9d1a7e1b8c14086e908fe3aa42da8eb30a0e3b3412d8ee1097a086c22686a30d6a08cc76e843b1ecd10062b7822b12b10f5650488030ebe1de414643d38fde21721bdc5e70b4d0ce633d889107a50c6658f803f16520c6425084a3094a2c8c2338074863300fc07f8b28807f146401f43139caa08b217acd8d1b2a18fc200429791aa19fa134cecd1dc1097657e85da84b735940e68d66845b156419382230ad639b432442259ea2187a10acf6305e9081e24585bd0725050e3fd8835131100fe0a18b2b09162c742de84b50996131c594803f164215bc58f840511ea23cc2ca832d03b216ac0a782d905fe20d422981af0e49050e0a1803e83c3363427a83cd13a9050e0a18b2883bf1d2430b41598fde153a0a1c2e10ade034e4f288c114da165452d84a511ea20ec35680d281f717041c940d387261a842e0842881670c9c2af409d81e61faa022c5d70b6a16aa01fc03f163e164201fcb1f163a15bc20282f3013a2ca4213832f008a0cf459080ef00a203ec58e856f080a0bcc04e8b29084e011447c88fb01a607642f48ba70c122c8c5908051016602f405f86e302861f7416c8319035e00fa0a1cb1d16461e4c05f80bd0dc61a842f483930b8224240ec80ef12b2221c4fc867b019e11ac27e872e81f7221c2b28102811724fc1bd81e0808b034c1e681d91b422c742b7840505e602745948427065e02b45d386091b1a2c840778b2300a23dbc0598d3f164a12b41038361163e354431e857103c202bc6ca8887040609bc2a9808b0b161f7410a821705d20114084897a81ef16b4093885481a715bc58e84051642034c47d88f90449034e58e8b21013a03bc2318051012a15bc20282f31652109c19780ad174e1824591879301662c94256836106b62c7c0ec89290a9e154c101886310de07843238821103e07ac31880f301f611dc196810b0d3e22e453282e90072050c1ad83610c8e17a425180f70d42024430e89c504f621e4069414382fa01142ed821506e612043b040d3828618b2045ce6d1cae372c69f81a901fa002c6c68d990d060b7c5918b250af61a446d7856d014e20dc73c8e8f010a3e7479c835b06c23ba42138ba70c122c743c985771b5236fc19b8e5f1cea0c9c3bd86970cca1ce40458b23164a0d6c6c684a30212034c2bb8293045a12042e0844d121212ba045c5ad1976332c12b864113aa022c2268ee11d6a227c4708ea9110a170430188c51dba0c4c6b28d671092072404783d481ef04240ef82190b6a031a069c5830bae085c063c25d04b60d72034c09700d1027604e8b1f0b21027658f8b1d164209a42b7840511f623e404e82d905fe221a04ec56f163a2c8420282f300a22ca43cd826906722c8c3c98959110e19ec370856503d6040c09c809d086a0b742a486ad01ee031a01fcb23065e0ca401f80ad0072078442a824109ba049c04f88e6818f09ec216409d83b217a45d38609164602cc20f845b065e02b449f885509ba135c0938297072616d410f8b3716aa031c069809d04d6001c0be80390bfe0564194433983b22c8c2f48ba70c1215bc059855505ca0ce458f843f088e101449f892d124e08ec09581eb110d08ee42a823b014a0b6a134ce571652372c3cd83cd1b4234fc0d480fd1b1a36646d68dc3014e20dc005868505be076458e8b230f262e9c3048b2100a215bc7b780b3164a39b42aa857b05ca0ce473c8b1f1aa21a4474782dd1ab602141038549087e15c422380af127e3654134858b140a042c5358a650f3909a6592833916461e4c2e682688f3b221c370856504062ae413788630bb608541b9809108591e6e590879b0fde153c58f479b964215bc58e879b080a23ec47c82248f372c740288b2116522c8c3c98ba70c1215bc0598b250aaa0b9458f888103b20bfc40188050dc2118c101886310de0ce42a482dd087e111c49f8821103e176c5198477021629941b9842d10da) (q (ReplayFast.packedGroup 6 0x2c82059c0b31659093e1278b2c851b0a3459640f181e22cb207bc0f71651050e0a18b2082b305645904045808a2cb207dc0fb16591c1e29e87dc8bbb128c0f1883286932cb41a485a68b872cb42ee8bf50b851bb65658b2c8b8b22c4590449189222c8212ec89304b9081e1038b2c812b25b404a419d833a3b4a25bc4b70b891ba600e801907ad1b56011801f07ad1aee2fa83ea8d4f2c843fd886709210f4659382a507f20f421f8c28b07e114be16588d510890286050852e86ef257c1bb80588d3b200459041f7943a07da28dca050ba900c61ab803106990c4e5958115062513fe591803b09fd1066353851a80d324f4285806908f50c4e2a3841880cf0c4c591406380ce018a27fc3610e0d06360c683e0876b0ed4592442595aa1efa1dac4ff05920d5a1b5cae715d22ce209dc36b1659045e0e183b5022e109208ec13b02390c2658e8b2110d2198c53a880d05b20ac431683090c750e564e489f307291a6e3bb875f0ee51a16590888705b20bfa219cb210ff62622150cb2b0ba22cac150843289d33d8c7cd871e89cb13a45b784e48cdf22243c4408d811a075c108431f963a29d4331831e896b0aa425a466b822a1744491895e841f09241074659857617a41bd419d9daa1e540ce447d8ce61bb423e46318116210a27cc2fb1649058e0bf89a909f2195c0b1846b0e1513b63b28b20856b2cac24484ed0569189e30586268427023c109420f811e083a2efcbc10bbd18b647a8930865714f419543c987922c8230fc1d9127e085a267cb2908ca133a1fec0ef087d0f3e04783fd079d17662ec8b2c8c07281451545ff963a21a428045d989ae2fe42ec424384862ca22f2cb2508ba06ea2f1c235018e176e04787448baf3b3434d86650d461abc0fc80a90ca63d9c7aa888511c20e7c77045d594da29622e6cb210dc22622035c06b09bd16fe4e589cf16710aee3088b2885330a6415d45258d9a14922dbc1a714ea1f421bfcedf11890dde1378869011a1c6c416408b848e0924045837706fe06022d4cb25127a16860c08235057e066a2c7cb230a7a006400d89e086cb0d9449f458d859623544be45838ff605fc36c87670ee50dce43d888906e510ce595811508650a4e1498b2c8b0336544118daf0f1915e633e867b037515b607782cc8aab279c471404b837a2112023c04700960b322a9c45d00af0b2402b45338b6e2caa22bc9bd0cee356c41c8d9708ae14cc17a454f8b5a10e22a0ca6f14b110f659685bd091616a20a2c4250bca051421e4539929223920f9c4f503e5117e6d0845e8a6327941f244b99656122421884b88a371aec2df43d790922c742d18b1e82d72c74137811502d506264378ad503110bd64de86771ab620e42b883d705ea363427a83cd143d142e00c801b003a11ea283c9a906fa05fa27ec71b0a7a14b2149c5e9052511d6331847480ab01540c0436b85b2170a114c35b04510da63088b28818f0d6c1b080c6844b221476e8f55118a3d9c7a0822484c310741b5893e818f09840634229857a0d5a061c32704520da4061826313a913ee0ee853889bb2c8c4f285d51645134e43484d285672cac5428763141a0aca26bcb2d100e23da269c2b10c45133e2d6843e84cb2364596426184ca09840c044af895e2ca2030c0611eb9132e0ed858e8353029c0d444c78bce1f2225dc1d90bd60a4a25bc63d10721e8405744af88ca1c8224fcb230cc629d44d485e2847f2bb43b388d70d6e219c0958277047d12463118bd50ba511a66df820088b71f6c0be4453894a295a0d4c8370351111e32f87330e150f2637083c888772fc44d644379d1e0212213c9d50af20782083c541020d107e596848b0bce0a4a0a9c56b1cad02760a9809c881f1c5452b4317894a0c5a202c7a7031610ba19fc999067e169a18bc48b062d0a2659188ed05110f4e1e9827e88032c94736857b081d090e12180f287a722ec3b0405395b6014a10ec2b1131107e610e81f887531e5436443a583b61fec2d341bf80662cac2488b1d0a6e06fa021c39900850dee0ec889c83e7287c26781f282e719e4498404388c2010a099c13302e60e9a1bcc0df09f508be76e822e867b03b4117431990ee39e2187cedf045d0ba6269842e8293052424f42299cda2c94730822d1cea39542bd8326808717ac43540338066010a102c20504510ae672b8b23064e088c7408e8306f21922146c389061d0a06356842884f31e0c23540f981f2060a12fcb1f01f212ea12bc4811349093e2c08bb3016509165d985a88477024439e4237940e1b52119c8670d3907963a98b1e83bf067c2b841a99cf20656747819681ef0e3c079c4490d6103c61cc837a81a70a0414140b3871e0c3a03ecb1f086a24b43be404381a6014401f8b1d01662c8403e80b3140a15bc5908b25163e297c5328a6b163a2c8c3ee85550ad2014459482e5007e0d0c0ec81a901e216842c6824f0cb2010c0f2879c81e32c9458f81d9016628142b78b2114be29945358b1d16461f74414805115b617a4594803f113a2424370888701e22c7c44386e103b22b6c50288730bd2227459182e5074a15a42aa8343035215bc42a80f70aca080c09582b9101a2ae44318a3310da176c1b940f18aca080c55c88630bb60dcc3b088b9122603c4079813d096d034e170856f01a62ca205cc6a1085101f656d8a0510e6) (ReplayFast.packedGroup 6 0x32611a819a816715bc33e8933037102b607781f480f318841ba406389361c5a002c00500c601e459640a19cda2c943468691038220da03ccb2513160e64594406396522cb41cc8b211dd200147368b250bd6028c65d89bd0cee03f400584b71b361a0c4118da110ce2254100822103b22f4c13781231ede018c3068dcb066e21dc3468e790fca021403c8b2d0c1218342c380c90166129459681d902463dbc1cc8b2508da17ac0518f4d040e24f4164865909462cac02f80ad0b5a0ecc05080ce815b3aa40cb81cf015a29b408581f6815b2cb40ec839901462c942f5865900be081c79c82c916460cc428580ab015902ce59681d9024603242528b2508da17ac0518b27089e081c16484a316561ccc2d6850b0092028459182f714da042c0dc4079871616ac5938ea9090216f40cb8b2b00f22cb42f581d90b5616f479c8b2b09020e2c7548b2707322c940518f9d1e9a19642f88b1f0aca02cc59388c1093a282c23b40b396460cc4285821f0abd01e612589e50c2623042f88b1f09b20e9c2b2849d12d20e8a031cb2d07322c9423685eb03b202cc3c48a0308fe129424080790022018a125cf3916460cc45968399164a17ac0518f9d0cb2142c10f8f4d0abd07de01888a106ad073e17982e50baa2c8a067c2f7099d03262508b2c815b2c942368b2d0bd6028c0ec8f9d0abe3aa4227873307f20eec01880490e8a0a6c056826080f32cac59382f305ca2c8c4f28a6d11821e943a687510e0609ec26c4005965a07640918b2117a603245948b2d0bd6028c0ec80cf164e2c7c03c88870cf62a74002879b12b21814235824d0f42159431086c3137204e4270894082472ca40918b2c819f2c8459681d90bd60e2c2528b29051a182430680a3163e01e4443868f0cf62a74386851116461814179854d089218c2064cb2116522cb40ec81230191018e2f580a300ea0b3406780628247184409184a70952148c03a40c9965a0e642f580a308c201ec03ccb2d073211842f580a303b2081c5958b1f110e1a3c33d8a9d164607dc30288290686036c06480cf04e609f4125808b083a0bcc21f89050076073c03c41d383a6102a10fc0a30bd2076405584eb00be100c10f479d86b60cba222c5e9088906fe593879d037d0d9e1b38364896f12dc69f8869164106e6592845d0371057e507815e896f12dc65d89bc8f4b23f4591415f834e28440af47a18cf61e823cec1c30851014e59384db0c32070c0294719893a1a12387ca050a2102061fc808100a22c9a37ccb1f1aa2168c38c43d98b02029a0a3ca6d116e0f6209fc147027e18ca347cb2d03b223b454e83990bd616dc4148595165612944e845bf8e1e2c7a298c0190042016201ec03d0c81111e591866310d2137429889a884b3218c4378b38833b2cac4f288c10df2111c3a881828023005c0088b2d09420962016c02d0f3906360c6819c89e316fc76942bf857e13c427246358b7a122c31a468d8d1a1a3c50a8e788ae326f42b847a193f21cba3cfc39912711c666ad88388d37129424d8a5887e7207440f81ea81b3031406a80d9101a1a6a091c611024505a658e8169039228821f6c3f307da0d0438c4475931a1072209cb2111061892075cdad1b8502ee53a847480ef03ac20980ba809b2c9416485e7009a128c37180770f3b009c1a6479b953a1d4a3c9c9a9142d0fc61c283f084531174114468985f61a223c6ca6f14bd0fbe39183ee88b7223c418427f84fe2cb214ec29d08b51e260918b2c8efb151436547798b462c722c7cb23089e14f42c787d7030117be2f78b1c8e2f2cb42f4834881a7034c59646578cae1c5a3bbc4a50a1e286a310c6b30c411c5e38b8b228ecf26a428d47298e6e27cc39442a5854a0cba25ac4b5165916fe2df8ed486b70d6c1b080588227044c4a646df88ba1b7a3b2c56f0b2901de03b802d02f91d4e46e8b1e8baf3e6c2eb468988ba1a222f7c6630bdd188639889c50c411d2e32b88fc821b0434419474989360c0a07cc95901f11cf60bf87af02e50f8e1f18b2080ff17d4418406d963a2c8c01c806d00fe17f2399c38905160fd2143c5e7050d1c9644088bc869700840118b2505ce08d415f855d033509fe2f3834a83e3039406e80e3090216f42e8827f03e22cb225aca0509690f861f0800303391c8659484610ae50c0e29e82e70f9900de1818036896b2b742e14111822212d227ec2ef09f91c7e37386e50db116ee59685bb09160a4a38ac7e903011b4636a88088baf3acc2eb4675918a0e7c76e423791f208da122cb2d048a11fa32cc2c908da0fd225acb2b030210c425a45e193ca2ba4540886f0bc117960d386750c59177e2fa87d88b6f2cb424d861101fd15fe5958537022113e659185df0c29101e16486d0876f13e42f242138ba2084a194c81303860ca2036cb1d007201b211fcb2b080e2a320ebc7f7047d058e0b18b22828b1d2c0a24117876e045a043c1d7010d0bd647685b683e707cc17a43d3964e27941e9445b837a116a273c1d90f49115e24d865883ff07fc22b40738242215403984e689f715fc59040c381862c92269c4fb165908762698b2081a30874590407d925601f2049c0931651030606880c08143075c050470b8ff620ba1e7c3cf164d05ae434816a831327b40c445398a722c8a114c229164912ee25d8b2c862f126c18b42338466))))) (q (q (q (ReplayFast.packedGroup 6 0x1a923eec5671ead1f6e44286a48faf3b3477146999d961a62341cecb1dc5002e00586828d5f3e6c35746699f3619a2054cf9b01511e9e7ce86ae8f373e7433445b19f3a02a2254c4a9163d11d623a8b2a853b1e9c5904017802e0a722d7c79b16510d9e2d88b2c855f14dc15742618b5e2c9a011c36704c10076011801c81ab035459044e1910e138229dc6e7112d117e22f8b2089df13dc27741c18a760702086c48f0219030647d80c08ef71dec3df44f7815e13da05dc0bb163900561788014885f050c386433386e21a5a152c547066506de5918449054904d659683910b82056a030c061085e06dc09a47d58f163d8a079c0f316511f4e45f84d883af06bc0eb46d39d7e1b4a3e7ca070821110e22e82e508851b4e36984951d95153e75f86990d2a3b2c1cf8ea90e5512562a484950a9d1f1e030842f16711a3654e8828802b005434647bf9cd62c9418c87be873b0e641ce86dc8747398473a83a28677054c19d424d9b6e09346da40218046008431e47c581ba037c0b840e781ca039c0b840198032006c31e47bf832a054c39544b5965a1fec25a47b39caa019c2ac854e81db03b446241359eba3d7c030835f148204d21a3c8e11f3a0d1a3d6c919124220a21a4c4a5140a0d22079c2ef01e51ea632286d68d131a24594422384463aca36dcda10db51e9e3fb85d284872cb424d861101a5005600b80150fe6090a3d2c3270a9d1e8607786228f371194225477b86321be2395ce5f09e91b6e39586da8eab15b431145b18bce122c2d844f58a6213d2079cb29070a03ca399c5ad0e41056e0ad8b2c8b9323ac2e4432b86562c8a287c4a50a1e153428842af8a8e15341578b228da3147c4ea8e57164606c4368820a8e4b15bc2ae8a568e2f1eb429b8a588e2b221c420419f833e1c52249c49308722b3238acd51163e332c65d8739001e087222acda1079a11521f0c3e11e811be60ca87e3032d1b6e6d486d7879a25fa35fcd8d09c90cce15583328d570e8c033423d835e220411e425b85160e141fa41d39aca359c12d81d307ad1a3e33e81ea8d1b2cb40ee824e84672c843fd82328cef277c30c442988a2112421446499cc21562320c401030118fe28f87388b9322dc36b44a98cf612a4420446f8dc211ba2d7c9e50b910f061e08b20843b332c2d7821c885f3d745208f5e81db3afc07640578bce015a0b8c42f02e22c8c2bd8b248c7b1e9c4c288ac8c6b10dc24a80848c6302bc37c8d3e8bb70b242fa846d1305150612485da833f35440cf44f5832a065c24aca151ce911162a08b2a884f2c9c4b98280838f071c17d8b28838f071c22e8b28838f0b242448445038e10c42ae8031164217d458f84890f9204ac44383c8872f2c7429b8494838f026c2fa84890f9204ac58f82c90aba101c59482fb08ba071c02e83f5037a0e5c2948b21110e0f241a680250dc213d410143979652117417d82c900ba0fd41cd839709121574213826d1639071e59485b7163e071c0ed8b21110e0bfa0e3cb210bea157404d8019038e1a9c4f7841d04de1b84453421d8e561f2c27b40d7834e1c3206ac0d501ae203c10e4475849210c423a4627835e080a0a8cb2b0912054227ac869163a14dc0b540af89ea02bc6a885708b4f1bdc33645099332169c59584a50a11188615881288c2718443c645f393aa0f5c37b44e58c8a0f344bf43e1918a0f8476e42bd99961ce4007401d88ba007415e83f084532c941728228888b157427243c190d20f020f1c1e308890d9659685e707150986130836f083909861b282608b9f148c411425184e6094404b823c8b470d740cd455f8bd2076416641df9b420f346d48468833f067c6ad80af0df234fc0ef43c5878a2c9a21dc4f70e5634fc2d18b1e878b2304576843b0d7d06d61e281b4832f3a440cb454f9d221dea042ce9101091526747877a8a7321dc346453190ee39ea292c8370d190cde6e0833681fb03f46cc452381fa366a005c0fd001513be277863e8a3f13bc32044f789de365a27ac9bd0c7913ae4de867684fb042c13e429d802a0a72273c715164913863fb885c83ff1c9459041f383fe07ca0e7c2fb039d08061008b22898f007c29841d58c6a2cb2086c1d5021912de3eb8b22818b122c27340c381860cc2060c0c501810e4605e8390828f051c59140138736004a06cca0d01b100de05f803682e723bc0b944a9825a03e2253c9a9119911fe59282e5037106d634181b487b323b438641b587b206d223cca9d09ed0c962528a0506490f263cd8b1e833f067c33b42bf940a147a075cda1079a03aa0e5cb2111060f220e3c489057d071600180aa82af072c0e281c702ad01fe0a4807e88732c8456082ff110e2c7a143c5bd050d107e27a841e87230e4421c445f910213b2225cb2905ca152221fcab305fd109e29b871b0a59107e213845e881b17cc591440b85e623b43908b22880714943554401964e0e141e8406380c62cb21fcc5e708f10a1e1cc8286877719cc443874e876735946b386e9060a1f8458f43a38802103419341338ea204ca180cb2d0b7a122c0ec8292859b170414dc2bb093616ca111c32704462854324427d8a22296417981b884db0f6c58f424b965a16f420f421f932a2c82100c9e50a7107de180854f0db507062e7826d0896189a009c01500261d52091c49b098d033e590880d0ac9) (q (ReplayFast.packedGroup 6 0x19ec37588870dc2158453184890a9a05e41ed863b163a09bc431886f04b20454568808712e2204439e887f164605a41cb851c810f2c740bc8b2b110e1b840f4878103660c1c11f87410fce279425c85750ba204ba03bcb1f110e0bfa025cb21163e2c9454e8041165201dc56d8351140a2c8c233804b163e2c84443404b85fe076c407880d0ac204d421a8b1d0bea24f4025896b046e0b641588679023221fc38e863b027a1c141c1832b0d25012e17f880f163e28144068561026a2c742fa8b2906a22c8c54e870703b6012c4b888110562023c043404b81462ca423082ff101e2c7c502880d0ac204d458e81490bea0d445918a9d0e0e10d40ed84670262028c594846115b617d407782b10e42012a098c63b04de021c16c868b0b1a028c2308adb0095023e1378202810f028c2308b1d029224f458f81850cf201fc0de86390c0a02f4009808703f613ca025c8b90d161d84165804b06da0faa03bc07716422c7c5928a9d026205945078a11106a0bfc047880f05b210d439e867914b618e424b81790f0206cc11f817b04050596098807716422c7c592870d11f223ec16c82fe82b712c41e3895e82632c8458f888680ef2c8458f8b25008201dc5908b1f164a2a740ad8b1d04260bfc407880d086a05f40988a0f106a2aec55581a70e7a18ec33c8119092e1c14381878108e2059203bcb2302e60bd458e807705fe221a03bcb2900ee0524595811502e6076c406829705b2204433f88b508c2028c2fa82cb00960fac1b687610902121425c42f581aa0bd2098cb21163e2c9410982ff101a203c54e8d8d197618c46ca8da11b520f346e5897f09d603f42c081df00822ca40ad8b1d02fa3aa43df81db1aa234fc2b88b2b1cd60c64005822102a6207c79d86f1061a052477483170dd2006422a83a31d660eb42bb869704d2199447082971cae06c435a88c71e821f7409884e91e9a3d421d6ccbb0c6236546d4897f07463acc730801916560c3458f8435153a298c79d8b291d7e1a6433286d311c23b1c1d68e5702e6241c39e804b0c5d0eb679d8b2b0362193c1bf8f410fba04c427486cf0d92256420b4297901a203c14b873c80971184165852f0096162401b43178bea2cac24480a30a6a11d4302867a84272c8458f8886830f2cac29a848908ea09020adcb1f07b504d6502843514de1f4208fc27b07a503ce3c1817080e309241094059910e159a020c0f3165a2c9c0388b25163e0eb454e8b2116520e3c2e083d1089201040388b25163e0eb45948b2701e61a3409a80bf0815010637088870792100425d81d905a6080c0fa84a5062e143c58e826f0272119c2b0844f00b2061c08f803b0082056c18d816d005615ca2b3cb25163e2a7408181f4802b2ca4596801501ed0f465928b1f153a2c8c4768828875b03cc2db8b2881e701c45928b1f01e61a3447d88f90d090e4665d863e83a320241c840f396522c845938b25163e03cc1d68449070a1b841e881d108be2c7a0e8c5f507b62c7429e8b1f110e19ec54e852907921bac2b2863b0256076c13786ff089e060401d81d10bf914ee39c820a857339ac72b8e5f1cea0f346d08b251b1a0e8c15c877908a913ee40384fa8a6f083c1d443ad80e22c9458f835116450e1e1e68da11b1a32ec4ea863e825b1b842b240f396522c845938b25163e0e141c380f305de112437084410cf6221c1a0831b025a2a7406785c70ac90e1e0388b25163e0d4459141f78bea2ca41c28461014607dc1c086b10b5a0b1c44d83ad070d0e4622a81b086ef159c3f2433b8dae1ea43e584ee856b39ac592833b04150a8658f8b251451083e7a686a880e301c4596883303b62c9c1c4824b165501c6593807102fa2c7c58e83da82fb2cac2e886f481af19e429d408f901a203c37085610252069a038c8331642203c592880d163e2c8c39e800102e61ebc06b81db011e2cac29b8b27091215fc03886e1110e080c29b81150ba209bc1bb4077835601da047cb1f164a2c8459181731066203c17a8b1c80ef0704595853700e2052415081150ba20e4438d817d006e12e420e8097011e083c1358077056920ce58f8b2105fe221a318c4eb0c611b3608d8eb311c23b1c4ed88c70cd33d9c7a08f5109d114fe7a881f91ed21b32274c7db09d10ea61bf8f411ea23da433481f9015214fc7b186a5075202aa3f1cf4d16563cec18687e280132bd4004481d8d5e20723f7c697118e19947a086a91ea23da43f742258362089210ac9db1ece194c34b88c70cca3d042b38f5104291b1600c86c5068d20067a885b11ed2194a13fc27f100220c67b78652905b3d9c29f41ed9656281c0f648259e721e42400c79b1001208636a863c888b129424584448ed30c6472f854f1cea199419386a30da61da22b5c5490ad6125240fc4370c6a15ae2b588ca87c33d347b38f691eba3d7c3cb8f510a0a0f82112c6971d66199413486b50d46238411247e98d2e09a410d87e88fcb1abc3f2481d8d9a07e240dc5b103f11fbe3d387ee900316c4102450d8d323b1c33287d70d46238428643478d2a046c33283468fdf1fbc10247698f4e23843b482048fe73d9c0fc87ef8ca616c23b4c7690b61054e7358b250d22054c29247e98d46238435789db0fcb07e47b386cc8fc71a8c4ed86af1ece0814366c65301510d5676e83548d4b1b347b245678ace) (ReplayFast.packedGroup 6 0x26e04d8b20820310dc31a857b0fbd026e58f845f079a040c66586e1163e1ce404d8d8d197618c46ca84eb01fa16040058da103be36a401e8221014219b4736831916522cac6e5856513aa076c7308635050e0402081c04b1976363404d85db1d5217d458f8b2b02060f343708ee91cda3afc7b78f3b0c62365427580fd0b0235446e5845f07b615940da80a71b4234fc0ed80a11b5215c449e837112fe1dec080869908aa19943748713021904be6c680210032039c131855b0b4d047e23981bc821b046c47087e282072ca41cc80c482033cec75f8e6d063239842f684950d321b4c10d8ee911c23dbc3f1409b96562ca404d8b2d0b7a0e641b340e1893a19fc0bf40df848e050204dcb2b00960b2402ccb1f08be17d45908a9d0cf61b8444386eb0aca033c1ed85bf0c76076c40784350ac22c74095826f08a6179408a82af0dfe138c59184f30861012e0018b2080231d0c0c1400380962cb45928b1f01be000c591801100860106476868c80232c9406f800300962c8c58f8a9d14da00442db8b2880231dfc59484a501fd000e592800300962c7c0088339165a01041b480588083004400180df00822c9458f823700c71a3447d832c80b32ca459680ff09461284049401180962c940208b2d000601641b481d900c6004406f4059963e2c9406f868d05e6000c594804b165a026c07d84a309421b840708058813739ac6c68cbb0c62365427580fd0b02077c6d08da9079a012c592800300822ca46e5897f0632002c1108153103e2c7c06f868d11da081c79c8ee91ede15dc6a88ea90f7e1a5c332809b0ae234fc16940e18e662ca204dcf4d1cae39ac5928d8d05723acc13488e113b6083c3d381f90b62194c7b383e11eba3d7c3cb83b30d6a14140e8408b8dc2221c002820280232ca458f8a9d165a17a437083990022120c33d888713f2256432182db13622422008cb29165a0e643c4801109461dd2021c6111651000e001804b0b6e2ca2007cccb0e7200f2001cebf01be012c59680411cd62c946c68cbb0c62365427580fd0b02354458f8f6f153a2ca47748399001e183430481d91052372c17988ed11f223ec0da80a71cae0cb40a989b31b420f342f58da912fe207c72f8e7504963ce44438003163e2a744148e811d060064073802101161eb448b8421027a18145aa846e80070c9c2b586d311c2000c7548449073e0e2c37084a50406184c288826f163a34fc22780430772131414540438086332c33d873912b21b441f68eb509863b1c7a68f5d0429000e5928b1f153a20a44768e571cd613ac6c680fd0c62160405389b31b2a36846d483cd12fe15ac0da8153103e153c7748b2d16520e641258f390cca397c73a8f6f1e9a038459685eb1d7e000c3e28671064e3acc28680ab013609243fa8604801f012c59680df164a2c7c54e8b2907323ba47b780411cd6363465d863109d603f42c0800b0dc21c4423c8e570b3603fc25184a109161dd479c888707922564095800f0c9a05c43488b1f153a256459686e1110e19340b883c91e9a2ca41cc871108f2395c7748f6f1d7e0c544158ea904be0dc420b835f068e372c0d4400f9aa232ec6658739001e012c596848b1e72179c2758d8d01fa18c42c0800b1cae166c75f80411cd6365458f8da103be0f340ec83151b5200f40a989b30dfe3aa433683711cbe1efc2a786650202372c15c41019d661b4c76388e11e9a276c10787ef04fe105c0e28f6681c33afc3698eb311c23b1c28689db0f2e083c20b87a7118e07e47a0880081bf2ca40258b2b165a0e640ec824a81bb0f3423440b59212060a030c0610f8e27d438a408f8b921cf2043c4550f1e1e0c08f407b934e07dc3b0406d9b1a046c3418ed31daa1e5476389dd06ea3acc22a83a28097012c22f8b1e80972c94590804b01822c7c0368a0f0d0901b65928b210096030458f86710006037454e8041165201b456d808703b6203c40682d9086a204411b88b90d160b2c03b86e1110e097c03d8496810f0bfc58f8b21110d01ee3be81e680ef17d40518461127a1aec4be83e70ec101b65928b2100962c7c33880e101ba037c54e806d04561b84443825f0aca203c40681e70d96151424b406d96562c94590804b01822c7c3388a9d00822ca4051846100ee203c40682d90ac210d40008a630a9a01ec0ed8003164a06bc426884f00da05340c3820080f709d431c81e50fda2c743f082cb0a5e05342c48201021a05b401c85de80ef2c8458f82ff110d01b605a81010ead012e58f845f16422c7c5928a9d00822ca4025867b0dc2221c37585bf12b204ac03b8adb06a228145918467010e076c407880d020604d421a8561163a0a84531853d068227f44fa8a650c7609bc43182590bea052437f81e90f020c1c3a087e7039215d40c086b30e622764160872d07e2029403d890b0b1206f4409806c810f2c7c590888705fd01de7358d8d197618c46ca84eb01fa16040ef83cd1b4236a40258739199600f43368319001608840a98b25103e01047748b21163e2a744ac84170b7e04ac44386e11aa22cac79d830d00ee076c407880d020610d475f82a10bea1bfc34a89fd13ea199404384a502be2afc2f28f4d163a34fc5918e57022a0abc19283131cbe0f5c7548e75097a1efc35586cc810f17d40ed8b1f153a16fc09586ff101a203c21a8b2b12b2))) (q (ReplayFast.packedGroup 6 0x5465918b2713ca2304536874d0c2a09ec0bb887509b104c659189e5140e28240bf89a90e95044e665819e817734fc27b8d8d06762c7a04dcb2300022c7404d8113164221a41488b2901761d8c3088447164e1704098886904060e4c25286130f622c7a098c7cf0561044e08980ef00022c8c58e8131164e019426e4131813617041c482448227026c58e8001164221a40898b29049e2c9a089cb2313ca230458e8a850cc61c242f786ad0ec6127a088c6b309b1026e58e8b230002026c15d81108137026c0008b23163a198c590886902262c845948b1d000204c40008b1d16460a443b1815100022c7459182910ec60c7c4348b23150a198c344814701aa058a0a8c0d50f2504c65928457057d044e59384dd13ca0f9415989a882232c84301829111e623d406a83a081372c8c58f809b0de22ca2086ca730a2101c606780710ac9040e406862281bf17d437f40c3910613b2054c5a116490246135835c811b39b419b8799018501fe0d8882101e5016643485c48003000459681d91656122c2de85e70b562ca2000c00116462c7c59580590cf62c841ed88870dc22c7408a854708be033c17f8a9d0dd6076c40785bf040610d4095826f01be13cc2fa86ff030210c4153832502a21c32038c80f0ac101660258001164615ec72b8cbb09d6363401280fd0c6216042cd8d9500b6354458f8f3b165639b43488b291642372c1ed88870dc2029c58e8d3f136615c421b830d021a3aa422f8da1079a01fc6d4897f1e9a071c7b780711656012c58f800116462ca402d8b210dc20f6c58e845f197636343188dcb021a2c9c443807f1b2a36846d483cd12fe071c2bb8ee900b101c62a7807080ff2cac08a8b2305ca16642cf858b0872080c20a843f04de070c1538217063a1074048842909fd01c66d48ebf1cae1b5c72f83310da63acc10d8ec70d461abc0fc80a90ca63d9c4ed822f067a040c226405391861b82014c2c908e6101c129402581fa002a006c589001a01fa000cb2b00022cb424585bd0bce07642d58b2880032c84595804b163e00042528489091e12341ec85950ade009400084a51656122402d8b21163e165422f8da1013604547a68f6f07b2123424785991aa232ec59483db0dc2221c24e8685019e159469f820305a223cc0ed857104de21bc431877700523ba45958115061a372c79d804b0ba204340468071096219ac0a98e5505ee0aa41d583bf07ae133c665811280532c9c4f288b50b0a1d8412b84da804b0b243708887093a1a1410188f316521ddc22e802480032c84595804b163e014c164811101361b84443849d0d0a080c0008a0f11e62ca41ec87170e4a117420380258bbe0bf41a68025005205aa088c1c71655014e59086e116562c7c098809b022a2c84088896b13ca221c2b2849d0d0a080c0ed880f034e23cc45a826f10de218c2ca87170b0a054c02982570ec104c659581c700950446595830d079a32ec2758d8d01fa18c42c08dcb014e06d45908f3b1b2a354458f8b271d5617447a681311ede117c6d08da912fe14e41b8809b022a043472a8e5f0e560f6c37088870aca12743428d3f0406076c40781a71dd223cc2b8826f10de218c03883d90b2a1c5c3ff844f1cda2a6c08884f10c7a39d4374832708aa089204dcb2101362c72098cb2b038e012a01dc361007504be3bd812f0329044e6c68cbb09d603f431885811b2a191406e8e6d13663aac005822101420dc4593804b09ca04c408985d682a7056c595414f88ca16b41c0413d848a1b84265405b80b62cac0e3804a8263397c7368e75010d039e485896b1315019e6c68067064e0084073813c80b72cac0988b1f08be016a089c1950df2008400c826312fd016e65d8d8d1b420f343188d951b52016c6e5897e801f32ec00740f3997603ca01dc03b054903ce665853a80b72c8458f805b10d21b84443863a813703544348a7501760f7418483e305fe1b9c3d8814e810f363465d80c3007a1ce202dcb2116522cac02d83990189016e2fa804b05922ca422e8dcb16560c347748d51197634fc2b88d8d0c62365427580fd0b02077c00582210a723dbc79d8f4d02a62c7c6c6804b013632ec3188d9509d603f42c081df0016088429c8b1d1aa234fc2b88f4d0bea372c595830d1dd204547b78f3b0aee01644f280f31b1a3d341648b2908ba2cac08a8f6f021a0b94754837100b63aa44b585771b962cac1868ee91e76120408982971cda0c6437c80870fd1044e17f888680b7050444382ff101e20343708297135218ec137805b022608d415183570cfa1c9431681a681e7395472f8531020203cc0ed82ff110d03ce44382ff101e20343708297135218ec736826f1cea03cc02d8113042218f419385490fd23acc75a8ea903620f1c22a84b1081e1ba43bb84ab07fd054e5938eab073e15441b88e551cbe1cac3f48eb300ce11541c386e90daa332c0a6c0a304b503ce72f8e6d1cea3cec5958d8d0ba207c4754872b0fd23acc2f6832701e611520a0c1db05fe221a043ceb3010e17b202ccf4d00960b24595830d19762c746c686311b2a13ac07e858103be002c11085391ede3cec5918e57021a3aa41b8872b0fd23acc1988058827b156c22a413599760af2098cb2d09160764343410d9656174437a409b96562ca404d8b2d0b7a0e641b341039b1a1e54204824d0be5) (q (ReplayFast.packedGroup 6 0x36a466587390a3e19b472f8e6d1cea354427585cf03be14c4291800b0b36149431a854f1d7e001404386d31d662384763823101e603b4327811d9e9a071c2648f390a6d03ce6658cbb0e72147c4ea8e5501e62c8a02bc35116450076164855d0bea2ca422e82fb070a007447f844107620ebc3a2841d06a200c2011c0051642008c596880711060bfa011cb2900ae2e640a88b1d164200145968b23163e05340a4811d0146012c2ae8023164e279456d88c112d6109c0a289a70be21bb408f81730db104760028b21025a39540028b211652015c58f814d079a372c6d08cbb02a234fc0578d8d1b2a36a44bf8e5f09d6173c05385310a46002c16f85250c6a2c7466583870f661b84443837917322c8c596811d164a157422e82c90062063434b83b70cfa1d3c39883050722023473687391dd216941ba82e903623ad403f88e11aa208c41a288c700f5008e16485f5127a028c230860b0c1e2e641c2825b0cb201241fb83fb07960dbc0118b3704e6090203dcf4d038e04ba02bcb2300ae00145968b2506a22c7a02bcb230d122c7c0a38151163a2c840028b2d00f62cb425a805680f72c9c56d88c112d60524213807b02621bb20a3cb1f1642001444386e116522cb45918351164a0edc344867d0c761c643a786fd028d053e5928f5d060a130c22e8030829b2cb456e87fb0b861c7c4c4412d96462cb459389e512d605144608adb084e054a02bcb290aba0bec0d581490382053c162838d029a0d440cd86b1077a0efc02b411d82e6172416c812c81e70474079415394da1b74132880d133e26a432b850682a30f6c58f414d871a0be208fc3df023d04ce099807f0cca23844ed86a907c220720a2cb2715b615f2097c4c91e7219a2092c8e1046213241bb411d83621b543c1840482171ba436a83f0813f179c04f865880cb3afc1cf85f6800b2c84002806510ce1fec24840659652081c5948b23000a2c84595839900ca1844142409b8ada2622032cb1f00c9019e4338995016e174c06886e51412235c3db881880cb29b441784e1093a1fe4253405780461d12010c30d1e7100160258b21165232ec2758d8d004a39540328dcb05be18447b7800508ba2e9c75f80211d522c8c0008a6d01fa026c3708b1f1aa218c41698041093a36542c085651a7e39b405385710a4a26cc1b881451b420f346d4812f12fe397c73a80671d66015c5918b2713ca23042528a05140e04c408e84bb024a140a02bc1cf0822042c7748f4d0d0a0b2402b820700623ce4055850c828b036450381fe8173092c3d38f3913b61fca002cb21164601940008a6d1652184401080b9026e2c9c2f089e51182026c3708b1f039e03644438a5f0822080c54a8a9b01661a1443180050e9e161439b86fb06d6136205ccb23164e279446084a502621ab44b680b880432ca45918065000229b40898611028a019459086e10c2200040108113164629b404d845d163e01040e788870216080c164826f003a00c432341458a222c9209bc8f514b1044e2528a0506c900865948b23000229b4032861100422c942888001094a28141b240218b82000401084a5140a179c2d541018d6a19d206ccb210baa155c208816e80ff0e7c1344021997613ac6c680251caa01946e582df0c222c8c0008a6d01fa0f3406c88ed11e623d47748e6d0226081c79c8b1f1aa218c46ca858114be0cb47a681df152a2a6c6d08525136636a44bf8e5f020239d4032832d1b420f343088f6f1b962c84304860d0b82026c0008d8d1caa2c8c65d87390dc2221c16980210406056c69f832704de218c4378ccb092a131c2788387026601fc3328eb504d223844ed86a90f4e07e42d886531ece0f841d98344804317047408e830042006445480231202192a099c39f0d2d044e59180d911ea23cc58f868482230b240a640d980ca1844591800114da2962032c00116462c845948a6d0bd2019459388c113ca036459288ed033225144a18947073203142418711028a04cc359843909b216dc4ec8a610dc2067454c825881b32c8c0328b2713ca00044608ea90bd229b45948cbb09d6363401280fd1caa044c5918065164e279400088c11652057c000809b16422ca403280d9164604440a88399026d0546590809b1652000403280d907320542089c399018a120c388898b0f82154c79c87510a66332c089873904ce166c0b1878b05d20a24736869106e2059447988f51dd2372c05381530d0a2c7a0a9c5b71ede3d340a98b1f1aa204d419d4165964627944608a6d0e9a145427c41638cba2c9a0afc4a502621a841a9828082b71dc40028202826f0a5414180bd017e1b8a088cb2907322c843708b1f110e0de4591815b11ea026c0328b270bd2000459480d903aa27944608a6d090604443a885330d26060c13d827102ce136409b87030c49056e04d8b2100ca000459480d90732054206ccb23164e27944608a050312056c56d84390d5a0e9c4e18b1f02be23cc47a89a905b2244c06c82ff15ea1a4c43d865f035a10320afc1cf16462c9c4608a6d0266175434d80c50e2e263c3e6406596462ca4590824f02be23cc47a82d9163e221c056806482bf00045918b290bd20d241c782cd14da29620a8cb23164e2304536843d048a12043a881510a65044659389c50221056e21c826082a71da43e28ea9164e3afc3b4872b0d89) (ReplayFast.packedGroup 6 0xbfc56d85f5015e048411c408f89ce0b840db403b965a220440385d9015a228a011c08f163e2cb404380010d1a23e447d8684801f2c7c073800d1642021c000808f163e008c72b800301c22c942bd8e6d1b1a32ec3188d9509d603f42c086e1110e0de45968a0508ce3dbc22480251e9a037c6d081df079a36a411080a1136610dc6a8800f0cda0cc472f84951b96159431d89d503b609bc0d8844f1d6a03b41ed8d3f1b96003459080870002008c72b800301c22c942bd8e6d0e72332c7b78d8d1e9a32ec374803b068a3ce4774813281db0c140c68ee90fd23ce415585d10f39039e1ed8b1c80472cb450287cf0046127416c85c281c3221c3708b2d140a1a34337870f0cf627e447c88fb14ca1c9c16c84250b85037e27d8b2c811f021c047804a819310d43e8408f963e023c1ed8b1c811f2c7c0438b2d1642221c37080030aba0bbc22480c903b6203c406820304de113c06f808700022c840068b2d0006023c01840df8b4a163a064cb21163e1b842b240af88921694320408d9336267c3144087965a1a9a03dc77b0e5639b423c8e5680ef0b94537851110be142c05440618652187202bcb1d10e220fa028c2c50b4500c659282e5059211742d2803109cd003658f800d00022c84596870a801b2ca40308461165a0034502812515b62c7c0018b210bea119c0438b250a160b2422f80570146262c07382c307361b8403b81c3117204ec0c2845b00f606bc093820301be21a402885a8810f2cb456d8a050bea1c3447d88f905b204ec1ce897305fe08e44c5812b0b06012a03ec8f911f622043f8807d0095018665d84eb19961ce43188523163e2cb40068b210e1636342c08d950dc23dbc75f8f4d000601845928e6d0af6372c22f83db0aca033c0da80a71b4234fc40787670d220f346d4851f070e395c4bf808d1cc211342ac89b3092a1b4c04286991dd203b2030cb1f165a00345908a050dc201c2016c2c908ba249c39f400d965a00340928b1f16421b842b183db163a0524001888705fe148429385290a32033c101880f04de2ca402585f5163a14f416481c712a21f2422e812b0af20f240f583b5149606f40c2803912f21db2006c125000601840068001165211841778b2110ce2cb43fd81430eaa242c0d2400d80c200b40928b1f16422cb4001845f140a0034594846105de012c5908b2d1432158c485856c801b028c59685f500060b242ae82e701ce1b740ed893d010e00345944087901a11b456d8003163a17fc434815d08361d8445f88b903060b64158818b02520322006c98b073611b4051800c80c32c7c59680610466000203dc2c908ba177a030cb2d16421b84219804b005a3aa46e58cbb09d62c7c59683db1a7e02bc2918b1d010e099c053800b04422734096811f0a720dc475f8ccb16421b8421983871cc213d434c8003024a033c44382ff101e2ca417783cd1b1a281456d8da10e723d34164855d08ba071c79c8ee90cca03840e38f39005a3aa46e58cbb09d62c7c59683db1a7e02bc291808704ce029c0058221139a047c29c83711d7e332c59086e108660e1c73084f50d3219940018125019e221c17f880f16520bbc22e85790af614c431d886f10c6281454e8351086a298c72b8a650ab20c9c75986d31d8e23840308ed31daa12644eb89fd09510186463807b1eba3d7c3cb8061148627f423740e19cda08a401885ed00da3acc4708ec713b6354435483a90c9e11340fe853301c205842ad412d965a117c58f402d963e2cb40968b21165200b4025412d963e2cb43858b20824b049459086e1165a158c025412596522cb458f8b210e1600045028003164e221c370838505ca117401683db019e18ec0fa8071163a09bc0ed880f0bea113c3b383b50d3e0fba016c45d00060b941c284490e16000416488870dc20bb42ae83db163a052431d85f50b4a05043ec878504de163c1a8802c823f36846d486db12fe047c374878f04a9047e6c68739199632ec19d40ed81da007208ec795118d03ce44886bd0c9a0c6c2b64087997602bc4e6821c80eb3afc1cf811a80af2c940ed839d131500de1868824800b2ca407f84a100e9000e590800303b62c7c17f88868007000c0028b21165a1c2c58f4003800a2cb45908003163e00045028b2314da146c09b88f305b21b842b24023959e28142ca8a9b152a29b409b851b11e60b643708887102e10941bc82590e9e27cc1ca87bb0e8e18043b981830ebe1d9a00ec8e1024a08c41868f39010d000e0028b210006000459687fb0b99000e0018b21000a030c59640039642000c58f8005165a1c2a001cb210006008c0a88b1d165200740028b2d1646262c2ed81490592242c2c481bd164e00dc56d88c100ed00765908003163e2ca422e8e55079a368465d81511a7e02bc6c68d951b52332c39c851f0cda397c01184eb0b9e077c2988b23003a372c4ea822d0da6148c005859b0a4a18d42a78ee911c208c45cc8ebf000a15741648d5100ae39b401880f31d6a03b4763811d165200745cc855d0592117402b8031004617d436f852112a10476754864f0239021e7a087dd041e1abc7a6853e80af00145918b1f06a22cb200ec005165a2c8c58f801d06a22c9200ecb2905f61574164845d000a2cb40a88b1d00462c7c591801d00ae00c47548d3f1dd2372c72a83cd1b4232ec0578d8d1b2a)))) (q (q (ReplayFast.packedGroup 6 0x1c0c328818b0c2e13643e18259117e0b3c0c940439212015c41489a91cae26cc0ca86970cca016c01f81c30ec227144e384230cb2139404c83310156010a02dcb250372016c1fc40439d661a8c134804280b704ac3474057964a0b94164856f016611cc0cd8091000f2c9417283990a160b242f381b907f201ac0cd812b0152031c1ae8637013203a404481cd0cb2001c02e80cd04321e14084830b051d014e0028b25001a0b242f3879f1651014603583b480932c7443485010bf21a4a008c011164d00e62f383990b6e1422002cb21001a003c01c80050051010e47080b880771a3447c80628053000458f8557100a010c01440058006003401d803900962ca41728004807700e40078b2700022b6c4038a050926209c2764039801e056458f4029963e01f434640238916134c0d0829f0a26133419a400f9642003c0068023001e0034014800f001a2c9c01c8b29163e219c2f4879f0c220b2c44385d304060a743fd87f90dce05fc21a82070ac205541be8b2a80732ca4001800d0dc207642f4879f07320b1c219828309461dd2014c04b0ffa262a011cb2513160e64594400f801a0764011800f164a2c9c5948b1f009600a458e80390ff61fdc3fc843501ae265411b8a03165500e60148b1d001e2c945938b29163e012c35b8867001a17a401c8207165617fc0ae8aed046e015c3b7827710aa04ac4b082b102fe09c420c80b48073003c02586e1086500a6007804b1652008c01480390dc210ca01cca03165500a6593800f164a08dc025800d0bd200e40148023001a000c01d84a10946024a01dc02301e22ca201cc039001e012c5928b1f0fee1fe421a868c80732c9c0078b25046e012c576802316522c7c54e86b710ce00342f48003093614f4024876f007609dc0a488550052034c09585ab029600e433d8633041208340ba40498046003424d80030a7a003c5928b2905de012c2f48049164e126c1a983c5046e2bb45948b1f153a1adc2f487fb0fee1fe41d2821f056210d44c78185018219e4058852d048601840df8127020a17744c0827b027e172a024c049164e2c9411b802880930a142d5898f0a7a0524104820d0a2e034a01dc7f70c42087a014ca0501a2075c17f4023801e2c7c025800d00760764007800d164a2c9c5948b1f00962e9c2f4800300462cac245854706022cac5928b271652184435b858b12d610cc3fd814305fe10bc08a86e70dca218447c84b30eba070c3da89e900522b8430e403b801a2c945938b290c222e9c54e86b7163a00ec58e823700ae29bc033403b807625ac3fd814315c20bfc06a869d14be1584086875b10c229a415b80290ced00ee1808b2a80532c9413d83731336267c30340239652184443382370d1a23ec10f80670ba613545fb81d6801f003c58e8b1f05a5003e594800d0046003c02d800305ca11941cc834f013602f405f86e30de5008e006800f0046000c172800581fe128c0024023801a17a40ec893d08ca000c1728b1f001e00a454e8023093615743a48149131e12bc22084ad05320b1418583590cfa01240284029801a17a40ec893d0006003c01d801d164e2b6c4b582e5164e0e6405185f1069e1d8405e80bf03861b8c019802880a301a40c0403b8a1617a40ec893d06860b9424d855d0e9206ac054898f04a2022414d84fd0b6a0142007cb1f001e022a012c87b10c6080a007c00d164e000c2c5896b0b3200945948b1f001a0aec01185990bd2167c039801d164e00342cf859915b625ac2ce800e804b2cac00081150a8e219c3fd8ae109661e843dc8b2905ca119416e4023940a2c9c56d896b0e1a19bc11b8511124e246c47d8a6b14ca0b6448982ff15de21ec1b9880b13be185c216886d0dde1bec081401d940a014c001400f8006142c172800d0bd22c9c05185f10ec2070c01f85a9011200a2006cb29163e2cb400680870002003c00e8b2712d6099459086dd101a203c56d8b27136a269c4dd876108fa0ab200ecb2d010e00040078b2715b60034590896b09ae24240018a050dba119c33381db101a203c49e8077165a00340078b2712d6021c00086dd03b62b6c59084d7140a199c49e880f101a000c2338265003a15841a88a9d046e10d4158813b12ce1cec33c80b114d629940348023000614f42338b2712d608d4215892503861d8421483730e0618ea011c9d3011a13443b081c312490076596800d001e2c9c4b5808700021b7456d8b2109ae203c40683cd1b423aa46c68cbb00461d9c00e8eb3066218c46ca8da91b9625fa00ec023165a003459080870002003c5938adb12d6135c0018a050dba076c406880f04ca3ba47548e6d164a15ec65d84eb1b1a03f407580250ece395c2cd869106e21b847b78667127a0f346d089090aee3d346e580a71366065434b8269003a231c35a844d136a269c4dd89d50ec222e409d8053007501de58e85ff10d229bc0ae80c903062c94285818b08ca217c2734069812e092411e860480a721a402980768077354465d8d3f0ae21bdc443867304f21cba011cb2508ca000c596800d001e2c9c4b5808700021b740ed8adb1642135c502866708ce0d2c03480db0375003e0078b21163e000c596808700022814233800d00462c942858465007602b40ed85f5127a119408840ad8006008c5928087001a2c840008b1f165a2814007850b0b86) (q (ReplayFast.packedGroup 6 0x3afc58f8ea9164e15ec7a68b211b96029c00381b50a7201ec029802711220b6c33d8a9d01e60f0c48f89fd124e27d4497873501f2297445f89d70c5628f440540279cda3ba41a78441008e01343718569004e00ac04182a306220f5c0ab81e1006f017c0ca811b11c208c433085fb1d8e231c26486a900b600dc102403b8bf601da009c00d00261844594402989de037200fc66511c201a2009cb2900263aac006801f07120e7c6e58cbb09d6001439c8ccb0c62148c2a58d8d0b02029c0da8b210dc2003c69f8035017614e42e080011e9a000c2248401079e0f5c01484a509163ce458f8d510076036403d841f1cda395c22683330cc2088c35a807f045e086c0428ee9020100a600681d906c9004e594807d0592003400f83890bce2c84370800f163a152c2e0800100060b9422e84490c12183404384a50b2e2c7c01480d908c6004c0db8357065e1a7c1dc83c70e460fd40378054810f003400f81d906c9007e00f800d0c222ca2042c4c90d52016c0fc80378b62018c01b806a800f3634003401f80fa00347548b27000615ec65d84eb000a1ce466586310a463d345908dcb0a96220c3708d8d0002003c2c081b51a7e029c01a80bb0a720214736877b163e076459482e5174e007c12584a51e72036472b87990bf6021c2bb8379066609a4774821b11c2276c354805b011607e2043c24b1e723aa45938f4d1d7e014c76387d704363ba400d401f964200143708883163e080c4378863001a155c402880303b23aa4007854b199632ec39c8dcb1a7e00d405d84eb0c62148c6c68581014e0214736877b036a14e4000807d0592179c59380030af63d34172845d174e092c79c808d0d8e15dc39483331dd2199400f856f04ba20a43e389a90d46395c02d8086803f21bc4318b1f000a1b8400685e7164e000c26f847f025619f40f582d50e5a16144d5801e811b39b47548b271e9a3afc02880530ade20a44d48e571dd21e6433285fb0035022e2d8806301133d7425f814e810f1e640fc85fb0b6209a44458062803f1c0437d842c80373b1c04387d70036007c47080ab00d3276c3ed806900c6206a043cec70fae23844ed86a900b607e42d8806300d61e5c35c8790810b00342a58b21005101f6594800d00fa126c30880fe80fb072c592800100762c7a03cc05b11c208144ed80630b6101de76387d711c2276c107805b040a16c4031806b0f1604743c8407383e6107c73081ee80e301c4590406b9ed220c2034cf670f35019e7b3819080c73d9c41840619e863d4202fce610a6101767b786c080b73dbc3d340599ede196a02bc0850d31014e1b88698809f021434a4049886e1a5a022c0850d2d010e27b826680730c9c75a401d83fa0ad200ac0391659001e003833a801f0164590400993f60022003c631087500160018b29001a003c00280f705e20bac1c780930946179c2e080070b65003e00a8b25001e00340028003003a10cc07785ae803b2ca4006800f0b26166400a8b250b3e0aec58f845f00e60004590858b000a000c304860d08ca0b94285801d163a15042f1808f08f500560218015001e00342ce800500062c843fd88671652112423282e507fa188a021c001002a003c00682bb0b3e164c2cc858b000a000c15f8b1d165211241728b1f153a117c1a8870700e61c8c25b854103010056006800f000a012c58f82bb0b3a000c594844908c210cc21782f307f9003e0028003002a2ca4002800d0006010c592800f163e05645908867071e112423282e507fa07643138b2505c617a422584cf0946078c03980970195010e594800d000a0e24021800d0c222c7c54e800f164220a447c88fb0dc202da021cb2b03b216ea00bc2ab0a8e14ac2dc400f965200340028003001e2c9417181d9071e112417284cf09460d92009c0c70bc6043c10b400f801a2c7c0ec80050b82000c54e83890526157c25084a308a60bcc5948449099e012a003c01703b9001600680050006001c25084a30125001e0028b1f001e117c07f8b28800b003459486111ede014c590800f000a000c58f800d0aae200c0ac800108be372c0ec8b2508da2c9c285839905ca001c25284a10946161c06c85ad05ba3ba4021805914de111413e80f5009e1b8c009823b013d010e002800d0bce2c940078ea9164e2c7402180990cb2017c5b184848087354465d8d3f0ae22c741258f390aee39b40018b250af618c427585231b1a06d434883710b02029c72b89b3032a1a5c3328d95163e3d3405586a3017223841348eb306621afc40a8078800f000c0028b2505ca0034306860900a62c840078b1f0aae201440181590002220422f81d908da179c59380450b561204003805914de1b9c077847704e20b743c680570091001e0078005164a000c58f800d02b2000402982e508be179c0ec85ab09023ba4022839904963ce430686090a163dbc59385771d5239b42bd8cbb0c6213ac2918dcb1b1a06d434883710b02029c6ca8b210aae201440188811aa23d3458e8d3f0ae2010c0028003163a003c58f800d02b2014c22f85e703b216ac24080450c1a18245938b210aae200c4408969132e09c44d789ab05620614101846300b60274003856f07e5016e0018005164a0b942858b1f001e05640008b21059200342f38b27105215bc54d8a9501660ffc035819b023202a41b187050dfa) (ReplayFast.packedGroup 6 0x34fc29c8035070e017c00a819700a6005c2bd85fb1d8e1a0c10d8ee90035005e7748b251cd61efc020806d0cc2014c72b821b0446006a00ac6610c9239b40208e5680272c7c2c8400f96520054000800d163e07640098113001e162c00186090c1a119c59088870dc20bfc21f863b00e2033c407826f0ece005a00acb1f0b21004e65d84eb000a1ce466586310a46001c411800b1b42004c6c68759079a11a41108b2700022b6c502800d08723aa400785990b3a002475f8b1f0bd23d340018b291dd2182430684671642372c1ed88870dc225fc69f82ff00e2033c29c807b006a0e1c4078b251cda1d9c0298661089a15ec164845d0f82154c0368d511cae17ec32786b500a20204470837f007e074c11884c90386041c3b0806113ba1f5400c4013963e1642007c00f163e1642007c04b00022c7c0068007000a07640078013003a2a740048b2916423ba42f481d51e720a347548ebf197613ac66586310a46208c0058da11b1a1d641e6846904420e6419f8e570a4a1c446e5897f00f6014c33286e1110e19ec7a680030af60b2422e802d07d200540528d3f07861cc41c3864900750076004800d000e17a41468ea9164e075479c8cbb09d6001439c8ccb0c62148c411800b1b4236343ac83cd08d208840008ebf163e3d340018b251cda02842bd8dcb12fe1dec0298b2907321f046a8803d026a27540368661043617ec77480371daa277403b401380022c7c502801316421b840384013800e00340048b290732031479c8001140a003c65d84eb000a1ce466586310a46208c0058da11b1a1d641e6846904422c7c0ec8ebf0bd23d340018b251cda02842bd82e50056117416487c10aa6354401e866d06322c846e583db019e159444389d51a7e2acc560880f0c761d9c330826f1cae11343d2805700723b1c341821b00260074592845d05ca0d0c2f4889d0886170400b856900990076754864f061e276c3548ee908820dfc2288021004e0dd40c74013964e3aac08584c10025003e58f83db163900260048b1f1642221c37088670405002658f800500022c8444386e103ea00244fc8a9d05b61a34361843502721d4a004c0071b4232ec0028739199618c46c6875909d6148c41183cd08d22ca46e5897f163e0b4c69f838700be002c11085390012081c79c80011e9a000c5928e6d0af619843d28ee9003a3ba40018b250af6001c6d08cbb000a332c3188d8d0eb213ac2918823079a11a40068b291b9625fc58f82d31a7e2c741c3805f1cda19843d282e50016088429c8b210dc2221c101826f0012081c79c837903b200047a680fb089e1294044800f1d5615dc02486650d46016c0fc85b100c6276c470807f007211343b28030803b2c9c75485770bf60ccc134866511c2276c04286a9118e016c35a81f90b62018c6a883b3003900260008b1f000a00340018a0500122ca400f86090c1a162c59083db110e1b8458e84670aca080c21f8025019e01c4560880f04de21bc3b38017164e008c3b088b90d0a0eec37d87010c31007e58f8001140a2c8437080710002281458f800316422ca42338005110e1b841bc8cbb09d61ce466586310a46001c411800b1b4236343ac83cd08d208840068f4d164a39b4050857b1dd2372c17f80cf07b610fc4bf8ac1101e34fc18c8767070e395c226866100721e9400f85510005007e5938ea9121215dc35a804504d208bc463823109921aa401083990022354400f4023938626fc2c28680802f2c940ec8449089e131c1ad8017036e0cbc32381c30e4615342a181171326187c22c8487005e0a8a00fc423031d0066354806b0045003e3d285fb001e01fc00f4013873e01cc75f822300ca3b1c4ed83550d521e44010806b044e016400c82050156004a011c05d00b207e2010c06100d60164102805d1ec6008435240139ec60172003c0071642030a003c0070b6e2ca2003c013000601f42a88006801f0e7c1994007800e00040e540078026001c015807c800f2ca40068399000a2c7c448800706f2008c593807d1652004c0148033000a2c7c003807d00262ca400182e5001e0032019ca6f164e2c841e0886903b604f421e848112121e8c0c1876b03da1eac32a87ea8053000c17288a508ba01a2011c01300fa00ac594800d0732072c65d84eb000a1ce466586310a4634fc021800b163e2c746c6807d0026001c5938b290006011c01482210672028400680351cda15dc7548b211b9602ec3bd8333004619f40194023963e3ba40028891000e0de43638729067239b4001807d164e2ca417285771d52004c2bd81a305ae1d3c3de8735088227ec1af84510046015426586fb133a10b2019c2e508ba06e422082a3061600ca008cb2701c6039422e801100d315542204055964e025423b843d048a120434983d502fe21b445c89c310161d42011c00d1e9a000c0c2849d0046395c79c87990cca17ec351826900f1011e006800500fa004c58f800700062ca4172800f964e25a45f88b290d8e22442f3845d1356110419082d708a219cc59082710fd60f54209846b0646120c3e94007802601f4015800f000d00ae006800301de2ca4172834e800f001c59440278c362c9a003c1cb001a0e6400987111aa2000c58e834301fe36342f3807d059211741f480a50aa61f041728cbb09d6001439c8ccb0c62148c69f8043006a))) (q (q (ReplayFast.packedGroup 3 0xbbc24d81230592117409583c900a1002658f800905a62c72004cb29197613ac0028ccb0c62148c00388230016368400b8d8d0eb20f342348221001a2c7c0ec80130b82150400785e900120e2c1c485bb1e722cac1cf8ebf1e9a2c846e582d3110e1b844bf8d3f040614e41c3826f00be0054227804f0c7a1e9403a821b00321b8458f8887001a00241c485e900063d7425f8031009619ec016868c80331a8c02d81f90b62018c4ed8ee911c1005e58f859080272ca465d84eb000a1ce466586310a46001c411800b1b42004c6c68759079a11a411080011d522c9c00780091d7e2c7c7a68003040e3ce46e582d312fe) (ReplayFast.packedGroup 2 0x35440008b1f046500066c6800100960f343ac803d15b615ec1368303164211a43368dcb1a7e263c44386e1044214e41c380c500be3ce40ca800f0aee24241bc83331dd20044332842303060d7c03987870d4617ec72b82690416238435a89db118e1e447b1882d00ce0814201818f1cda2a744ac400f8aba)) (q (ReplayFast.packedGroup 1 0x16dc594400180022c741ed8b1e80032ca4593800d0872002415d8ea90936001c2f48cbb09d6001439c8ccb0c62148c4118da100163d3400182ef163e) (ReplayFast.packedGroup 0 0xd001200043088b2880032ca4004800d093617a41bd80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400400000000000400a0000000000000800080000004a0400010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400400000000000400a0000000000000800080000004a0400010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400400000000000400a0000000000000800080000004a0400010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 46, 53, 55, 58, 87, 103, 157, 159, 170, 218, 230, 235, 250] 0x40008400400000000000400a0000000000000800080000004a0400010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)

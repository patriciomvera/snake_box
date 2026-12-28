import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b857)) (.fork (leaf 0xc217c2d81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12581a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf25dd256)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0xde1a433863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcb58f240)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021842f851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4e891) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb836e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde19c2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef25c)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2844e895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x105e04406)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434859) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12d82a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10e1dd)) (.fork (leaf 0x1ce19c31847) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda13425845) (leaf 0xcf597242)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0xd619c31843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844e899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe2dbe24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c437851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f8ae)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee5d53a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde19c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c69857)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d80a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x72064)) (.fork (leaf 0x14224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf45e1258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5388)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcd593242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1025fd260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021842c851) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d877) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f88e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61b435863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb5563234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xecdd2254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd4da2246)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10760740c)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf8dea25a)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ce19c23827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1298a2)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd159b244)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xe61ac31843) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14622c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb956b236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf05d9256)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd85a9248)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d418)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe16c2b853)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbd5732e4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6704e)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12c8a8)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1a233c668cb)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61dc39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121812)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1308b0)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021842e859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4d82302)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x16a2744c895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf025c)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x104169) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4561234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10f18d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a824)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x123896)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e06262)) (leaf 0x1111d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16625c49883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf7de825a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1962ac45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x122894)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762744d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235464859)) (.fork (leaf 0xe619c31843) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec578ab)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec35863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8569236)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12b826)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x109e0c416)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x17e27c4781f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x114a27)) (.fork (leaf 0xee19c2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbf57723a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf55e3258)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc638a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xce595242)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x102dfe260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822844f891) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12789e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10a16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfcdf23e2)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc35863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd4254)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x108e0a264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10aa13) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2644a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12e8ac)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0xe21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb255d2b8)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xffdf825e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba56d236)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x87)) (.fork (leaf 0x11018f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf15db256)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39857) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xee1cc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12589a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c828)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce1a433863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1288a0)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x130830)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021842f821) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfb5ef3dc)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102169) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11a804)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeb5cf252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x106605262)) (leaf 0x3a43c86d0d61a834c61052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 5 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xbe15c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xe21bc2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1a625449883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf75e725a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738e3)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122814)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a859)) (.fork (leaf 0xd619c31823) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1c22844e899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021c436851) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeedd63aa)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x124818)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xee19c2b847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d88a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x79072)) (.fork (leaf 0x16224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf4de2258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0xee19c31847) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe6dc6250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213425845) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1025fd3f8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235c64859)) (.fork (leaf 0x1021842c821) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12781e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a473867)) (.fork (leaf 0x10116f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfcdf225c)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb5d64234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x20230440841)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1328b4)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe17c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe95cb252)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c244)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b23544c859)) (.fork (leaf 0xe61ac31823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da394668c5)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb9d6c236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7)) (.fork (leaf 0x10d18f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf0dda256)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe17c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbdd742e6)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf3de0258)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde19c31847) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b235c6a8d3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe65c5250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x101dfc260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842e821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e821) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1141df)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb4d62234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x112a23)) (.fork (leaf 0x15e27c4888f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd45a1246)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x107607262)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12681c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da394628a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11e80c)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2744688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x129822)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd0d9a244)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a899)) (.fork (leaf 0xe619c31823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac578ab)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf21dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe21bc3384f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x610a212422843084)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf5de4258)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xce18c23827) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xced96242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x102dfe3fa)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c4c859)) (.fork (leaf 0xe61ac33863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe25bd24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb6d66234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d5254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10960b264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021842f85d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xea5cd252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1622bc1882f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x103163) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcad8e240)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbbd702de)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4f01e)) (.fork (leaf 0x11218f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb215c2a853)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28141ea458f8fbe0b820d4c1a913011636422884d130e0d3c1ea458b859a0cea118cc13046230522c4c34307b50b2e16589868b0f0a941704585863627c418b4515880214522c1c4dd1315160615982ad05bd15e60a0821e8aef0e9c1d183048ae7068c4c0457192ae262a2b0c50309b11566410855886cb0d941b382de85970b2c3fb8559904a0cea2aac113022a0c122a9c9e70d85154628284d88a9f1f543ec82e08a9b0d8c1b082de8597261c3f982cb0fed152e1a8834d05bd15261ab835505bd151e1908327060915167118e3288ab115463d454388aa31e22a0c45518ed14fe22a8c748a7b1154639441d883a2e3a29dc41d171914e620e8b8a8a6f10745c44533883a2e1a211c423170114c62118b7e8a5f108c5be452d88462dea295c42316f1109e2138b628a53109c5b04525884e2d7a290c42716b9144e2138b5a8a23002c5a9450988922bf2261c44915f512de2248af88967112457b44b1884a2b6a215c42b159512be2158ac88883110455e444f88822aea210caad089e108454f44ad889e2a6a255c97d0eb512a64bc8644894725f42bc449f92fa15da24bc9790ac112563a48988891b255c23fc757116911e64bf809d08260412239c3e707a911c61ae82de88db125c235c2970625119e316862f132d0426084897e88c7323c648829888ab31bc0008c7088a7067c4c0410b92fe0414015810a889b24044c0804e888b222c44682e088532b4c56a80898b5602244c3442796ae0e145ac442396ea2ddc0a7c651029e260220fcb6513a62d9a20ecb83071e2e1220cc5d51305105e5a18b41139a2c5a078cb2b01d22cb2005c00b167a2cac59681f10016111c2248b3d01e22bb457e8b0f001611242128b3d01e22cfc5918b25162e2c2c57d845315d507c658089cb160503c65968b2b15c626fc572400b88aa03c42248aff088e2bc42228ae108562b440f88419083a107c2118417001638c47178a608017002c5374417882e29f2211c427150d107e2118a94883b107c552441988322ad20f8c429158503c62248447084a10ac2208b13162a2c045818afd15da2bbc5718ae515ba2b2c55e80f10842107454e8a9f15322a340f88a8a81e32ab45538aa901e2113222ac449088e10945938b29162e11445878afd15de114e56d8ad3136e2b52228cb171602271c581444f889e2a2419f8a8a889f1074546444d8c0625fa224caf3071a2bd2223c425088a2b7a212c44708921094210841d155e2ac45548a9d153e2a6454681ef151511262208abe888f10ac5664445888a11042148ac0888b10ac5674441956e000c55c442b958a0dc45634429883210945594419883e1064551441f8846107c5494423884e108c5424427884e10a47178e2d14bd10a60058a6c884f105c53d4425883210845504419883e1064548441f8846107c5414423884610947168e2b14b910960058a6a8847105c53c4421883210745474419883e1064540441f883e10847158e2914b510860058a68883f105c53b441d883229fc20e841f1c4e389452b441f8016299220ec41714e5106620c841d1c52389c52c441d8016299a20cca75082f25ec538400b92ee298a004c009142a002a207c0091426002a200c0091422002a1f2c009141e002a1cac0091412002a003c00913d6002a002c005134e001a1c7c005134a001a1c6c0051346001a001c0051342001a000c001133e000a1c2c001133a000a1b8c0011336000a19fc0011332000a19dc97d12f2264a182c97b12ee2642170c97912fa263a16fc97712f62632168c96f00150b3e434800a859b1d9400342cb8ec6001a163c75f000d0aa639b8002854f1cd400142a58e66000a151c73100050a863978002853f1cac001429d8cc6001a14dc661000d0a3e32e800684f7171400342798b82001a13bc5bf000d09d62c9800284e71634003426f8b16001a136c589000d099e2c2800684c3160c00342138b02001a0f9c553000507c62a8800283df153c00141eb800e153400241e9800e152c00241e5800e152400241e3800e151c00241db800e151400241d98006150400041d7800614fc00041d5800614f4000419b800614ec0004197800614dc000418d8a5e00220c4c52b00110616294800882e31494004416d8a2600220adc51100110566258800882af10ac0044155885200220a9c42700110546211800882631084004412f85520012096c2a50009049e151800482330a840024117853e0012086c29d0009040e14d8004820309ec00040ff84f2000207dc277000103de13a800081e709cc00040ef84de0022076c26d001103960ad80048193056400240c782ae0012059c155000902c60a98004815f04c400040ad825e0002055c12d000102a60598004814f02c400240a5815e0012051c0ad00090286055800480e702a40024071814e0012037c0a5000901b6051800480d70284002406780e60002032c0710001018e037800080c301b4000405f80d6000202ec0670009016e032800480b3018c002405780b60012028c059000900ae02b8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2600489748d0f174434345d586e217522eec5dd12fd179600485e48e530e744de839689c317b450f85f282fb05ec4e8817c89bb262c2708a0709b902d61c680b489b313644c54007800e1ca21bcc379130d1ce6000873887cb0f944874767913a2622200c40112d1149e0028766881f103c29346ff8dfe260a3fac7f5130d194e0a7897d0ca509f6000827c8fef1fdc4c34133870a04ca1bbc377130d0dee1bd898686fb0df44c343818702261a216c39508590dfe1bf898690730dc403a4837867e00b20d2c1a513010aae00282aa82bb0e3c0ae44b587ca12d20d0c1a1130101a6001806884e3001c1384833913e2622417c8a1131120ae4518988904f103c4b8481f924a262a40bc929131520560048974901f24844c547eb9132262230dc92b13151866493898a8c2f248c4c54107820e25fa082c10512fd136e26d898a8c2b185c4bf459986e21662309c61b12fd1846308897e8a6b18644bf45258c2625fa25bc61512fd1106004853483e3262447a84f10d9d02f629280bd1696105c5a08b43169a189c5968b31163611045808419160502f63f584b7165a2cac0f884b716561fac05e8441163a2c1425987b5085212bc22787cb095a2a5c4d68a9883e32c5c58d81f1088102f658080bd160519d669986751a69202e4c18a350dfd200e4c589590d561dd23ffc0c501860b7a3fdc7070b5217ba0b5c98102d6051c22947f9930205040d681a88d272f0c3498bc48fe70d0c2bb83828fe320c441b89968fdf0c4c18b828b00b60c123e5c7cb155512de25b8b348f771eec6fb47ed8f7637d23f5c4b7166d10a62148ad68f6b1ed457347e78076017417747d1813a098c10a47cf9ba2240c6e947cd99c60ca467241a386e20d440d146e398261b8c60a47c59a66209c69a472585da04641774721800a0c122fbcc5504d6314a2edcc211846304c60a8c0713d22ffa2b1cce30f8a33922b0c3d3138a0f72288c2f513560bc20d3c1a71301138e1a183d889870f644fb83d2808b0abc20680448963208c40f899688a315844c54449844608721f0c3e107fe0f72223c49d02c611f2213c96b0ac509ae4c1842704d61c844c044278e4a25fa212c5bd0c21108e271898a87830f044138986883f1a0434182e0821f25fc08489bd021d10761d283a11329002e20f87cd083a108c2158b73084e130c258800b084a111c2248b5316822d5458084510a222c0c5a185db15a9144656d8aef0a222c0c5808b4316822b8c57280e30bee25fa288cafd15d62bec5888b2301e22ce2258c4b11616144420b8b1e8987144420b84c316462cec0058b548f9b1a145cd441f975a2eac3e6841f17391f362158b6f0a6214ec294c685173110ae29487cd096e2cec21584c316491f365a884b7166a2cac5968b4f1686273c5a044b788562c8458f845108831084583442b884212c45864421896e1f343e7842b08821f2c21047cf88522b623e6c7b515d11f2e3e687cb12fe2aa42b78aa68f9b26045548055154d1f2e553805315511f1e630800718c51f0e64e8005193d1f0665582bd19591efe6b084151ac51ef66e3848b1b911eee4c48df309e237c23dcce13081e3852284ce1b00123872261c4b1162214243da844715d912c626187b9085212c23dcc7b515d51a165c8868513051ede4c081b1008615ca125cc13049630523dacae3013e2b923d9cb41168618ec31a833a834701fc03a419f930e0d141408380816326040cf80b103451ec619d838d060919861f883e70cc217ba3ccc7dd0b4216622fdc5fb0bdd172e2e485cb05c11e5e4c4889f147a22823c9c7f1130d1e3e1a0833706091e2e0598789812a0c123c2c1450d811dd64c58921149224a2238c35908e11d9651b88e28b0b13c44c444df89be262a022c547060a01142c247639316255c44089208ec30e4c08b83988ebf21e443d82e089e324ec278898a84ef25fc30a82770eb7188419d4759838a071c16f4749926e21c44954737937207f239ac1630e6704e40d6817e8e63089409c81fe8e5f13cc11481fa8e5b071c03a472b8ee21dcc17046f9887610e416f46ed930e1fdc51e87f884ef25fc30a82770c211b763f989868d9f226c4c446c1844a0872059c215043602cc31cc227060918de31b8639132d18c646488c51186231c19d86310c66265a357cda7119636a2356c83510760cea345c1f9136a07f22d8c5050b6108ee609823b18291a1e2d085ea8cfb37e42878dfa8cef260c38d86ab0dfd19d6417882b067519ce33289828ce327540d245d98e9a176446688cf132d19ae2c789208cc7221444182e08cc3169c4c3465f97922f7a32ecc130456305232dc6230cb318942f046579436186a328c7fb130d19164c081a913ae15ca31fc8b9148222f22c5cddb07ca377213cc2790b150ea669983a91a6918be1a384dc8c5b341c68d460f9ada0e546b745f99bfa17e2303c86f1311180e1ad83d28c03127418b45ab8b56381a2fcc5ab1c0917a646288c3132d17864a9894b132d138e27189e309b117762ee85e10c2d17964a9872312e9176645b8a55117517562e485988b8f18fc19d45c589de170e0e484de8b8313bc26f45bf930212742b945b1839213922d5ce010802380a2ceca0707b516562ca897e8b2725fc2b685928b2f1acc35882e08b1f1f842c745958c222894309459392fe1c7c2e686108b23) (ReplayFast.packedGroup 6 0x285632088c90fd5284e3a988ba836f06dc25a4a119a5634fa03bc0771071283e63e828518fd282e026896894130fac1ea4a05920636045008d8f1407367c6d843c187820c12500c90f0f7e16ac43d85290bf214ea4fcc6e1067527de1ec89f907a927ce5f98c0693e3168c2cc49eb8b3e166214dc6cf053620aa4f3c613144612da4f2c55b0c4217c24f1c98911d621bc4c245b592fe187c2da861493b713bc26d49d3930e1d1c4a486dc939f16e42cc49cd8fa2272c0a788b4939714340a687d0938f187c2d285ee930b26244bc8984934326841c9466187de187c33044d98a0a136224ac0bf01820b7a142c495050a261a47cc8f911ca238a4dfc483007a0bb24dec21913aa086a4dbc0bf018224ea4dac96d034d26c647c88e791ce238a4d6c725125205ea4d5c98b0a0a108a4d4c98b0a0a17122fdc5a10bf617524d3ca310dfd269612b86fe934708940a0896e9343027c04e86108cdb19b433482e0933f0b7c3ac8998933b09ac04f8610933704dc0a481328e930d7405f8748933304dc4c9c15f02652646113898f812a08624c6c5a70c3e17ba4c2c989105620bc3a1897b8c820cea43ac87310ea0b824bcc8c711920cea4bbc26b0dfd25d60d88973807605f24b8c9b906fd25be10e89c1043d19c64c086710ae513c627784f10c2d25b612f8265132925ae140827c92d300c40608161106d259e14a827c8b8b17144c5496583a6074416f47018e2a1c0437f4961835a06c42bb425d84ba1bfa49dc437086a0b7a498c17713b205e2494c1ad03620c123a4c09b00f61d22278c4f11311249e12b8676924b094c09b81789243262c49b88770c2d24662eb859890ff21f443f82e08ea31d4439c42a785420a9c45a49119a7e35041d48d271a12344a447c665130521ae6c48d9c8a7f35f46ac853e90d334dc6a448678a7a34a2432cd0f1a51218e6878d2290bb33a467f485388c6334a428ccbd19a51f0665e8cd88bef17dc3e0484d983230ba421cc19186920f62898c028fcb2fbc60147d397de30221a0c34117bd012e0258bba8f972e845dd47c980962ed23e1cba117691ef63dd886b1a711eee29e88691a4914f629e88671a2114f629688651a0114b6257886319d512be23187c319a9118e23184af0a5a14f4642446388c632fa257c7b1095e217462347b18d0a214c61846858a66213460d45338a26210c60245138a2620f45f8451386821f2c5f04341867e1a145e5433f809614cc5db404b8a56144c5d1402d801e003419f804b0b0200b219bc3410f921f4c19b87b08f73259c3f2475d92ce1d722bec96d0af91a5e4b586968c8f25ac323452392d62142232c52308c91086210888e889f1084598844f0f7a2d22295c4210a561ee4599458b8b161eea436c86d0f7522162c58884921f21b4442490d9b4a36da485cda31b6d241e6d28db49207368c6da48fb9b06365247acd831b2523866a8854291af34c46a248cf9a5e3512466cd311a8522ce6978d429163341c68e48af99be33d2456cce119e9228e6708cf6914314e466444559876115244fcc3d08a922766088c249137303c61248999822309a44bcbe717f5224e5f48bfc8017002c5eb489180162f52447cb310a55108644784211611223e5828b1c8a13382c284453b9c121422298ce0b1c1d14a67048e0e817b02f45df44ad817a2ef2005c0bd00162f02215c4ad174902f644785290a7614c405e842b16e1223e2568ba8911b12b45d345099c1a14222d5cdff0b551eee6f787ba910b37b43dd47ed9bd61fb243dcde90fd9162e6e2858a90db370c2c547b59b821ed23dfcdbf0f691cb66dd872c8a87357c2a145419aba1502307cd5b0c1e1efc6b3460f8c1e35ca435cd2110d33434433ccfd10cb339c431ccd10f87118c65d4539991a14e229bcc8b0a6d14be643852e8f83320c29644638a7a1f043e18c8108c6324a3e1c7c319411f063e08cae88ab313c22a47c798a21152290cc4d0a4112ce62484b28bef3114257453d90ba14f43e38c430bee315a3e3c7c718c921766168853982e2136600884397da20f65ee87cb978e1a165d985338a262e7a295cb47089d144e3de86850a6614ac5b48b450a251a163428b928f7b2cbc3dccb05163110a654c84288a8b2a5c21445098a8a14243dc8e188a13142471045458a8a1ef43dc8e168f7b142470f458b8b1637643de8dce8b17162c6f147b58f6a375c3de8dcc8f6b162c6f0472d8e5a37543de8dca8e5b162c6ef45438a861efc6b545438c1e35da2a0c5410f7e35a22a0c60f1ae914fe29f87bf1ac914fe3078d708a7314e429f8463193514fe3e18ca88a731f0465b45378a6e14e42318c988a731f0c65345378f8232d2297c52f0a6e118c64b45378f863292297c7c1196514b6296852f08c63252297c7c3194514b63e08cb088ab115429685f718bd14b63e38c6c8a43150c29085f718b914863e38c6a8967150425985f718b512ce3e38c68895f14fc25785f718b112be3e38c66895b12b429c80bd16da14ba256c685172d113e22785370a5a14845b5444f8d0a2e52214c4b30f6a10a4257844f095a1f2a04bc371012e1cb2418c35f0812130a03ac37100f601d205bc371016e025c03a479986e21e622e4c3710b921e6239bc22502721cdc398474986e21cb2360c749131518de0a086c08c63230c46286370c610e561ca883110d9))) (q (q (ReplayFast.packedGroup 6 0x1a6c2cd85af0b31002642c8008934f269c4c147cb911a1f2a594c9570c352c9e3518616964b09f416f44db93161be426d4b218b522c82591c93713152c863a389490ff92c7e6a68540963b2c744c448499276212258ec9790c821d9a58dc88113152c660cd87d50eaa2c3257fca8b05e9251e4a3882691c32bfc4c443df881a0f7a05cc8e111e900c605c8161006115be19f83410cbe29245d7405580aa15bc4c0406b80d601bc0fd4ab99a76183e55c8d4b0c1d047608e862712fd2c5605180a903f501ce03980a503f52c4e35486a705c12a365a18b41023a2a5c4bf490d931236146c58da1121a243c2d58a710bf221ec54687be96231c6c4bf4b0f9286209a586c75f0e821ce24fecce313fa3392434c8690a7d2c2e3c38cb89613260c38987030dfd2c1e0c089af02fd2c1634d85bb13d511fe47f847e95ff190c47686ce93e3153c4f84afd825a0c1257dcc07183918e6112863895f3262c28181c909b90d561aa8281055a21224f7c97911790c6618c89ef062d2bde4ab86c093db0a0417b46f198261bc460a41c185e227b417741bf837e07044ca47e78e4a1f9c1824af59a9a367c2a08af3956e363a578c09d072d2bbe0b38ada95db1c24479882695d727b41be4ae98b4e0cea4e1c1051386041a573c13b0fd5256e355895b12592b963a082e0872f0e644f7839695c7261c1fb808706f919b60cd81970cda260a570c04f0c0128a6514898895bf02741cc4add8e0e16a42f54adb890605e256cc00306092b5e351893d125928a63b38a2910552b56355895912592b4e41d897915a3000c1d9830482f300f40bc4acf8eaa1ce24ddc21d13760862566c13704a607da535c305067a0fdc01c82ee90ff2624170887f14d52b2e1318452958b21c44ab892c8e1721c456247058e0a1c2c0bd4ac9813a041a563c08506f90426084806d02092b164ab858f12592b0e33c8980958300f424382ec957f256440741c3908a0fe44c3834307b906f65e18bc5037a070c1824971882602741c9419f868a0a044b8819e8eb7187c3ad4a7592722622063c179018e05ea510c97f096e288429a40c983ee03240fd4a0985060bd214ac345052a25aa097c12f060927fe2a58a0886ef261c1bb89ff06f129ce2778378834b26040a181ad034927ee1c7833a89c716244fd84e292ab210442589968ca3261c32887f4885715145d88981173a29242158bb917991f3e3e78a7314ea2552500c7cf140121b63e7886c91c329cc470453f94ea29cc29f472d8f9e1cb2307ca730c1d22362a2888c8bef283c2fb44638a8a283c214846319b114be507852e8d0b15142148685186914de50785369143283c45044ad8a8a12b255ec5450855012e2148545009502f62a280bc8a7b10a450785450a7a348a257c545141e10a42574853885215145078852907b1514214883c8a67151421485328f7710a450785450f7514b62148545141e14b467f47c9885215143e447b18a8a10a43d84abb885215143428c2e868315142148340867f1514214833e8a571514214852a882f151421484168a27151421485131811225e00588969127002c44948678a8a283c2148866921f1f3c487458b8f9e162a442c7cf11091ed63e787b48f7f1f3c3df48fb94ea23ea47aca7511e9150653985408a8729cc6a98542957329d46bf4ab794ea360255ac5d10ba60b82559c84b104d2ac60a58132955f0b7c238829507252ab633c89829557053410e4aa98cba3082553c8e511d2265a379c97f03c6159c13b46f18de61bc419d4aa5867625e43a688ba95472a2c21689949543211c4134a258ea6289254fc7db0fba0b8240fc959126e207a19bcce3066e339254ec3ad076a265254dc32700720bca54cc2b505760b7a271c3eb09c5170e4c585050b852a5e5a186271681173e58085cf1605113e4c38d0b0752113a54ac50d029a085a549c13b0c8607fa518c983146219da548c87112f220ba547c87f14ee0b82546c6af1b612a2e191832513292a262a3828d06392a1e040822703fd2a163e68cf08b130fac2c44a838f9a33b2540c5ab10f617e45384a7f91fe22d43a9841e94fb0f744fb82bf0929164615c83ef0b220f5a53dc40506860e4a53cc8eb11c529de4c4893711231d04367400b8a8a22440058a49175d002e256800a94eb35e44438d7a8a8b2d9409d8b668853151401f842894e7355c1fc8d5494e338442844a6f8d262e7248bc91b122e22d2536c959110224b2394c3a30e510b1e16388bc94d71cfc3674031806220da534c61504c21842533c0890b520dfa50eca1d0bd929963118625132d287e4bf861f0b66184a328ca1f0ca1298e4bf833b0ad209da020c97f0c3e16cc30a402f805e010441b4a61893211f22eac5b70ba9297e3ab88c090930a4c13e43f987f221244c3459592fe16f42ca4077811e01da163c2c7116918ae3158629132d29761618a05880a15824aacd191a56281240fc871103d0236046807680132554004473b8e761ce2227cd130843349c69d44178842105c2274a5b810624a252ccced14af330466b48d39b4e234c6d44a49978606d45e24a459a660ee469a4a419b16366a51fc97f147b02740824a358a5214ea519cbeb17e528b64458a248d5b34cc3568d34920b04a41824009920a0022512c73d0e71285e16282bf05bd281646b891111c2353447a85411409) (ReplayFast.packedGroup 6 0x2d5c5808bd7156e14f2257cb0117ae12ba429cb0117ae214a41ecb0117ae20f2299cb0117ae14ca3ddcb5717ae2c0455b87ba8f932c043e447b196022f5c3d84abb96022f5c55d434196022f5c1a044179602105a32fcbd70cbd144e5eb8b010a25225e5eb889680172f5c0058be717f9219e5ab8bd716022adc43345ab8cfa16aa2fcc67d0bf130965ab8d0297cb2f5c5f24be397ae2f8a611cb571a09306e4fd899507fa0f7257fc24d035e05fa2afc55f15fe0bd22afc8450abe17aa60cc72b13e1274e42289d2981f1c1c3fd8c0f09c1305e4bf871b0eb6195e32b86149777198c32688b493930f544e483dc95ff0fe45dd46498c92232452149f993f62bfa36fc6df13f100b616f87ff006a00b2608c091020d303e01f8c0987f20bb2327c9630c9d301601a80c50059300e20c86fe950300d402443d38ffe0f4a4dfc4090c0526761f789be8a5b2f5c5ab8b01095e21745ed852c8f0b19f44428a8086ef2f5c5808beb0a66197442142198b0a2fc41bb4145828a08943c2899d0431300609d8767149e2b9a5fdc48b02f505e624588ed02f12fc649b8087130d2fbe42184b297db22044014be9931624e45934be18c3229445ac4bdf814e016c57e4411882211025eec87714f104fe09f813502652f6e4fe8cce91272f5c5f288928bb730342ed4bd984d61bfa50cc98b1102205a124c5ef143217ca122c249048a0c1233fc67f02ca26025ebcbd903962f6a554cbff18162aa25eac03b05dd2f4e09181068a572c042e78bd1162e14aa5e8c3ef17412f2e2458bbe979300ec19381c0978f10244bf4bc195e6367a5dfc989118e20aa5dbc3f7176d2ece39b8bb2977b21342fb4bbb807e17aa5dbc03905ed2ed64318868976718e4182808503fd2eb61cd89c107392eae2bb83470705263e282898e97530a441894ba797d619745f98afa974b094c54341838272060a5d1c40d01760f5a5d0c40d173f02ec1ed4b9b8a0a1f4219fcb0112fe2cac54b833e973318e410f4b038a562c06580841916052d865fa8c0716c12e5e1fc85ee972b2b8c66d4b93930e21142d4879287b302ec1ec4b918eda1dbc1704b8f8a0a0d1c2778583141a17125c6c2df1717026c1c94b89931223ac4154b878d3e1a84170423f8a8e08fc5454b858a3e2cea295c52b082e2a5c596477f8112021c3fa477d8efa1dfc2f54a439176290c45e4b1d82761b3a0b4c16902ce0d924fdc3e3163920d61d9883513f52e0e14b850d12e12e064c1870710152dfe4c186a310151e3e671878f19c92df62598c1d18650396072830496f702b410a4b79861a0c0c17849a18f822682051c37901460e025bbc9870b522dda259cab7096517de55b85f68a432adc290489f956e227a22acab708a912be55b84ae90a72adc429452d956e14b25bbc987127a1b725bac92f14c92dce4c383050aee0a0c1bf4b718c821d6a4fdc9fb06092dbe143827c96db0fdc4c34b6b910223fc4714837880604840884049818a012441b4a5b87020df41418a5a89d7139c2758b4896d3053422d406780c6019c1c94b67873a01c41c94b6599ba2a12538cd131a5a235c05c8903121e16ac53885f910f61efc6d88d9f15e62c7c69f891116c71f1468f4a339842176c3718a3296c3197460e4b5f89da103a526c8b5149a22da562c93715890b2e165898696bb001419d4b2181020382574c1fd03f2095c04485ea85972ba41654821930e20845904b5b92f21d3c45f4a6d8452088c4ca49bb844a05144dd469d8942013c18940d18d3a29b2067c0d1019e0bca5acc35f101d18ce04e840907250e563198394956f310412b8c3e817b2adc05e89df177102f605e8bd093bf2f0c5e28bb113be2eba5abccfb06be33e23f5c7eb149a1b3a5aac8c9130e25e42d382ca96a7161449b837c81db07dc07681f896a317344bf44b98b0a12e440b4b4f838a10cc5584b4d8cf2260a0fac08704a607dc4f081f485130a2413e4a3b93121d9c51d882e9697013c2068312969306cc0d78994968f21dc2cb892c968b16842cc4b3f860a18e40428b3d80e62c5403580b4821725fc204810a96770d0c2028b1896732e743e58bcd179e29245d787c28fef0fc43fb4b19855e2c6259bc95f10292cd638d85cd0c29015669d8d3d0f8a347c431405380aa014c4bf464f8c9e240445a4b3392fe1c5c3118612966311342294b2f810e07da590c7450ca12c761f6899496330f9c1ee49e9953e27c22cac97f10b616524dcc98706fe26e41c049a199da1f324a0c937134122764a084009133227444c8c13182a302c4f48bfe9473161449b8af8936b004400b8471052210141c949a19316185c51c861a8b9f25fc59585cf082d23ee4c083a5074225844da48f58a0a26822a1c54311f514be2a188f4896712cc29744ad895a2f4255bc0bd17a523ee55b88fa8a732adc6c845378a6e283c29c8cca961b14dc6634ae38a6e33122a0cd4f0a81129e48084a713012a460ed8b1c9093005442449f183ae2c320eac1d513e1222e0ec888b0e560a1439c4a8f95222622516ca8f131128964228b209337075c58c49238b0a2b8a379c1db0de51da63b48a2490b3101415783da903f207c4c546a58eda28b226cc6a313161a9426c47018e02260a2d1c6a10b46246234dc15f133510d64c5893710e2248a018c04900610d5621a83548b5f0adc21882948b37)) (q (ReplayFast.packedGroup 6 0x308c45188b1095e26f40ac8b9d162e351c4c18cc5149230a465c865d106e1b645ff868318de262462c867917622c0c59c8be30f86197c5b08c330966330455e80bd17ca2fe45548c370a422b8c5b28c231126226422a88a119ba228c45884af0cfe14140e4835b078a1b64662898318de20dc4c48c590a0a072428b835b0312129c245848711c60af442e809d12fe174418187a705ea23d41fc86fb0dea17ea1e2c975116905661e583c507fa0bd40ac8a6c895f17440eb89890d5e36146cb8db9013e02745a2897f16562ff45c38a971bce2fac6468c2508c612bc67748b5937a1d8431c485d937a0e641118229198e29b236dc9fb05e91b6641b850518de0d6c4c184a7131231642eac5d10b421aa42ea8b4512fe1b6c36c8633053222d241bc189198a29244c18d47162e2c0c59c8be3173a36e44d98493106e14140e48c6f06b6062a41bc679176226243578d85157a02f44498be517f2226461484551972228466787cd115e2aa461b852115c6336c6788c2311622ffc15784050a0a072432e851706b62c5c5818d971a3e1f0c32f8b61186612cc52c8c251a3232d46958de711ae244426680b9163e09f44818af31b3e36c43df858b0b5614c428485f90fda1cb46d68d9b1b16183c02a885d10a217dc4268c8f04c62e6c04e8147137a31343ff883714d9062e20282af198a26cc0c5865d1306351c58b84a7131231ac6f38b9d157a02f44498be516062ce45f18bf9113230a422a8cb91142333c3e688af149236e433c867f17621f0c32f8bf50bb630dc2908ae319b633c461188b1196a309452c84b3186630743e98beb0e0e1a646648263013a18cc0d489b50532053c0a388b50ffe1b5c23c85cd0dfd33264bf8b2b152e144a663c9fb02aa0bd262cc68118b2107a662c9830cf2260265fc65f0fc932f61a18cbb8aee1e2265bcd331a6a291441a4cb59b2e26246c286af19192fb65f6898a97cf16cc5f34cb38e5a1fb42fc47ad8f5a184a658ccc319ad20d641d8834995f027c3094cad99ae349c655cced184a344a654c203040a0e4a653c85f184930be49b8c2e994b1d1c5c448f5861e1e9447a4ca3806a05f2650c505039225fc650814117351f3e3e68ccf19722e7455e80bd11262f9458b8b0316722f8c5fc88991852115445088af1162347c595853f16c230cc2598a59184a34643e78d2b1bce235c48880b9163e240c5798d9f1b621efc2c585ab146a17e43f6872d1b5a366c6c5860f00aa217442885f7109a1f946478beb17621c1c5bf4ca192fe098c04e878b0436041c4ba822304520484641c4891329062e0c58c82990b0a2c190831a990726cc0d88187035a321411080950a8e320c1824c9f8272151a64ec6791305323668f8d191919326e6cd8d131b1632666938ab88f130e741cc828b0f11325e61984b2992b01bc10042ab860a151c155407980f220e2097c39d16ce04ba649c2910725324601d832705e1323e58b897f16562a5c41e4c8d9a56235c48880b919172c7c4818c8995e6367c6d88c878f7e1e12642c2270c72151c641c28b063532060e784cb05be09f6148827c87372a74047839a82b713dc0ad839c94f321bc53c4c7f855e27ec54582f298fb13dc27484de93f30abc4fc495f90de28bc4af8c7496bf09545af4c7b80760c9c1794c7994b2309263bca8b05eb0bd44d782f298eb23a455385e912a222f2639c4f716cd31c63d885f698df21bc4c44a03818602640824a0192062bcc5018a008d9721bc47f8a7880ab345469380550d9634ea635c86f18d52416092890498db26244a489e28acb15f42b240d1927a0342635c93715a931a604e89c298cf0b84632c5b90b45318e3a388eb12921b3a429c8530f9a217256bc88112ae2b5a630c85110b9317e39e8ace98bb0fbc1764c5b8e8a2292593c98b127a2c9a62cc72b0e71315e337898298ab25fc42d85bd0c2910a621487bb1a3e1f14434474b93461e2a048c09106091cee3a5873a8aa30d6c2a84c538e8e1e4a625c6a9189530f65178c3c98a330a45de4c4f84da17ba0cac195020931363b080b294b3333c65c87cd14b11d463958750989716ec5a242d985b205f2624c3f907ad1d463a088790ea1311e3a08750988b1ed43c249d38b52274a621c5a10b722462620c0a7060930fe5228305158b34cc1d98d3495071f5c562485f999e330c66b8a82902b217c40a4c3d83c607a45eb4a638082298a61ac223043d2b466998d35148a2b443564c318b421752615cc2b130530be3a386dc951f26240ed81e50c822a3a616c9890e8a2efa39cc7410ea61ce2615c49d0cf22602165c8210595309e28785050d8130263a086dc97fb1ac4359872b0b2e1d4c4f44b4f826e2d3a5f3c1e903ca1d6c3098a1b00811bce60982451829159e3ad86f30ace288e511861297af25e445f863f0e9a192c19d4133826e04ca5ddc96308fd2d5e325863e93b7262c1a789da947b102451e4b0189c200fc1248c090bdd2ade3eb87550d4929c669983af1a69283e5dd82e08f7b21a421486cb87523422364c6cb0d9222d233ec87b0bf115be1ad8a5c8a8b19f4538453f97ae2c042b7442996ae2c045eb8ab70a7e283c21485450f7a3522486c67d12191f3e33e87ce940319f4500485d96ae2172231cbd716022adc231468596022f5c34248b196ae22c2316cb570c59012e580804a8a7b) (ReplayFast.packedGroup 6 0x8c61578231047608d436d49c3813a098c4e149bf83d6078c0f48aa4847319043cb42359826305411c82350a8d0f6620483d893771d4c20f49a18a72367a261c4190b9a2f1c26144a380a6128a4b9ccbf1099259e65c8ccf0f9a31824a0ccb9134123d62b48a2090bb313c2f5484989ee160a41bc98117622924299430b973a26045d88a49061505660ac89830cf2260425048358cba30723f9c4d3097a07da257c679095d1d7e3af88e28f9f34cc69a83af076e26523d6c343083a0e7237ac38f06091b2e01b81808893097c22446a58ffe26fa317cc370a4117ee0c58973187d17566d388cb1b51160634c87070dfd14561dc8834899f145c1f68b5e898b00f462e44af894226020a2c9bb028911e65b3805d80ba2bf2233cbcd17c50be617c82ec88c32a644b3443f88e22e32211c98b10ee25021cdcad115710d8e277862e83330d8c5c541898a9a212416f415b99da30920acc15b094e260c0ac84af131105c6131847882b3056c4c181590846056401e815b131622044c1880303120abc1f78c5d15820bd40b883231312351c5368679086a309c4c081cb03320e6c4de44239a8e0abc1f78ba30b9e0664561439b813a173a17cc2f905d5056e0ad839b07fa26221fac46712f10e6e33f8c6f02b200f40ad8983094e0e6c0ac815b057a0fbc17a83028737238c2458925131231641b88a9918b90cce1998a6c85f72af405e8be517f22aa42ed8b1317ea0bec185c7c30cbd061e04387f282b719fc0ad84a7030e0af453c8988860f07340e782de830f0564155815b02b2061c4c142fb882e30c459642b380de02a41cb41878312094c253803d0cf2260434089b30926262453c8b9106e20d6c4b484050a2e10fc64281cd026e2c1c0c381af1252266454e80810976131464a839882b7056c0ac82af05570d6c502415b8cfe06246378159007a260c12984a70846124c15982fb057a0c1c17c830b11c6122c399892502fa25d4175854d0b0206bc1fd83f5132a0e6c230815b07620aaa17dc2b308ca05644c18423056626cc0c4803d04a60d6c1f784050a2e0bd464282fb064611840c08139026e151c03b843e88cb07342678c8080ef02fc03b4461925231cc5a442b3856605644c18423136625a221fcc8505be153413e8291098a0c6c5b389290a8e04e40c044238cf226020c5cd331a6a30fc1db83af037d05664c18cc502b2062c2538989084612ba21ec27b0ff9108e1ad898907fa129424989b3080a211459d82af190a0f741f682db07c60ba4173831b05320a442828423185e1a942d0841e88470d6c2ea8423131221bc0d68b49125213a463e83b5048e073428a843d119610fc23284608bab19fc0be43fd8ed61b2a0c5ccc51306351c58b8b03031606621e2c9e1042d0dde0e2824d828e1f420ccc98907fa0f120c7c4090ffe130a0c5c98903160d6c0ac8cc51306101424984a5061e0c3459d860307ba10641fc83ed07c607242828a6d0c662eb41c9897f013e1bd44fd8b4912da093413886270332063c4b7871b0f5a2cd20ccc1591676342465c8b9d157a02f44498be5162e2c0c59c8be317f222646628a4906b6062c18785050c660cfc32f8bf50bb6227c45089fd0cba0c3420286030832260c1ee83f912fe0fb425283e3131207242498a6d175a1bd45a489fb049a25b413886270ff62fac3e98c1d1872148457188ad0c5a2cac5b38c6f1a8e06641ad8505094e175462c419997fe2a5c24983e307da1294536865d07f226243578d851972292458b8d971a3e2e746dc89fb169225b42fd824d04e2112431b813b0c4e06643fd8bb117d60ddc3d884b30bee33043e08b6519da308c6128d171a2634ac69388d7122202e458f890315e6367c6d887bf0b1616ac51a85f90fda1cb46d68d9b1b16183c69d8d35187e2b4c3038c908deb13a41db86ed011216a436cc1f913a207ea303c48b0f2d17ee1f183ed13f62d241268b06831726243578d850a0a0d6c1578159080a0f741f68603083233144d98c850f9a12942498ccf18de32e452489831a8e2e7455e80bd17ca2c5c5818b3917c62fe46cb8db90cf219fc5d887c30cbe2fd42ed865d039230a40c58c3717fe328442e8521152e027457187cf19b633c461143cb8cbe2fd20acc983094e05641e58989095f262c341843514f21db42cb43cb930605641e5898907fb262c44084350d6631621e5cb17160605644c18cc51a8e0f165ce8abd017a224c5f28b3917c62fe444c898b1102200c554889f17fe2c9c5d38c390a4214dc3e68ccf115e32e45718cdb19e2308c458865d17d637945248db9196a309433c8a59176212cc3e18cbf108505662538159078a1dac53c8988878b2e7458b8b0316722f8c6148cc5149205644c1835b0392141430384a70a2e06246a38493080a333c55e80bd11262f945fc889908aa2c5c581867917621f0c32f8bf50bb630dc29085370d061a0432e88451b72262453c876d17222ad42d085d517fe2d8461984b3161a336c4518a85184622c41e5809f013a2d146478597109a379c2fb83c4879726f41cc822314da10741d786ec878b329c65a4159931232e46148b9d157a02f45f28b1716062ce45f18bf90db22aa461b852115c62ffc41b850503921974449889908aa228463785170312331452489831a8e19e43418c5917621f0c32f8b61186612cc6608b6519ba)))) (q (q (q (ReplayFast.packedGroup 6 0x806120803d07de0be44c486af094e260c24588e3055e0bd41908a9b0f9a32246678b9d157a02f44498be50b3a10ac5f18bf9113232e46cb81591b720a7c12083ef13121abc6c282af05ea2a6c1fd87cd1912124c2528ccf173a2af405e889317ca16742158be317f2226465c89831b2e05643e28db915ae379c6a386550b9e0c2c5fa85db113e22844578201048205644c189890caa25fc34c8963094e319438d85bd102a107c3aa88bf11861c0437f8709096227e42f4420197fe2d846148c39186614842598ae3198229645b28c251846346445888cd0172240c48785ab07ae17e443d87bf1b62367c5798b1f1a7e34b46898d09010e13bc12981c9066608040c3429f97d6094c3798bf30bb6227c45088af0caa173c18587d3183a30e42908ae319b633c461188b10d9a19fc3418de7150624dc66a8a7703960a7c09d89fd174a24a2366cd4704a6361415783ef05ea0c8454d81c9199630a46848c331a2e12cc52c8c250a89080609c82008cab0abc1f78bd1140e2e8a329c99b083d09064c48241130605644cd86530d022ad2329cc89094a124c25389830482238c245815913360abc20f8653189607242d084cf055e324462186f705e22c0419483330c42187c4bc8c8114860e3c0a7898f0a8d194e4bf840d19c5109e0b08a808483260c12084190b9a32244d98170848309044c442a7810a02d2120c1590b3a22946448493094a090415789b31306129c6dc867f0d021a0c46a86cd0d5e365c3e28ccf0f9a32e45ce8abd017a224c5f2842b17c62fe444c8b1716060c2c5fa85db113e22844578beb0fa620d461c852115c6336c6788c231162124c252823117fe1f9442184b314b2309468c88cd18a234fc6a38b1f0a86240c0e48a49084e1ec45f5842b17c62c5c581830b17ea1f4c41a8bff0fca1f143e68ccf19722e7455e80bd17ca2fe42ed8c390a422b8c66d8cf118461abc6cb88931132227c45088af116223244d78de712ae2a0c49b8cd50d660a9c14f8653163a195432384a9145926be24984a50462361464547b19486053c5cd46cd92fe10346504427952e351c5ff86af162e2ec46cb87c5173a2cac3668d3b0c1e14e46cf8c871b621d543df87851bce255c5418937117e0a9c37b86fb1542232446188c5118e2054329827714ca19542708427007e084c24b4241894e05644c18c890b3a2ec42528493162e2c0c18588a508562f8c5fa8beb0fa620d43e68ccf19722e7455e80bd17ca2fe42ed8c390a422b8c66d8cf11846224c44c889f114222bc45882408d9b1f346678cb90f6217dc4b38d151852219a120cc6b1bce312c4b186af17d62c5c5248d970f8a2e746dc841f0eaa0a9c45f864b118e1ecc12089631896107c3aa88bf0e36205436685bd0e36230c4b186ff16121c3c12584b113f109065968533135e133c1208d85191527e642a881c84971c3c38185e88483304c60a824b048227e24d7c489135e36146458c13182a092c1208c7e914b260c2d482af0d02229420c85cd156a25fc14f840d19b2312436e8949131122964c488d513061a0c340867f02b20abc6448493094a26cc25388a50e0e25245508963160a0b843aa829f117e230c46286990e0e16a437f8b090e3a33944cb48a599ce0a7c6748949163a072438382af114a25240e48707055e2f2c41586cf11921af43ad89770ff60fc417a832706423322452cc0f099e2bfc310861f13f225e411484f9148622940a786bd12ee0872674c97f081a3282673c67f055e107c632897f081a3282645cd47108612cc52c8c251a32233462880b91a7e322a4a3c847128d30464bf811d182131466968d1518a2259a672c4b1107e1ff2671cc89092612944d9898302b219fc20f8c4b1941321e3578cd51b62379c6434ce1861a0c0c1f782f48b3b19e44c143d79c22142216cc59d07ad0b5e16b82d898930fc42ce8c489913260c33c898087b30d6c1ec455f99aa379c64442f18abe0bc25bcc3030abe2de266fcc1d17dd33661a78b8c984f309c5b04333866618e2640c55912f2320419d4cd58b2e2a0a669c13b03ed159e4bf81e30acd11ce1a784728d0b1a142594cd1931223ac3a386ce999b25fc2de8963008218545348979148622fc325874f0eb5332e39b84ef167d3326282874a994332146504a2384d609de4bf875b144609da663cb1f1403365c4c48d850d5e280264acb9118be0b82477c84511de3252662c65f0fa532d641e865d109932266cb86af120636146444c958e22251a647c34f1631162e5798d8b1b3e366c6d88dad0f7e162a646c86f131132063a785278e8a149a210c4210a8131ce2158be298d32ce45f14c5d99de30923afc8eb0d021a0c5c8875e989f173438d858098630abc5024c198d06306420f4445931611145934c27944a30725fec3ef05ed2f364c08bb1149214b223cc47907392e7e1a18b8d87ce0f6a559c8ef0e222aca2e5c75b0b9617c23f6c54705e91cb65a181231681162e2c5872d0b561fb429885f90a110fee01e83fb09120be25c5c13b105d06fe0df830496bf1c5437f46c7942e0aaa362c1b100d10b1e36f86c70d8a0b1a552cb4505c105c60b8897e944b1b8c5ff427b931231b413d8a2492e725cc2fb4a3593fa25244c449fd830204ec36749fb938625fa4e8cc6912fd25ee4bd87968db710245cf423b88122b7a11ac2630209) (ReplayFast.packedGroup 6 0x156c31085ec938b174c4e24b0982460c12582c5cd0e21298e4bf871b14c52c064c586ab12b2286257cca4717252b7e6788842950b2a144bf46e3977a1b8c19c47bd89161b3a29ec53d0f79055661581548ac7158c65c4abb835a2c1a3cac79511c509f615f827c956f0fbc4e44ab187de2162550c77705bd01e603c82de952333046564531908a2dda284c5310a112a1642d8ccc8acf0d6c2b34a818b6e1842512c48315011a165f78a250d092a0601e8bfc877330ac1dc4a7785321d5c3194567881227e21d9c1db0acd06fe1d981be91e323c4461882a94b71c0c2f7489d929e227252ccb0d19b5209601b817c8c5318a419d45959a7a150205bc1d3016d141e4ab85070b291ff62d388250ff928b60b38b4e8b6313bc1a385b0940702e466349f98a0a2b7a126c50503a20932063c0c7060926763a08ace8dbf0ae44ce453b8d321b7c36145298a5214ea4fbcc3d137d27c6131809d081231324f4c0350df10666282819893a7168436e49c5908a155c56e43df855e0f7a379c8790de526be20b87c29337336c4c7ccf1100925f61b28b24928f0d3c2e0c3e7139116561a785c0895f13bc04381fa877305542578982875f25fc2b687270b2906fe1dc83af037d228623788a092830d1c20e83989163258c3ab8a4c906b2fac5f987d3106922966968d3e914305544c186791302128219ccbeb0a6619745de433389de2be211fca6d06720cca11ec23f047a2a2a3a8c6810ea2107a44fc5d11895180e20286029127065c20f488b930e0fdc52d487b97ce25fa42fc19b03b227a229bc89f0a6d115622a8536909b227c45045ab88aa2282298c5ab0a6114a62d585289087308c458481998463462402cc231a2d12b62568be4817b02f45f24521987214823e3cbcf17c5061e1f5818689870d6c26145818b02260a3d8cc2f130d1dde501897e8e7331f44c5436386c6262a388c58113051c2643987388de71f5462346cd97c2262a360cb8f13151a1e59a897e8ca7079454845f9874e14341a18405012a0a5c1cf45f7833627c20eac19703a9173e0eb888a833f067c4c3459d857a1dda2bac711128d157e6278982899f1224267452b93a6261a259cc01131112ae20c8bd8872b20fc1ca449f80a6127a254c05312fa15d2215c13b0951109e14c84aa80ab015422743ff95e624320cacb8b156105560aa89830ba6065214fccb50bed06560ac8983032a0a7c4c185d102a90a7e331829e87af183c4328d3a85ff198c64a4155832a05541fe898882ab0554437898885f713bc0fa4235839e01ec0fb415582b2260c0ca8155046909ee09d8cd0846b262c55b83d70ec5055611a81cb094e05644c1819504f6333c6cb8b9d157a02f45f288931b7219e44c08bb108561a0c14f8a49136612942498be31852075c62586a105f62fe461b8bff113214840aa8c3b0f8d05565d38537186612cc5868cdb11462a1461188b1084e0aac6a3842b17c62e9c61984b304a619745f587c50a2e281c1ff8a070a2e10ac5f18ba7186612cc129865d17d626043e289c50176035406680d30b9e0c2c3f2884d0bee217c6128d19119a0bfc39884ef070607ec58a8a6d02aa0eec59f892900d10bfe6848d131a5a34fc58f854305fd0ffe1ff8d091a2e23342af8c2510be17dc42687e50a560c2a2afcd4704a61f141ff8d091a2634b469f8b1f0a860bfa213c2bd14f226221ffc3eb09de021c1ed81fb07fe29b211ac1591306065413d867913020a7c4d98b451886027c4bf80bb081a08d21fdc34f07d627da17cc0bb16221bfa14fc6810d06325213dc1951306056413d85d10ba6198c3408c9484f7065413d83fd131109ee0ca89831b2e056425383fb084e157c13d886f131109ee5ce8abd017a224c5f28b1716062ce45f18bf9113209ec5f58bf30bb6227c6a3876f0eda333c42287c51b7219e4185841f0fa6312c41a8bff187219740e487e50a42210c14f8537096617dc5868cc310be336c5b28c251146308c68c88b1119a16746678d2d1a2a14142fc86f70d0e1f3417c45f998962d146218819103627344bf459d9a7e2c7c2a182fe8abf29e44c4442793161d8c55b83d687f7260c33c898087af1acc20f42ff931236143578af31206367c64342f99616318213dc84515ba1fec2ad827a832b31bc0ac81951316255c360898884630aec21341958462260c2e88159032a194c4c4409780fe025a100c35b031d06560ac8201130608c42e8872b05f2322420c85cd039225fc204819485f319345dd42318462080467042d982be24920cac97f04c602740ca8b9a8117030c03cc08b00f10b2e4238b0e84db05840af82de84832aec2fb42398a0a086a118c98913060804186830305ea0f9c6848cb9173a2af405e889317ca16742158be317f2226458b8b0306162fd42ed889f11421f340ac823917d61f4c41a8c390a422b8c456862d1912124c2528d470f8a09045ff82310fca210c2598cc116ca308c68b88cd053e17dc4a08c251a2634b469f8b1f0a860b2c10087710f4e1e940ac8983061a0c0c17a83e71912129c1f8824103921d5c20f85a10dda14144038805139a09b45a242cb933636e432981970abd0a7e614884c84db1bec30842419896316211cc30d06060bd41f383f115ba16a438387fb16f209b4245898912920b2c5aa8238840309041f782af05ea0bfc100841905b1)) (q (ReplayFast.packedGroup 6 0x144e33c898286830d04289433d86820cf20f5c1eb0a750be620c82f89127066c4494c5f832e107a549ca93130d31464ab8c50816700840594c4f989e260262cc1cf18b12f666508980941321cc50449f591fe27d259cc4a117b12126424898a884b10944bf44478562111a56bc483167123c64788988942b28544c44a2585722892298c531130d2ace33c898286670ccc4c54a4b8faa317a505c7d715ad24ae4c588171496185a1abc92b131502de1ab80b6820b09ac08245258a4a25fa374c2c51415091637482448ed31f6c3b44935926a2aca44fc7d9113d31963ec8c6487830f046994d17810a0dea594cb29131519ae0cd81d91316255c3354d11803a00640de4d0f8046007c0de4d0d8eb22e62492c03d1249229e4c38283074626e242fc881131229e449b8683184e229c454885f168d296e3118a5a91cf23dc473411180860454088410b92fe098c0854d078b0a24e45f88acc89f7142c27d8b489a0b15dc5d64d0390ee1d9202bc31d00ae0c4a085c97f013a042a030c06100ca1b625f4c87717d133be4c48871127226125bdccef130d02be0578b7a96eb19bc4c14675871e19d2499c93316e924fe49f8943132d2e065c089869a0303ec18d4cd38a8e0c6a61ccc39131503960d3805101c90c6e18d89b30639171e47685c685530aa44c5436d850a0db466986ce988b09fc5b74b8189de07244c3808706f20df4064812716791aee4c186a317011ae66d68de51889085e35d86b9049101c60548071042d33fe142837899fb08940d6815c99f70a1458e43c19a6a29141e04cf9969215ca5adc51d08160f720f4c1e903c624045ad4cf78d4624e440b4cf585021ffa677c28106f12d2e1618b4a99db011c2b94b4b893a2d2a207c519081d2b1e4c384f307862b1a675c483038133a64c384ef069e0de2582cb0513052e9e2068ba6984b19c40d38047184901460d3805108a5339e4ec81a099cb1c1c2f685ef0ab616944bc4ba188320f6a549c08507030e9c1be431587d62e820f8c4a1009e0c5434e40a3952607c202ec0a300ba0e0205bc07d016d11b6202846c99c7151c11e8ce1810a1b62666cd2d11ae02e4481890f0a1219f43df8db11b3e2bcc58f8cc7875234fa65ac58509de205a656c0170022153428283928ecb23ac3b24c97930617345c04a098e7e2b3a288c10d14110a2613f8288867b144c64b43359a7a183a17bc28305ed088611282208167006403880b285e31444178423f844a089c11f8335067a0c1263ec08518fa1b62195c32b14d920964128304965f094c59740a1814231f20dfc3b7037d32964b0888a984705046114ca1835a05040d34c95828215da47dc98111f615da33dc1630cf6260247dc14111f532464c08163093a313a645c2530c722cf409c868a99130a0c5d5416b93021274027816a990f14144b849f5894e1134189831593ea0c52575c0a700da0e621bdc98715d60dea63ec98701522bac63e4c0d911a26045d88bb9171d28ce5f98aa9181a28ca63fc01f0032024c2bb839898fb02a4050837a98df14341cf4c6b880a2d9e14b8b66984f32944c4408f811e0b7a289cb03111a2ee42338bf50a26309c32f4c678f7e1e123fec8450ff9169e0d8803713f90fd64bf897907ea15a425b443d8b4e10f42f746858a661a12120cbff048112d619884b498b300342a4860980fe20e2082c09f0c1204120a5c2df0eb2052c10e47d182821f4255fc98b0d562afa628c50f013a1d82627c1b1008e19c241ac34f16b1197e581888d1772119c3e1865f106a2fac299865d17dd011600c801b003a01125aac9a317fa2d52626c191062d312e1fc89c885ff153c17f4c4792ce218a621c3bf070530f61b283d298770fbc24a88589873165c30b427d86b209f25fec32117f930de31688b2986b07244de4c33828e1ffa617c639044130ae37c89aa847b0c84193823c851b0a34190831e984b0504182432f8c720cbc5364c2382c624a40d54c1d892a0f52600c265082108f6121823c97fb0a2c18e416b84c605aa4cec87313392f9e3398bb089631c542584be5829e29322e3c98912f220bc61685c697c71014027809d04c61ffc0884be193161a8c49e82a8967b18e459e8304961325fc6088b0897b314345ec45258a6a289c2924bd9852e2da25e8c639025629b25e7c047062d2f2e12f8c34974f1ffc1ed4ba3892a0f6a57bc98b0fae2bda127c99514da093c0fd422d845a2a2a5c9c3050a8e011c18f42478a9e319a121c24704860c12110c14104411a6e0e6869a971f2924233458b92fe013c131858a8f571eac3d48a2e80eb073c03a4b3d81022cf25c5c1270c712de6095806887ff34546c280551a4e183c6a08b1f0a5e0ffa1fac8c3118a0fd2208c4fd08212dde029804f0c212d96281814d04292d862818b689557140c5554afb97e62bec64b44478906111a212c71b08492d7608181190629162e4bf841313a1150668f80551222183c2a0858a96ab1e2c5a7c047064e0c625a2c97f009e14140b8809d136a1ffa1e9c40d07a52cfe43b895a94ab0d7c502476991121da2154c61914aa185a152c2a9054a238a373cc1d0a4109163738b5d04892ce62458c8d11c5118623082de966b105c2af8b2c909313a44244a2f917e28bc45d499b95c6266a592c565094514ee0ed86410a752c46475876b11c527de43789f6961f) (ReplayFast.packedGroup 6 0x31e1418483018d09d613a8586969729244c042a7844e0e9c15347fd8a9e1ff2320c97f1696013c0b882910ffd01e62388078801f005c007801313161be4320485182b631745ed88508a83329c4b38540882309942084da39b46261a6d7c9871b460c1a5b6cb6d16f52b2e4c0804f09422b2a207c4a108d50fa6337898287cb230c1f243bf8e7e0b821ddc3bf07762d2212ac4f504aa0fa420748f1931224dc478447d8572147c23e4dab809e16fa099c43b026536a61298730943b021c39745f1943a17c2229cce708a5369e66787cd115d369600e828b1a6115464c5851f0aa210e4352c43b08ee1a92189c4a7120223fc22686710626260418b810d125134be09c8d2e9b470fdc6ae432d865a0caa235c40508d5367601b80e0964310b4536469d881a1a7248cc6b31231044e0898b209b332d2c161840d009e04343004d95807a120c1f782b90e490b0614882c10625322600e8c889b2726045d7869318013646519862e94131db45044d8f8c4a215c29a4d89880a2d52506c4df141a160a6c3c96508a1360e2c284ef160127062bb8cbb0a1e270268bc5771a2e0c12303c9891a6634d45228c3f15a6000c3034b6596ca14146c14411894a104210dc09500de086a6c1c34719752f965b2898093831e245d689c105320a2c5f28b9882030a440808bac99b71c0c38789968ceb1e945b543c18cea0f0234dc4370d3522b61f58c1c9147228c4568bdb19b5360644f82fe9927013c24e83128a9b0b7c2a68c92995b104c04e829119591f0e58187c288b704bc22d461d8b7a216c30e4d7f829a357a0f5c7070b5225240f540dd81ba043a6bdc1cb0dfd308628b851b132918ce1ad863287e7261c04183bd07e60dfa565c981029a2b2a3a1c9890e86231c5154c0b853228ba081c103024e0e7237aca8d0e5a1bd43d94c019772119a53bc3ef183928ae51589888aa3147c2a84839942e0c5203ec07d1071294e2458cfa917300840118d7a916f0c04177489186b629da3f5c51b18011bbe3f589888dd7262443988908c83262c28f89650aa10b7645c8a53116d0a764c48641053a1bbc3758aa7105d019e6058c2080530a5c2808067005102a616e8cb880df01bc0548398805310dc49d8029004e0c4a573cae71311086649b82188d9b0d7c1a386cc8b631be42d84d05868634126bec40517f935ee20284b89af32fac32e8c70827b04f40d44d778b5217d2303ca45158a32dc494803b160e05ec09d86069ab72ec44c08b9d1ab535d63ad8d5883870b0c0e14d738d56205a6b8c58517e20de26b7c41313e935b65538b70808301046b5c979145d35a65e48cba95cf04ec5738a511065359e4c4886f12f20cec3a18b8888470d0c1ad835f0846261a6b2c29112d533be2878505102d2d960a081ad136511861408460955715444c540e599de187c6ac4051829a01445558b6500de0392514c03b036205ea259c4b3145220ac24589309ab31c1c6ac469d85261a726afcd5f1301358e32588c910de22e26b0c9810292357e25084529a870a0417a4bcf828e26620cac58503290ece1d986910d1a25e45214b158a8e12845e78a028e67122c47687328fdb07ec0ff858504f511062528440816b04e43f640a1930e2c5404280a1016929a61908d428c5325fc4c48c2d10560a6c2f4871514d218a430a42ed891600f41764d5d930e021c2778b7a9a072e446814bef92fe189442a8614945720ac5158832907b20f432e8bee842b085410e806f125101c64c089b300e224a24f3c9e712fd0176275805c92bb0a0c17a481592ba1c8c47e881496e326244a48c2d16e21e5a691cd2313152cc62538b308af308942bc4d5b9492197a65ec4051979334e42289350cb61fea25cc2af19a503fe28784b8805303fc01482de86f7261c2bb837a9ab316941244bd392fe010c5e94d578b3e17aa6aac7e1139d354e6cb8ccc9aa324a42b94ced930206c467641c3880a070a6a7c40507b93536142882a9a97129c47f83189a9319bc4c14381930e020c1c04ca5994a05ea59ac14717350c2e59a830a9a8b120c0d6817c9a870a0c1794aaf8a1a2aba69ec98112c226ca69cc8cb171134de4bf885b084934c61a38577073d0bc62d482f09497220c52549b39302069c4d981a89a5f07243454d2390ee348a0a1c409173d03960728143060934a62c7895a9a4b0d1c30b4d23927224aa690c043021d00c616480308c070b0c3014b5986b62d62544cb430a762d0240fc35f0686207c4c34a378cfe129c51b8c4e94072a2418248d79b0a34b446b8cc71405347603689bc9a37261c1a18a92878b0f1410a4d198336065c20f4cc98c1e0ea469d42a7812a0a9a379c7710de532864988980928725fc282809d04c61d840838aeb060923ce28785011499209e422894311e61c3c4134c7583923322612c6a30e0e25da484c50d087d179648485e4978f014c2b681a493bb14744ee4bc58b3e09222f2c8610bc92f0e14c875717592e8601f85f294c317345e38ba093bb101c220402582fa0094338484f8a0a1e223f1c98b153e2c9a3b1c98b0b1e1d8a34ac16314c111b6161846c8abb157438685f4895b12b45e180bd157a2e744ee8bc4836b26040da8694892f261c1f3884e8697261c1a587e286df00fc24b436d86de0db2527ca4f18e92c2661289808d0b1a1432f453b8c4e2c22230c47108c1))) (q (q (ReplayFast.packedGroup 6 0x35663ff814298bf1f745f046d78dae1b445264c35813a141461a41498292357a592c26104261d9a4fdc6351ab103761098b2481b3036406e4565842619bc1b7c49f0aca0dba3cac2130be5100e4c5887118bd08463fc821113f60c145e98248823725fc049811b0806041a3c3c7870f292c96592836e9b9f0a5c20981f09b9b030401746c183921b0222cc4ef1079115e22b845908a537264a489889b57143c31b878a93db120c1f389ec876321c41d84d939b8224b24b9cbff0cba25ca6c8c7cd131d2bee32e8afa9aef301c6b8c65d16f934865f58d7093a325fc20489d09a3b1f1468f8d2694e7021c5394ce18aee0d0c1cf40a5814a34725e2c70717892fd60d8804700d121ce6608bf48ecf1c1c6bb46038a3e180a0d1c98910e61d9a04cc099034533661fc83e70db90d0665c8bff173a292414f8cd90682335e66187c097b736d41824b9985720fbc28f8c1c851b1284027840d051902460488b988f6321143d84b6782c6120c4ba447d890611f25afc50116cd2d6656f860910851c0e2e6870316bd27fe05f89fe95f312f42608560952b1014250846b033a2d524f0c7c71b262e724e9c22719c125be5d78af8900b263c402860997b6335a1a4c09b069218223e5c9870fba274a34ec74905bd10d600b8015142e1a7208ac97f022a34821c5c3c5073e05045ef435d813a272c4f08a9482ab05544c14359894e240405887ee82ab19bc1ad8343130e1f2c13184350396262c5f6835f13461acc1ae8359009e104c157823105be0ddc0a3838b12de089c25c8547083e1d4c18f85cf02a9277e1ad898b11020d0c4c383590ffe260c5f68b590a1e0dda21ac9890686261c1ad835f08691f2e4c18343130e0d6c0a682630a1a2fb404e83c48f8f1f2c23387c713be1f0a6c7c67913052de64948b790609114e22989809b0f1d2454c4d7d92fe03842e686270c25084610682110351316e19d897918b532fe5de81bd197d35c6662865d16f9345e4bf8b2b1a2d2ca62c78b289a2f2a5c3e44cf39492119a678c53912193376202801d051634125cfc405055e2e7a64aca49197d2f7664a83c4959325fc1318ac896130a4418d4a7d855e35f210cc6e9080a0d0c1f582df142e000407b810112c20e8c1d389830d060864176898310ee165c5568cef14fa2f9458484751976129c3378a9b0b4e1e045ee47f5836206b465e43b1926e370456a43ab92520eac1d88b488663261c4a487f4865f262c280836286570cac198863886570cac197482d95422aa2414c401105a20a419d4c1f8f8632fa5a5cbff0cba301c3734417882e119c3e389df135d2be66e58bb90f8e364c5ce89ae8a5714ac4c3469393ae0f2c5ce8693169514ae3a3894915f214aa5fcc1bb1659223e44b888e960b1f4c550889915522c125b2cb6513010ece34783b28097372c025480599e6201240cccf31031210e6798842961b33c440c48a3961a228a5fbcb0d19b92b8e57188a297eb2b8c66e4521983e1482256c4ad17ed2c0e2568bf8801712b400540bd817a2fda550c0bd17f11f4e05e800a8a7f14fc3e947e58a7e1f924ebc53f17e91f2e58187ca911b2c0c4464417882e1f2a293caa1130101e63ff80788a2b078c28a8526907b345c4c34461802a1182028c05113010d061a0883c8293275c2358149142d35966c3898a8d4b11d435248918a0a2242342c3410d0928662828a189663220c59849d992022762629cc53130d33de6c7897e82cf36ac4c0413382ce04ca3f5c4a50fd50bb647582ec98bf33dc4c54c0d926e35c2576c88115a925164a28aec903f0d6c40f4be997d2262a55fcabf1315025e06180968caf19bc4c146138cae25fa07ec26b013e03f43094a0d941a262a5e7c1c5179d292e3b68a4a9567066c62f499d8faa2672393c66f15660c2e5d884ad18e6359461484550c5e1c9c1858c0c938710244e14c69855e11aa447c899111d2c163178454911f364422a472797f22aa2332c665173a2af405e888f0e4e30a42d5488f9b9230a42d547278cca2e7455e80bd1aca31a420b8b2d18e61c9c005889917ee2c145f54665911e12b45d886651305226e5ff865d1135223e005888f17ee226461485aa9b97105c4464111881227c405d809d04c60442606cbf917ea176a447cbeb130630a42d58d651b92223c20b8b2d0e362c12447c88f1819019e5ff865d00cd37265ff800b0cba226a6e3c0bd1acb002c5fc8898957f220455f4345868a35926e2c98303771c6c58241b985d232e20c5c18b037206ec3e74aaf945a2aba6e1c87119dd28662878a18954325fc20487b70086057c0b08aa095d725fc0498aeb020d37063ee87db083e260a683c15f028e06a266cc15b10a20cdc687829e8a6723fc53c42418a66090204bc351012d31660098c5896631dc456749d9889a129c4c081a113b22cc2566c2af19b1110604384ef0dc5106e5f88d0716da0b7a134c26908361102371c1cd1599090637182409b7f133426a83d49b3b1a041704555965e094c09c83050aaa36726dec087159913f627e8b4894bb0d6c28f8a5c8e432a3439687210f6536960118da49b77240c2a04db7883217340b88679130105c64bf804f02e136d64c38343114d339e443888115553176341898295972604250814d1596098c0278ce698a7252462946df850a1d1c36f44e3880a138a2c3cd1f089d) (ReplayFast.packedGroup 6 0x1c8c2b480dd01b20eac49482af11fe1c1c2d4810502120f243928ad70ee2091c5d68103021a0bd2087c2af190a043c0d88c74821f02b451385fd06b60abc0848053190a09ac34789890e361c1c3378165073e16a4082886f0ff21c543918573035205f4253814f028e122c2ba810f003231d2087c4b9060a0a641488003117612544bc85e9107e2632084c3db18920fbc3fd40dd80a606a40be814f11fe21bc2458ad70aea1e6c3d188bb01ba25e2082c03d174103761ca85e881b300640108c74815b26240f6868f04d6014c4bf8409015a262c5f48d2306be0364370898713a21bf40b284b281b325fc204805303da26240568d2304d62fa41af898b10ee24e440b850f15d61ddc3478c51013a28fc56483990dfa03141e483d10ba6261c494816503521fe40a38bdf1a860b7a056c97f081226240f6868f04d6014c1ad851f0a361a040b280d9015a0ff406e859f0ebe2e442538ced016215cc08283c902120e2a082c9870aee02241be8a6709d62d7408d40dd80a609ac347898906b6059406c81ed0a3e02b41fe80dd01b61c7438981f3095215fc3dc875d029221bc37e8707049204140d680b10352129c0a7875f03ae07ac52188bd12b21b4c08c410584d625fc20486fd0e0e05941fe80dd0492047438e814910de04541fc83c9078e251408781050c62048c1ac8a2f060a1d7c00281d713d62034213411584d625fc20486fd0e0e0ff406e8249023a08440d882af02290846135897f08121bf4383816507fa0374124811d055e045400e82108237046c18241eb918623143188955128904661a589ea822b261c1828577051626e408c831a81bb261c4bf840901760abc2c440db86b625fc20483d9013a2b2428287f9057d02b606c8d0b130e07b4614868f17622cb46e58bb919e62c0c3378a49173a26bc1e585db0c5e0594185868103e6147c6dc835b00a609ac4bf84090eee26246a38cb904620f9c571862d03d6036c58b80ad011216942cf841f1b0a000416f813d01ba261c22b85010c8a06c4698809316e503766cb80dd10de261c47f87531ad6000c277837a81bb0374546872d16e5037635787cd17622cb46e58bb919e62c0c52489af0796176c3178cb9199e2e544c7833d18f2344c6668de712721c2c2e440ad80a609ac347835b0cde059406c80db03d6261c1f3897f046203744c4886f0d0207cc37e81ed0a3e10243bb87070be617ac130811d059e128c2bd857f0afa148c3dc877b092e0b4447488a7125219142b981a9029e02b443788ff11c61e8c3b8872b1ad6166c4588917069502b625388e30b3a000415082a509de0b7c18388f315aa02b42c140db930e0f9c4bf84090eee02ec08a8589021e042454c80db027a2dca0f5c66f02ca1bf44c481ed04d61c1c02983d90002107c2cf828681b319bc0b2868103e61bf40f6851f00a609ac4c4868f0e0e16a4143844513121c1c0f686fd0cde05942d4894900a609ac34785170a3607cc14381eb0e3a1c4c437851f06b625fc20488ff07fa271406e82c711fe25fc204877701b202ec01e83db057a2a64437866f11c6122c16c42c795ba17cc41f884704c2047431887e9145e27dc16387a3067623e447187f1132e257c20044458a7636041ad897f0812274422282488a771a3c254857d0ef6014c13581490e3a1c4c43785a912fe102438380dd0caa0abc56e85f3190a20fc423811d0c6224a42b981a9094e053c5178a4f11c60a842ce438b94f2129c67680b114fa0c12143c51f06b625fc204868f04d6014c1ec89d1013a28fc56485050ff20f241e882bf07fa03742f9853b04fe0a1c1c582f4938b1a0444f89438a9e1d42418cc6505fd1fa622b86450a020eac1ce46e192fe10241358a0b108a274451f89c50dfa1a040b283cf0ff611146af46c3898a303a1cfc14d0942114a15fc291057e0e7c5ef831a8b9325fc2048343013a28fc6e18af1136a30cc69e44b391d624e4547897f013a2b243fc8dc3073227ec2bb80031acd11164bf809d0ff22f4c4a1414992fe10243bb8149086a09b21ecc97f081209343ff8a3e83db07b44c38b3a83db0f6430289890b920f644c4894910de18142fe8a270e2a1c8c2d4870706b611142e181ed0d0212cc1ad8c30896717bc2708ba1107e211c0f785e909661d043f485a305c117264c58be90b921f6c20f4629942e2812222c3d91312252443786050c1617f451387150c1a1c8c2d487070b92364c4a58681088a17bc270883f108e07bc5538ae50c5111161ad8c3087b30f644228445164a25fc204826b00a6274456489fb18d903466e080d0888b25fc204826b00a6106451f43d98d1e014c135897f0b521c1c22285d313160d6c1ec89890dc21c4c38e81eb1062098436180dd15ba0fe44e482ae90632524437897f088a1c1c3fd84e1107e211c06e85e90c8623b441746e193122524437805304d625fc22285d313160f641ad84090eee16a43478707049a2b2454c89c907f22c942f78add0c6a171c06e46c3929221bc32188ed0d861b8462d45d392fe1024347826b0e0e014c49e88811b26274451f8ac913be315c62880dd02ca13843fc853a823b25fc049811d020d03760f780dc888b10642e985d1098620c4222480597ee20122fac59f0be91d9e42287669ba330a46b84d5f93162a7c5f043d992fe03641ec413d835a04f22e0c3430b81)) (q (ReplayFast.packedGroup 6 0x141438382bf022a1a0428f8db90a36145c5038055130e16a468486ff1af61a8c0f986890cde107c6f38663042600040b2818b00020abc4c385a90a9e26244a487410ca60cc466c8801100e15641ac82610c29062e68f82a5054634cc69a8a4514e2062c1db8671092625b40388be5028e0c142a38c3b00762fd431385f28697098c1ec4237846e26f21a0c4190b9a05c2151c7cd199e30a46a38cb90d1219bc5d88b9d18e60c2c5248abd105a22bc317862d172a22cc4c78d2b1a7e2c7c2a18cf10c1e34ec6938d1318f207be08289af0f862cac32a8b16820b2ffc0824115857e04542618710822b130c5ff80551a12261c6a38cb91b2e0afc383837b03de045402a898713121bcc20f41ef9a3e0d6c2828ce7071625fc5958a971b961f4c0f7856b0ada15a45d88bb919e62a844168899109a0a8c38386a30dfd0a8e6f384df131236142c286af18521bfc3178b8715c600043a0862d1492194c47086ad173a22cc4d780b90796240c6038d71023634ac69f8b1f15e628046cf8db91b62003c3c28b990f6a2c5c6d68341193507be38382bf06f6339c282835b00aa261c2d482af080a0aac1ee80d907f2198437f8add0d4607bc26f8b87131216143a089790696336410982a30d1a1a4445d438b8a0a0d6c1bd8633166a1bfc10080fb09b10a3e3ab88ff117e0a3c23f434994920f2a08ac35b055e01544c38707057e16a408a897f069216d44c4886f0766252420282ab07ba03641fc834b15ba0dbe0f78212869310542ff83dd0ac22e5a08ac2af00aa261c38382bf0b52272408a83f903de1bfc34f8b871b92153c36e87411311015602a85d10d420afc38386fe80ab01541a48055057e16042af841912fe07b21a4c98b14ea2c0216ec0070bd101560298055083217344bf82631479015615f870707160afc383805300aa23fc1bd83950a3e145c28d81f30d121a0420f86630e5600043a988e315ae05944c488f911d20b7412682310ffe0d2416f42dd92fe286c16e897f11fe20542da83f5117e253c40d836e872b1c1c15f834f0dfe1a8c4d4438b93161a8c37f42dd855e101416e437b83961bfa1b7ca650c2501561a78bff07ce351c65c8d97057e1c1c66782af0f9a30a437f86a31bce2e7c1d48b850a0a36e4344866f083e2ec45ce830b18e600045248165157a22bc5508aa90c5e2e5456f835912fe2cac54b89af0796301c6b88c79161a233402a89891b0a1abc6668d131a1625244ce88d50d7a1baa02aca49173a2ffc68f87f51a56244458f854319e2183c2c3805512ce0a7c58b803d01ae05ec4c48b070916252409d86ea86b309345d3434b931221bc2e342dd8a0a2f245b287f504be19c418784930f59084e109836e85b3154c61a42d598460c12168c14708a50b3e1e58b4a858f301c6b842bf8df602b2152c97f166a2d1210ac2df04da051c10a81a885431a043b1428782b6206213aca2b0b0a33fa123c49507f5084643788eb0e0e17b45e28ce503de28ac34083be83db103456641bf856a25aa0a4c355174d045655b81148247258c2f48755117e0b740a789d8823b29646c8411b9982201208acc4b0bd5043e3ea8b30820b0f2c6bb40df8796331206cc2610f2902b6347805303da262405685fd01b2059406f8987021e26240f680ad01b2059406f868f04d6014c3fc85fd144e147c28d886f130e0d0c1f382af020a129c0868d4a821f348c201850f144e09ac087886f094e11bc082410f8ae61fd2086c57300bb0b54191805c820b1c1c53c875f0f0e1e0c2fa40df815a289c06c85fd0ece00fc0f785a9108a15744c48707049207b4347826b00a604141ad886f0ff2252450c8747108a16a447585170a361a04418840501ba1fd40d880df18a5041643786810fc5037e0df884e81bb27f406f80d7055e0f6a06cc165131202b451385fd01b2262c5f4835f04d6181406e898710ee24e46778d230d1e1c1c02987f9021a1a3c056871b00a607b44c48a2701b2262c30280dd130e195c5ff8a490c1a2cac5d88dcb177233cc5ce89af0796301c43b893919de348c68f8de500162c0c44c882d197221346a38569020a1fd2086c405055e2e7c3fa8cbb064e35a451b803b00d2317456b8681019a159413a85f2820b23fc13586af130e0ea468588770c8a15cc0d48d9708de053c6dc89bf0de21b9c571862d1166374466088051a5634fc58f85431206319c6d88d9f1b0a2bca06ec98b17d21e643ed841e81b302b438d826b01b204144c383e706b603744538928820b1a3c5d8800b015a18345958dcb177233cc58188990e3620b465c884d03da30a43178ae30e0e19bc5ce89af17fe29241e58c071ba233045fb8b5901b2342c4028987075223344c486af04d6014c0b2868103e6147c6dc85fd152e289c6a386450ae606a46cb814f028e0454253886f0cde05942b4810d094e1c1c082810f057a2b5c0be410f8e0e041425387a70606043a08acc79173e344c6968cc7163e150c481811b0b3e107c6c28001199a12546f38b1712721c2c08a411b855e147c6dc8d85199a379c2668565068a12542f9411992721c2a08ac29f0a81043e56b81c0821b16942cf89791426107a06ec019004231d206cc0ad0e3609ac0298405021e014c135868f131202b438d835b03da145c28d870703e61a043378165080a0e7c51385fd0b520414282860b0e2a) (ReplayFast.packedGroup 6 0x51c61d8281153504d620284a1052e070a06dc03d02ca1a0c33c866f0d020344351893d153e28644408d5f1b6e0d4c20287f5055e2c6426684d3068a30ec0a38993136604d41358cbd04ba0562068c1d3130e16a405680db0b9a1c1c351893d1102364c3408683153e034466985310efa239a068c98701a202b406d85cd184a074c34086831abe0abc35181650cf22f941cc8405127a22046c9894b12a628644c4839f0ff620fc1fc884707ba1c0c2698aa70bd2086c515854703dd08562a38bf5060907be14282f483a71a8c05680db02ca1734612867917ca261c1cc80d1127a286434086831abe1ba42028ab103a602fc10d84b905160a4418280470429074e202896503a20a440e984b8822b0a2c45c40db930e03444bf8171009e098c20c86bb0d021a0c0b280db1abd02b63518881015a33bc49c8988815b096c1ca86a302ca19e420281150b9a30945f281ef015a1fd465e89b3008e313c0a7814d06120c0c04f809d19ee0b4438189350ed622044d885cd0bca23fc2ec89970bc222f453f88d10eb62f12168ccbd068610146b4803b09162fd433a86270a49096e33783950b9a309433c86a302ca220408a82d1077602b412d8cef1272262212dcbe50686101465e8047189e00dc18484a509260c0c187809f013a2fd45d6862702521074292825b17f619d21ddc3eb06861fd40d881ad01fe0e041594395822a2204351897f02e2013c131809d08321aec0b2830919de24e44c4430994f61fd41878572822b261c4c487070d460eec0b282d10b9a25dc33c8881127a33bc1ca8773073210140688681022a357c04f81c907261d8410d8311061e3542168c98907760abc35185cd0e0e25dc1cc8881127a33bc168809f022b1a043418a9f061226ec08a42d187de10144da839306220c3c33c82d117450eee3518881127a33bc068897f009e02744da86810d06041c6af43b786b60d7c49043b38a1a0a5c0aa8970873f262430f86210c4a188c4bc8d6c87330d6c1af8be0872b17345b588e9110223e449c87070d4616a46c9865b0bde20fc38185e087170e2c62f841e871725fc204809d04c62204351893d19de03441ad876118e90dee30f85ad0a490d4e1a98d2486b3105425b434b97f627f208ac681183102b63518115015a1c1c2e686fe8567337418241d3812a0acc2a681d313790d064c3803d19490c364278a9d07550c2654f85a285f3128463441598362313c514815909160a1451a411592fe102402986a3015a1c1c6018114845730541158c1285e3006400d878e85bb263c2b1811a8593262c3518d22854b0eec44542a3930e07342a48dae84f3261c68583a91769020e4c38b4909d624a404183c306f9099e47b88e507c908de14082ec83e72b5c45b408d892a023205bc499085e02da0f2c7a70f5e238a0dac349180d043e34c82f8816f058c23e40a58c56185202acd87183900c60d9896c801f003c02985cd083202da007c2bf0e0e07cc08782bf0e0e003c4c586a30dfd003e0f981b500aa02944228b250b520afc383805306f614141ad8ce7006208dc2b586ff0d462e1c26c800f09be000439e8477131231b42c28551115a2e2462981e50c3e09e430940318e0e21142d48031131a31b2018c16306b61c1c4bf80b70062030c37c84d90dfd08de4e1897e83e701540da83fd131106d615f870704ce043c05282a3057e1c1c02a866f02ca02944778845164a16a4029837b0dfe1c4434081f30d121a8424f866305fe2e442bd82a511ce1a5c4c48c6d129229e40f2861f19a2129c47e81b50d6a08dc00387f118a50a8e4c58c5f17c21f6c20f410f8a3e043c37f4267814a099c15f80a500aa1c1c282837b06b6339c37f86a309be161435e8cd084cf262c4408b2703e61a0454f42618d021f8a117c22f04e1029602980a50b9a106405b421185721702052c0a513161a8c15f87070dfd07be184830d0387313c682418b998a35c205bc97f08120452052c341016e147c1308987068e13644438055016e070c35181cb0d32141450689890b0a014c4758743031602943ad856f042102de13086990a0a1a8434f8987068e015415f805317222624475886f14f21a240b28743094e23f420f867100021cfc3fa8a2b159e23244048811020e1d6c0f78615049a02da083c34b12fd0296282897f0b16027420982630fa2041c6d289fb014a2b646b3426184c210642e6817084c30afc38386fe846f14143fa8670842f214468940b7816e20e2018c2c900620124062803f0b1a17aa109cbb919e507be38382490d7e21bc475874303161d6c3838d750422085c12489851096210451d86b704ce0b720c5c1db03ca2612087c6a31315015602a898703160afc383810f0d42174437f418b93161a8c440893d18be185c3ed841e821f0afc029810f0b02157c20c897f081204564bf8263147d043e3408053021e173455a897f00020d2a087c1150d02062c39588ff03e6107c3318ad700aa342438382bf0d1219bc1858cb918522e7455e8c73105a18bc571862d02ca29245d886ff0d46379c0f98d7b0d02147c6dc851b0a2e261c6a38d9700a60abc0f785050a9e043c14288a105e219c4191832112522d2404a823683df347c15285691312361435789490e82194c35688b30172240c6338db11b3e2bcc58f8d3f1a5607bc08d418b8682014c1578405190a))))) (q (q (q (ReplayFast.packedGroup 6 0x16a438380ff02b21da41c5416b8b9a262449c88710d4621143a388271b261fec478865882bb0d0c2028c9117ca32ea0acc97f0c8219e40b5412f815a262c28f835b02b21c1c097897f0b9a16a4056898910de0ae44c5851f06b610141ee83f90cc21fec42e897911b22dc20acc9a9130d04d64c48949185a25e44bd412f815a262c0e4855082231d143c94059893a25fc027841304c602c42df8ac900b232ea056c66f0159042611685468207254455340ad9b1e05946c28d470206261c1d48d1f1a1604240888727197230a45ce8abd18e62a845248bb1015a262c32a8b2b135e0f2c2ed862f15c618b445980b90dd22624357858b1bce36e40978d971206319c6d88d9f15e62c7c69f8d2b023606ec082412f880a0a5c09a835512ca042c484411193120ff466786af1b0a31cc0848c29015a262c0818987068e0ea46858505173a2af46f38db91a3e04bc4168b050c5e369c31688b31a8e101437480b9022204746958d3f163e2bcc4838c671b62367c6cb8297033224ec199411198e62ec45248b9d039204144d78111165504be08481bb0b15042633c8c29173a2af458b87c7021206ec416862f160a2ffc54b80ad1316040c4c383470752342c5248de71b72347c5d887c3020a228c31688b302b2040c4c383a91a3e342c6148b9d157a2c5c3e38109037620b43178b0514922ec43e18105114618b44598bff152e02b46f38db91a8e26246c286af07fa02e46678a591b2234ac69f8b1f15e62434483860f18ce113c6d8812f194d056665c87cd023633046958d3f1a8e2c7c4c485430d5e361468f8b1f15e62434483860f18ce113c6d8815b1b3e1f046cb829f17062caa097c25d1b3d04260818987015a262c1a3897f082627e44b08171083232b4131804f168a041c0a3815f0e221c640d44103815a262c202835b020614140f781bb039201ba081c0ad1316096c08189890d5e36143938cb918522e7455e86551656105c5508a4906b62ac420c81ef055e363c5d889af0796176c3178ae3017e0fbc01e86e9080a07443f585050e0e06ec06b810519822fdc5ac8109015a262c202835b055e07443f58d470a0a2e746f38db9070a051c0af821b05a226b447f897715ae1a843954109892a15341488bad075605944c4894910de26b4583834b091604ec14287450f2e0bd40c488c90a8e003c3ad80fd17c9040e33c816504b636146a38c29173a2af458b87c703de06ec416862f14922ec43e1810519722c145718cc117ee2d640e180b917fe26244a486af10de2a5c2e68707015a262c3e68de71b7204bc08488ff020605040d68be512ee1a7c350868305c21cac3a088e30e66077c0f386bd02ba232c0d14103976210141ad82af03a21f343f58d470a0a292410c82b316560a7c3e0815b02b22c7c579890718ce36c46cf8d9709420a5c33881991726013408181888567013c64381d3861e19c20accd1f03a504265ce8abd0f8e20b43178a490f86041465c8b0515c633045fb8b5903862ffc0f78a970b9a0abc056898b06b610146a38de71b72347c63c81591a560ffc4b3829f165632b43ff8be30c4e04220e8c3ed0a2e0f72097cd47157a1f1c416862f14922ec43e18105160a2b8c6608bf716b2070c05c8bff06b610142828d1f03a22cd4595829f0f82056c0ac8d2b12222c7c579890718ce36c46cf8d9709420a5c21b810b1672313c097425b84b602b44c5835b080a14140f781bb039201ba12dc16503de17343838989129221bc3a38c630cf223ac15982530d7a169c4bb825a85a32f9410c89b2856707bc2e688450e0e26342d489e518d909766cb829f07662caa12dc3fd015a262c1ad84050a0a2f941828789051604b4157831a843306c410c421b957a20b43178ccf19722e545d885051492347c0a381d1166a2cac4d7810518f233040e18159017234ac4888b1f15e6241c6338db11b3e365c2508297086e042c627845a80df025403789bc84330eac3c441ef815a262c282897f02e2013c1318cad08320ecc5a2863307b2051c14c87111312276436b41d39222056469541c39a3e233c4598d2b0752342408d4159961a182440c413f968618ec5a0413d82be04f2068c98707ce0d6c3a48d5d14e613bc13680d0821710dc09f40d185ca034207fc97f08120274131810b17a6106412440e592ea31d204cc0c30131036e1f786da81a3094c1a040ad82ca02b406e80d10686101433c8be516ca32ec2878403131102b6202801b008e037400e8a890362034406d8b17111a1f4c3838a49015a1a8c6dc866f0cf228dc5ce8c73176204d40d487c31542051c1e588990bb603fc0ac89890b9a000c47580e482b3011c202897f02e22b243bb87ff00b6285c58440ff9a8e365c178801b003210141d48a49199e347c65c8b9f00760c9c25c884d083230a45fa8299115e1bfc31780f1131236145ca833d0d5e1b5c56f8c7917fe22cc586829f017234ac6dd40dd84c62d4461240db81a2162c33c86a30e0e05942e6897717ca22041f58343080a1a0434180ff131203441a186a30e0e162c0b2866f0cf217344bb80db080a0fac0d880470352051c01b8a37110224e447582af0ebe03741ed8ba306e20a1406b821904f903fe5b28cbd05661f8c07f838081b703442c586790d461c1c0b285cd12ee2f9444083eb0686036c1578989077624e46e189b3197a) (q (ReplayFast.packedGroup 6 0x21840f541a38a96068a162c4a1009a0b1423543f59462249c0b28b0687e72c5c44687c705ee2f9c5ce43e5847a1b621eec5051b110f66249894087031734341841f0b2e0e02150c68305410e4614c839113990f4620681a28793144c4c043c7817a0a921e1c2570e1a05fa1dfc5bb04a90eee0908a6c876f0ce44b343b3837a0d721d5c38b13690d7658b897f16560d721cfcb171a2d08ae5f58a45158a08ac65f4399930619e44c043958cba1b9a1c5c50f0a0a1dd2048c14f01210e062d08d5486f708fc17a43738e5a090218acdb106290d7654b852c858f3634163418b9ae2062c537812486a71abc15f4349880e306a1a2c2b908e50d0644689e0865b285c20283da865736c46c58d9b062b0afc35c430d864e2eda184c2690a1106ce0d881ad036606bc18640078e2e001a052c8c511860fd42d980a4846736e43df410984660422180cdb10f69069625081a485ef292460042d984ba1422168cd270f9a32aa025ca4900950ade6c582b6859314e448342c78a72368215fcaf3120d0ade5798da0856734b46a042ad9a56233a153cd2b1a810a963e988988017002c44c428d912e226213acde5121d09a66f2867c84c3379c487425f9bce221212ecde70cf909560448598824721e4091405189420142128c585126e106a0b8c171130108be15b89ec842b2ca44c540a1802627fa039c01708c101ae0358073014102b628580ac83df07bc4c141f39a0e26020f5c71d166d079e539898683871ec44c341bf865a0caa0ddc02319b906a6157828c833310e43524195869a06fa0aec6c1131504ce3818982825f19e44c1412581aa14fa08cc48104a9043e0e6813281af0ab41a240d58f8e275a007c00f131103460d7825104be049411740838e3617340cc400f81aa235402c81e70592020c50580d10caa25fc33c8d851a8e1f343938cb918522cac6e58a4917622ee42338aa103762aa43178ae302ba333c5ca8adf001e34244c78c6507de379c43786af1b720e6428288590cde2e744d7810518f215146cb84a1052e26dc5b4841f11961d04515400f81a20164164865512fe19e40dd808314160354157803d07de29a406b80cd0386003c46a897f0376173402c894910de0b2461681c9054e08541c78a231345035e13a808281ab016404182c90caa25fc632899d083d034602c82c90106292c295825d12fe319420f408381060af402c81e70592261c1a78d0b0d5e29246dc8d47062a30a44bf8b2b0cf204642af8dcb1762379c5dc846715422aa4582862f01a2043c65c8ae31b0a18b43378b9d135e041408d81950106235434186810cde05944c383eb057a034406a810f14d2035c06680d300b20b241a7831512fe19e42e6870710de1e9c3d287710e560dec5c385b912ee14945f28621042a25e451581a9050a04ec17a837907e62c1c180812f09d5065663c8d13199a365c4db8332825f146c1ee410f81060af402c82c9130e0d3c18a897f0b9a20541f5870710de23ac097876f0eda2e1c20f87030dfe16e415f8a73050a28ac0f585e910aa14d2068c083057a01641648987069e0fac20283da810701640f38261017604646858c290cde2e7455e867918e62a84383810f155218bc3938a4917622cac4d78105114618b44c383eb05920d3c6c2867f01ae0abc01e86e91b72351c041866f00b2034416440839972046c0ca82af007a261c1a783eb11fe07cc56b83dd03a20bbc0bd851b0105065663c8d1304d2145c28d83cd032a122c177817b01070c8c041426180b20b244c3834f07d6216208ccc5d0d0204620e1c0bf07de1ba425089b70a060d5413081c312ca145c28d825f09ba139c1b98c7684eb0e64558404b8096119a0e1c03d06aa09b40e141959a8e21bc35782c91b72238c34086830232379c0ca8d5284d3379c13088d6832b0abc1a783eb06aa26dc28188ab12ca2e8c0ca858283e723fc0f94261869e0d544db8d648107020c4c3425d869e0abc18a41198d46046212dc8210eb508b602d8d8705dd086e31688cc8107020c27582a483df2fe44d741e780b2297416441df86420bda028cd7f00a201344b241c387ee0d54534896500a106a613a882e80131c7400441a3855e2e320ccc5690c4218720c4c3e712b905c62508165189d057663286f3083d056628d84ff04d104be425894481bb0edc4c340ad84ca277202cc989025e24e43518dc301ba261c4388059007a02b4241816302b20eec382897716fe057206ec0ad00b2297406e416b8016226a0acc41909c504be097898b00b202b42c8835b018202fc37c89aa825f262c28f80ac81cb098c1ae40dd91be1a0c1304059815a0ae409786a30e0e01644c3834307ce298440586ff04d6261c4c489390d46370c056816302b9016602c812f0d461c1c06e85cd0e021bfc351893d131221c46c9894b0e4602b415c84831312173446c839f0aea1b0c3fd8285107e17a451540dd825e24f42d486a30e0e25fc4c4887107620374334866d0c860b643f140dd825e26241d880dd12fe10241cc86a3127a21c46c98c5101ca317c5f087db083d0396056848302c6039202cc12f0d461c1c05680590b9a19ec3808c970dfe09ac0b58987131224e46e180ad02b903fe4468bb9171e1f241a482c680b302b415c812f0d461c1c07f898706860f9c530816310162624438893919de016207fc12f015a) (ReplayFast.packedGroup 6 0x4d633c898081b3260c34180d88223261c1398a47130e26244a4886f102a16a438387fb10ba271c52d81110eb6189409a8979053a22745534273931221bc40a89870b521c1c3fd885d138e296c3768625026a208c55341d5809e1034157824d17c6041c3ff862718921fea06cc9830d0209cc5038983130e26244a480d91a8e03ec2a78821053e07544c48981130e252415785a900021d0466c824d174d075655a82e101f626242958cb918522c5c4468bb105ee2c14416862f15c626044c3886f0d5e36143e6898314161f146848c650d4207545ba8b2d173a2b2c52487c31b2e041408d821b0172240c130850904ba15345e08b1f114a32ac40d8a5719ae333c133828f0f650a7e33c898284e7260c340898701f6260c2a782731312261c4a485a90e8233640f44273956a0b8407d8989130e153c4a489830b521a840ea81e9100e1fda133cbff173a292414f40ff97fe03fa0f4c35b0afd03664c180fb0d02261c4c4894912fe319433185cd102a16a4383854f05c220840f48741108e194c198875b0ab217cc06c826f04e609dc13384b088971a0422582e08a771a044ce82e083d3261c2d4844b1b3904464c389490221063e480886f0c9207a413b40fb9306016433c8980815f027407d80af031d0d4e5a18b410c6a04fc47f886f13ee35ac5eb86f50532143c394421d893e32ac58f8d2717822ae411941098a8e0504084821c846726246c286af04650b1e16389891b0a1abc1a9853a8b13056c69343099312361435782bf056e0c222aec55d131114ee2a685450a75161e66b821688c70adc231452d8a5a2d8c29c40498d5e262c2a0898f0a6a284458f8543120609d428482690a9a268455c8d271956335c6588cb9199e23ac0244583931236143578bc1057e0c221d9cab9066a291456283b310c50c2613a854d0611160639587088aff0abc6a7448f9572335c10b8d26863b123c192831c8afb2c7c2398bc1046729046d6890b046615f22b1c15b0ac6144a29fc287195615ec23082d889a318e411f8bd4826721dc2688133132d05164c08929094219c46278053028901464c08165130212840e48051189e09ac4d28cca836b012c0da453b8a7636b429f85088afb14fc29d85088af70ea410d455788c2155a2bac6f308b50b6605c8b1f05b115b658f84730ab915965e0854c8abf128420282af052e0c74162823d00c224ea2adc9811762156a2aec9a112160984284825d0d5e15322adca490671155e57a854c8aa7349c1598b1f0baa0b665e082bf04be153416c439b9782242c130850904ba153411988d307362902231c54d04b9090634282411986118a1a0c6791305028600680a085ef223417b8340842725bc6e58212846736cc119425f9b62097a2a6cdb1046515166c5886a8a83330c5fb453f9b7232ca130cdb904c109d66dc82748a7736e443642ad95be0ab229cc843055914d631682ac8a672b7c459453195be2332296c8431199035606a85da87970f2c2ed452390a22062289c8511a29056e0ad8d14843306b410c40a5814a25fa03fc07f130d125e20f898280a301444c0405587de0152227c44f092d142e3458ae88a0719bc4c14407880e262a1fdc3fb12fd04f609e8980889f012c349400992fe173469b856b00121c6c35585bd10b621dc33b86810bba113c6aa872b11f10cbe4c1889f065d13e62068c8e89a324bc4a6892c877f134425e86ab086a0efc5bd40998462026416f44eb8f221e342f544e78d062712197c41f130501ce1978073060d112e4c38949181110be2178446886b370443b893712b507c62a78ab51549052e0c48304808b10340a68231086a07c4022844b133d01160228231035210d431c814a89c71bcc1c04145828a0c12016c0970059137e1f385f917b5071e6da883c80ff01fc0e3837886af262c3ef887d06ad10c624184310d2913765f58981162e22345d882f717e60e7c24b44d9855e0a5c20285f900ae280a025c04b0681130e14b8405121106964c08409052e128402782af172605940d244b796ce0c12259c64b12c6232447f886f14bd12064c08bb1090112a649c86810e15128e202829119c1127e68f83a91421126e14c831a89332c5c4bf8b2b152e1f9220bcbb1082e260224bca491a4112065248c1e84f3347c13c437393160dcc407447f93161a043418871126e1da454f8c3888af050422b447d9316255c43889370fae0d5a1b9ca510c31083e596897f1a220dca106c20d041e0e4a23bc7df14110ffe1ff897e8843347c1d4842087f31dac299437793121d1c4a488450b5223ac4378a4b0e861bbc50a863d0b96156c2ab87fd13c5054e27384f9141901263b58b6a807f285c124859f05c2000416f8ba700920fe401f85f080df1014282806f195a013c3e88377186a2f8c5d381530fde124c536445b88b6260a189c40d062511ce4328cc888cf19e44c144618752229222dc89f083d115e09c8cfc86f31b641be8b8b06f1113e4bf871b0b9a34a44998c5482ff058c234817e888b21bc47f8a84884f23245ab41c3930e37040e1418b973a03545f5818b1ab5107600c841c80bf1b6402f89bc883b00844c889d50e9501e61188078883719bc4c14417873e3252056c49b01590a2614482de880f1acc3f0880e88072fac5ff865d192a2ef21fdc5cd07f50ffe31088f487f71c6c43d41eb91fe))) (q (q (ReplayFast.packedGroup 6 0x12c4f986e7023a0f1c29b8da714b214b433c8bb11a8e1abc5ce885310ca0acc58f85430242347c09f80fb04ca00fc2678d4700de26244c183fd055e07244c38747108a34243578d1f022a10141ad886303660cd408581c31b8224dc3e5808902b207a425e86d90c7228dc3af413f827e218c25383350ebe042c2d081c282431a0c3578a4b0f8a3354090415985ce0b8c16d82e9077231340be414182b2133c0f7413f855e07241ee40b1828215e41e281cb1b8501be0378cb90162342401f8989130e260c23e8d1f162e22345f580bd00ce0f1c426865d17fe08ac4f986e715c603ec6a38c2916fa046c29a80e51b2e04fc01f866f173a30a432e8bff17d62c5c5de8679090104fe2c38d27054e2c7c2a18582816301bc4c18cb91a8e342401f8989130e11f468f8b17111a2fac05e8067078e213432e8bff165625fc54b804b13e61b9c5718c2916fa046c29a866f06822e745d8855b179a161c4328863054e16542a180b081ff2c5c19f8217073d01be65c898300de03fc09f8d09162e223401f8beb017a019c1e3884d17fe197407d818915c6261c3e28c29131219bc5ce87c713e62df408d821b0392351c35789cb1b2e07542c388a5163e150c48182610a1209742a68d85178108ae58b87c705ee085e5ce8667176107be02782af04c607242828c35022a268c6c4878b09260eec0b841d5985219745ff8beb162e2ef433c8480831330a4317413f81fe01bc4c18cb91852342458b888d007e2fac05e8067078e213432e8bff12fe2a5c595804b13e61b9c57189870f8a04d408d821b1a8e2624357866f173a12645de8587114a2c7c2a1810b1572219433c8bcc826b2fac58b897f152e2cac02589f30cba30a45be41239a4e150c090cab9021503fe4c3806f1312260c6e08121197221bc07d895701fe10341578263039214144d18d89083a129c1c884b882432a0c359875081ff261c4bf80af199e1f3458b888d007e2fac05e8067078e213432e8bff152e2cac02589f30dce2b8c3e281c91a8e342407d8505083a30a45be811b0436045452b81bd1956229458f85430cde2e7424c8bbd18c2219455c8679176210a4163405d9b0a0172057c4e3131101be4c181c901f62624437850506b6107407f826313e2159c0728c3517361f443198043029e0a6403788ff015e26244c389371b8221bc47f866f11762b4c3288285077219e433f87b6815f22ec46580af0a2e146c11f803b036201a40908a6d0926121c25a40af815e2aaa037c40906b6072415787eb03a201ba085c2c904c214246c2846281ff03fc4c18d091a3e32e401f865d162e22345f580bd00ce2ffc595897f152e012c4f986e7082e337c08d8c29177a161c69382a7078e213457185351a8e2c7c2a1835b055e10140e880fb0fd60724282810710c60cd416388690216365c4d08232821b21a4163410b958a1074250814d052e11245c987cf08ba115a083ccb9179a19bc5ce40ff8cf2260a07dc9810cf2260a06ccccf1a3e32e432e8bff16fa2a4468f8ab9066a08ac62340b19a3e00fc32e8bff17d6335c10b8d27054e2c7c1d9830880bb0adc6cb8232807f260c01f898b01f61a8c150403f807e37144bf80d900ba10640f6405d9312260c07d803f0e221a0c07f86811b0219fc38c898104d637144bf80d9069e0f9c1fe8273094e113415784f9081a02c42b983170a36017207fccb9007e1c442818b9d130603ec4c4813510de1abc6c28b17111a00fc38c8bb105ee2a841528c290b56260452481ef079618bc571867f1b8a25fc59689630d3203646a386d10f9a0abc5658d971776333c5ca80ff0daa1a0c34081f10eaa267446d86d681ff342c29f8a57067a2d0c5a08a8d027e18d418989ee807f260c06c803f0b9a10644bf81ec807f260c383828f1312048c06c834f055e03fc131804f03da103406186810d0619fc01f8c29162e22344c186790cde31cc416862f051e0c2c0918a4917622e743e18105114603fc5658d9704c619fc5f2840d01b207b402782af0f9a03ec4c481350d5e361428d834f07ce351c07a80e902e2041c14782af131221bc28b851b01b223fc58881c90472062431c4107999e2964083898901f60ddc13984a7021a0c5a083ccb914ae14fc68585051a620a440ea403f820e09cc4ec8313028e304401f4107809e041c08584cb01ad062611f818882e30c9c01d86c48217013c15783e7013a14143e8810709460a0463d40ff8f9a260c07d828f131204d43578d850a2e048c06c8c291a8e2c5c446897f16562a5c6c7804b176220b458280ff0c5e228c337867f04ce15040858c29162e2234595897f152e012c416862f1306363c5d8812301fe19bc1338541160a228c3e680fb131204d443786af1b0a03646a388ff162232e466b829d1a1614fc6cb81710666137c22184568217333c6588287075214c405c829f02e212841aa82af069e10145cf82c5052e13644b2831d021623ec16f806318dd0a7e6cb853f1206342c13083770a1232e44b3825d0a26155a14ec6830d0231944a141358d0604d2147cb3b01b109ce43789830e0e29e43c187871aae1d7a09ac6a30951048e4c18679130103664c18683130603ec06c8135131237144bf8987113e16a4340853b0a9e0b8415e844b000220fc423840d009e312420c80c30ffe1c44136826b0e321c4c38e8d610245) (ReplayFast.packedGroup 6 0x1146a38461163e17340e484ef13a601341c78737044a04e412b81f9011213ac12486210c3e0f0464085311a16150c239810a809b045418240459a8e118458f8d1f07520ab4091401d81f600fc4c18989005a0ff4667865d162e22345f580bd00ce2ffc5ce87c713e61b9c6148b7d14b21f3424c8bbd19620a1c4bf85cd152e2cac037834f09de07241e385371b4e29241f38d470cf22ec4341885302b6118458f804508ee33542cb8d0b0af6150c026803f130619e44c4806f1a8e1abc00e8d850afa365c1aa8050809b0de40448d55083d01166a3806f01f600fc4c18989005a0ff4667865d162e22345f580bd00ce2ffc5ce87c713e61b9c6148b7d14b21f3424c8bbd19620a1c595897f152e292433c8bb110a6056c2308b1f0b9a0d3c27781c9055e0f1c29b8da711d621bc68f8505075210141568d270a862ae416381210a7a370449b88450e8e2c74022838f00361cdc11288b504ae07e4285809f161e10f40448b0b06761cec48c841e808b00fc0e4806f09de274c07d8b1500b900b601f865d162e22345f580bd00ce2ffc5ce87c713e61b9c65c802d199e2e543e680fb13120264057847d1a16263c037804d012e098c0228d97078e14dc5718d470752086c6148b7d14ae32ac2308b1f0a86160a057c06f007e00b432e8b17111a2fac05e806717fe2e743e389f30dce32e46678b950f9a260c04c83c70a6e2b8c6a38d1f075214cc6148b7d14ae0a1c24f8b1f0a860c2455c8d2702b6259c5de8679090100b64c1809913162624437802d12ae101c0838771083d00b647f80fb009a08c4131806f07ce26241a180e5013a1024157804f005a02bc3ac89b50502035c080820b05ea258418181650355041e4c5886f12ae101c47f868111c6346420f858f042a225456740af93462702016c0fb009e0abc4c1826300de0f9c0d8832705ea19e433f828103e600b204cc04d01f601bc05784cf069e13bc0e4809707ce093461a85c301322a6428d828106f502be01f806f09de07244e980fb009a098c27c80af098e18da057c34f07ce0f4415784f90a8e133417a8bcf19e90136037803f17d62ffc58b8b9d0f8e27cc32e849919be32e444680bd00ce1b9c0268d0b023603ec524897f152e2cac05789830cf22ec4638858708c20f1c29b8ae30af6351c58f8543061211cc6148106815f00fc4c486af00de2fac5ff8b17173a1f1c4f9865d0932337c65c888d017a019c373804d1a16046c05787cd199e295c6558461078e14dc571857b1a8e2c7c2a180fb18522ef44b38473055e07244bf8a971656292428283a91b0a0b1c2be88691b2e1eec54a8bb08243351c13c82c6815f01bc01f8beb17fe2c5c5ce87c713e6197424c8cdf1972223405e80670dce0134685811b01f602bc6148bbd0b0e11841e3853715c615ec6a38b1f0a862cac4bf8a97130617344c48341179a216c0e484ef13a60d3c1f386af0a0a229c6c2857d1b2e05940a2410d9a8e197468f849f075214d458f8c290a86042c5de848e815f00fc5f58bff162e2e743e389f30cba126466f8cb9111a02f403386e7009a342c08d806f093e0f1c29b8ae31a3e14d46a38b1f0a860ea44bf8a97165603ec52489830cf22ec463885871852349c5e68ab910c60432026ccb9007e197458b888d17d602f40338bff173a1f1c4f986e70932337c43983c70a6e2b8c4c18d4700de262409080af009a1f1401f806f1972197458b888d17d602f40338bff173a1f1c4f986e70932337c439897f152e2cac1e3853715c603ec52489831a8e26243578c29177a335c291852d0f9a05644bf88150b9a262443786f30eae216c3408683083e153c2d085b9139e1bec3098bef0c22188c0f28aa7129e208c40e4159999e259c2898461163e150c0858ab910ce19e45d8412188fa347c1d48121199e1f3452b8533050e30a424f8bbd163e259c2a185131a4e2ae418441219316262449b886f0d021a0c54f86170d6604820aac71f031d02be4c1897f009a02bc4c48a83126e20542e6886f0cf20e0437d86f7133a1d0446a8bbf10560a6c1658631026b09dc1b784e0809b00fc0378cb90cba2c5c4468beb017a019c5ff8b9d0f8e27cc373849919be21cc4bf8a9716560f1c29b8ae31306351c4c486af1a3e0ea409a806f0752141468f8cb9007e197458b888d17d602f40338bff173a1f1c4f986e70932337c43980fb130625fc54b8b2b078e14dc5718a4907ce351c4c48dc10f9a1fd433c81e9185214cc5d884cd04ce041c1208bcf01ae148c289849f0842349c2a18ab9058e14f4667867f0d0204841b885a112320b7c04f804d03a629ea09acc29177a335c291852d093e2c7c2a1810b1572349c2898679179904862c0841e80df03ec09a8263130e01bc4228121131626243a389370f96260c2098155055e013c3af89f513b2352c1488147027f0b6c5d34135826a19bc4c141359a12048401f8989130e03ec4c1847d1a3e2c5c4468beb017a019c1e3865d17fe2cac4bf8a97009627cc373853700de0ff46d38ccf0cf2105c66f811d0a6a1f345d88a491a8e2e746388cb11956349c1598b1f0a8604d419a88631852214a09ac309024303ec090806f13120ff40a04121930619bc684806f007e26244c183fd0f9a333c5ff80fb130e25fc09a8a4918522fac07f8973196232ac32e8b17111a02f40338b2b152e)) (q (ReplayFast.packedGroup 6 0x28cc3178d4700120ce46584005809a00140428982801304745088b1f0a8632ac6938ab90215001600280091b2e101408084050012365c14b800512fe007402685bd12c626244378099081e2c5418d898300a60e34194871b0b9a205421289e716662fbc40988010c4225e4640864b118223dc49f80fb154e299466d82ca8203261c27783e71306346c58a80ae81f71b94200409981322602002c04d003a0ebc4c0897f10b6262425985bd06b6260c38d85cd1a6e020c1fd8687182e2ddc3d08627000a32040b88459130d013602680091b2e00744c48297080a03ec250898316022fb42118585130e0f9c6da8a93172503ee09789808113347c55c8335148a2b1443181bd076d01361ad80091b2e14044bf801d131221bc14b840518d6151c1c9809f13061734026871b094212e45c9831f11fe21ec30981eb000a2ddc31086230c4a305c3d287a912f2192c4718103118101364c186791301002620d804d0012260c042c98b003a1aac1504009807e2fac58b897f152e2cac5ce8125067e223405e804b14660134028808913060e540048ccf01f630a40c58a5900de0f1c29b8da70f9a262435781070cf202bc08a84050a36133c1f381c9003a25fc38d85bd0b9a2fbc40a803f09de258c4c4886f19c60c6c14c82971ac6040425388f71a962d3c029830513ce09dc59980850c42231c49f8bab0db235341228829154d041e6858d851a8e14fa080c989003a258c6b1889f12fe1c6c2de85cd17de2054437875f145e231c125875b026903ee026805107ce07a2057c67913010226004804d00a20d3c01f84ef12fe00742de898910de260c38d85cd102a0ec43558bef025e260404484d30cee31f434186810e1e092c2c7813311ee101458a8c0b097102261f381e880130134028803f162e25fc54b8b2b17d62e74092801d111a02f40258a3313120f1c25983af066e356c41b85210a6e228c044800907fa32e44398c290ab6335c68589890d5e36146a3853e801300744c480091305022600e89890de60cba028c089199e01444c387cd12fe1f146848b17152e2cac01f8beb173a049400e888d017a012c51983c71a8e02646ad88370a4214dc4518a59023a14c44c18c290ab601bc65588a5163e150c2ae8ab910ca259c525845a813319e44c14089803a26244c386f3065d01464c4801d130e10d44c1404d809a19bc4c1404d81120144026897f152e2cac01f8b17025e356c5ce8d0b1a3e2c5c446803f17d602f4595897f152e012c51983c7024a20dc290853711461f341d489891a8e0124614855a8113013400e8bed13050146026801d130e2fb44c1404d88362c5c5ce833f009a00fc1d487cd1a3e22345f580bd165625fc54b804b14660f1c6a38c29130618bc22a818b114602246858c371b0a02e404c804d07ce0d1c2778089038e0c9c0018b9f0832260c4bf801d13120ff41fd83c900a20bd45e4897903620a142458ae707e90266667806f023a0872044cb17111a00fc5f580bd165625fc54b804b14660134614862f173a0cfc0c583c708aa228c4c18d4707521f3468f801d13121abc1d88051199e2964299806f050e127c58f854312060984284825d0a9a36145e0406f962e2e7419f803f165625fc54b818b00dd014658b888d007e2fac05e8b2b12fe2a5c0258a33009a30a43178b9d067e062c1e384551146260c6a383a90f9a347c4c486af0cf20ff42ad8cb90a82335c2918533093e2c7c2a1890304c2142412e854d1b0a2f02026c41b162e2e7419f8d47009a34244c387cd1a3e223401f8beb017a2cac4bf8a97009628cc1e38983185218bc22a818b11460144667811d0a6a022402e8a11163e150c2ae8ab91a4e01bc65540898cf22602037ccb10cf2156a02ec405003a26244378d331a6a29145688c3f1076151c58a84b903b6011c14c8d4b1ad5014658b888d007e2fac05e8b2b12fe2a5c0258a33185218bc1e38455173a0cfc0c588a31a3e26241fc86791972156c08d85870a6a349c1598b1f0a8636141cd404d803a261c6e08989126e2bb44c140459a3e0ea43e68532803b352400e402d8cde260a00ec98910de260c016801d131601144ab8477080e107a022c03f1306262401683fd003a19e40228acb1b2e333c32e8b17111a2fac05e806717fe2e743e389f30dce120466f8a590f9a0f1c29b8da700de351c68f83a90a6630a45de8cb1050e127c58f85430b0501164c18989005a21bc00e898b008a255c23b8407083d011607d803f1306262401683fd199e197458b888d17d602f40338bff173a1f1c4f986e7003a19e42408cdf14b21f344bf8a97176229245958d7919620a1c1e385371b4e351c0378d1f093e0ea429c8b1f1852150c429815b1a4e2ae4184401d81f6262401683fd0282007407d803f1306262401683fd199e197458b888d17d602f40338bff173a1f1c4f986e718522df452c87cd09322ef4658828712fe173454b8b2b055e0f1c29b8da7149201bc6a3886f0d5e19e43418bb110a6056c2308b1f008a01340238171064e189c1d4840f1a9614c46cb8a790f0e1d7c2a186810ada1db43c185ed0b72342c37b81f0809b00fc4c486af00de2c5c4468beb017a019c1e3865d17fe2e743e389f30dce14dc07d8983005a0ff46d387cd199e30a45be8a5909322ef46588287003a2cac4bf8a97149219e45d8885302b6) (ReplayFast.packedGroup 6 0x2e7407f8139005a228c026892907ea01742ad8541008a00a40048c29162e223401f8beb017a2cac4bf8a970096223c519862f000a343c4c180ff005a228c20d8b9d009a01742ad8541106e04e400e85cd003e008c49483f50f9a2624357800707fa342c65c898f021900a6667806f050e127c58f85430106101425082c5005201ca041cd9712060984284825d0a9a36145e0405d8cf2260a026c9830cf22602004c009009a0014011801b039201461318505013a30ba026c9810cf2260a004c009009a00744bf89830e3617344c3800700a21014002838f003a262414b840f0636014c1948277143e078c64040519b2e106c028400988361f344c38007199e2c5c4bf8a971656012c446803f17d602f44c18c29111e22bc519862f1a3e013400e871b0b9a26241d88d091a8e0014687838f0d5e2e7419f844f023a14d40048679130500265d8855b001232c43568cab0c42349c1598b1f0a8601746cb8d850aa501761ad8405052e1404207839300a632ba026c9830cf22602003c005071e00744c4840506b6260c00385010aea00744bf8005071e001c14b804d09421c6c2e6801b13120e741c9809f182e1d34463851506521e745bb831e800f25fc2e6801d03d60fec47f898910de27dc5318c170eb60cec3d287a90f56215c36488e3118a092c55384e104de001a026c6791301010e1368b06805b037c6b84005805a010c4c58d47000a00fc4c486af162e22345f580bd173a133c3e38a33009a01741f3894709de0d3c614851b111e18bc3e6840d03da030c52480d71b2e020c6678da7010a2ec43e180df1ba22964071804d0f8a2c5c446803f17d602f45ce87c714660014021898b00ba30a43178083199e030c52484cf1306251c28d840d01ae02145d887c301be374452c888f1b4e365c02781ed018a1f341a784ef07ce00744b18d4713121abc04c8c851972361452b82870a6202e448182610a1209742a68bc1163e11840ad8c610a0a03a427784cf064e151c671809309460c1a074c31706360bd4249829905220e241ba8d631ab20c1c36c8721026e0ce407680f102e2090c55140e39a16361429f8cb1038e013c58b817101d2083a042c03f09de00744c4886f0392193c671849a810700fc00280431316017406180d71b2e292402781ed0f9a2c5c4468beb017a2e743e38a33185218bc4478983003a01344b18d47131221bc35788ff096619e41fc80850e422ec465c8d0b0f862b8c6c280df1ba221cc458853f029e335c19c8b2d01e2020c07c817117ae114c1c683030295035e1a783e70d360522061c9830cf22602042c01d09ce262202ec005008601344c5898300ba0214524804f199e2c5c446803f17d602f45ce87c7146630a4317835b1a12261c33c8bb10f86037c6e88a590132364465c8043000a01340428a49130601746e789870f8a2c5c446803f17d602f45ce87c71852223c6d38d09043619e45d887c301be37446cb8ccf0f9a351c4c486af14ae32ac4528b1f0a86240c130850904ba15346c28bc08133007444f89890d061d7c17f8d6f1a960e14148813e810b260c33c898080bb262400e84e7130d013658b888d007e2fac05e8b9d0f8e28cc021898b1a8e00144c486af1a3e10241ad8c29111e18bc3e6804d03da0ea406189811762292404287c301be365c6e888a31b0a026465c83f9199e045452c85330172240c130850904ba15345e08b1f093e0a1c6588505173a2c5c63f805d041e0c1204cc04d000a010c4c580c3130202146c28b17173a1f1c446803f17d602f4614888f146618bc524894717621f0c06f8dd11146365c28d83a903da1f341ad8d1f099e351c00e89890d5e21cc29980b912060984284825d0a9a2f0458f849f050e295c66b8ccf06a60ce42828098818719e44c1405d809e03d4074876102e20c12026cd1f1a122c5c446803f17d602f45ce87c71466010c4c58005185218bc44780c31b4e261c026805d186e333c0428d971492351c4c486af08ce2ec43e180df1ba204745088b1f0a86240c130850904ba15346c28bc081872c5c01f8beb173a1f1c021898b000a30a44c1898907fa32e4684804d149219e45d887c301be374404289871a8e347c58b888d007e2fac05e8b9d0f8e28cc317888f15c6046c29a88ff1b2e262c00e898910de1abc0618d331a6a29145698891145d030e5088b1f0a86240c130850904ba15346c28bc08133030c0278409165a03c407c80f502e21d844da8393072e0c14136830f076a0eb467c408586b610240d4829709422d7c5c9404d993a2602021c503003a010c4c186ab05420014021804d130e0f9c4c1803f131221bc00e89590d5620d44e4812f1302360c267851b09a613346db8c7d009e07b42068ce3010a0f9c4c483f905ea0a043ff81471331021658a83170636129c14c8a4d029e19344cc8ba7010a1a0c2c7408580021a0c1df8a0e809b00744c487d7126e2cfc4c14043962e223401f8beb017a2e743e38a331a8e001400e83c71312347c02689871a1617040a183e707520d0c6148db5130604bc31784551b0626045d8883d1a362924178872d013204bc4c08043130e1024267851b098e1334042817101ae039c08f80e307b2149a04cc085165a083c32f88a30092365c0d24085825e260402180e902e101364c48937003a37045768982801322345f580bd0096)))) (q (q (q (ReplayFast.packedGroup 6 0xea464c401b914a34741594007803a009c4c4801b1316260c02489590d561b340028007008a12741588b4f08262ff41d88871196a20f46498291009e120c0b181ad02720f0c5cf8d59180612ac38c813c8093007404e804504c6001c002841305622b84192832319260a440138b3b173e35640568519018a051c5368759043d01164c186791301009e00d898713062fb40028007004e0074209804f093a0b041588bfd169e098c16a809d04c608c43ac8d0d028e01e2013cb4d130100761f4801b1316009c4ac801d073222044bf8b9f0686260c20c86ab0e36200c02e4027803a001c3e68ccf12fe2a5c5958b17111a012c5508b9d01aa0cfc1cc8a49059e30a40828a59130601642018cb1050e127c6e385371b4e01146a38b1f0a862fac5cf80271b2e006c32e8bff0752347c024804d17622ae44298588803b006c4c3801d17da260a00ec9891a3e001c667897f152e2cac58b888d00962a845ce80d5067e0e6452482cf0cba2ffc0da8c2916fa29646e385371b4e1f34684811d055a260c02c8beb12e632c46558d27054e3614297801b0d5e00140b184830562351c20280ad163e2d345d8885310c60cd402682b71b2e0c541628297063a151402888690a320072024c6791305009e00380050b5e11b451680270985001e0378399009208c40028b67013a102400389831312006c4c586ab103e256443882b90762205c4c3858507ce025c0e38a61155e115c02e88cb0da218fa024c9830cde0124003898312fe1c6c00d898b0b9a0e644c486ab103e2564438805d800a120c5b3898707ce32d44d28735038d0126003898300362fb2003c06f073200145b380070092084404e826307ce0ae402e89830732001c002848316ce012415c80e50036262c04e840904c60f9c1a1898910e224dc05885771a0a08ec5e1850f0716072c47f847f149a1444048405d88ea2f3c6ac8195033e0e1c5ee404980de00141cc849d000e06ec20282b902c601746cb82970b5e17e451684c300922e4a02ec05d13060e6402c898900362c5c4468beb017a019c1e38c290c5e14dc32e8bff12fe0fcc4f98b7d1146001c5248b9d067e25cc2a080450f9a2a5c59583a91a8e347c23f8cb919ae0a1c24f8b1f0a86013455c8d270ac619e45e6405d962e22344c1839900b22fac05e8067078e30a431785370cba2ffc00d897f07e627cc5be88a3000e29245ce833f12e6150402287cd152e2cac1d48d471a3e342c16e8d85093e02e458f804d1572349c6558241169a2ec2003cd47073200144c189870cde2d9c02e800704c6058c02787f9187e347c6148b17111a01645f580bd00ce18bc32e8bff17620bdc4f98b7d1a122e742408bbd0a820b745088b1f078e14dc4518c370a86006c0728d97131211fc65c85871a4e2ae402640079306262400d898708fe1f34684805d17622ffc58b8983073201645f5865d185225fc54b866f14922cac5ce82411956223405e80670c5e0bdc4f98b7d082e2ef42a082dd1a3e349c15983c70a6e228c29a8d47163e150c65c835d10c60cd400289830732261c337848316ce058c2e6805d13121abc6a3801b1b0a013415b8d97062a0534286854510d234cc5228ac5187e001c49480710272072c1e1897680df19bc4c1405d8cf2260a028c405000a111c15c8297086210cc484404d934226246c286af0655012601a8d44807f00140b1844713d23512014c00502c6120c5b38987068e13bc453807f1252328c2d8402584262c0a00ec5fb0f9e04e457f401b8732001428f8983170a261c2178d9700b2262435784471b0a351c68f8c29162e22345f580bd0cde2e743e3888f03320cfc4bf8a971656062c519862f1146342400e8ccf14b2364429a80b9120607a41f6801b16ce11a40b184050f9a0d6c15c87eb0a0a07240d9817d05ae00d417481b90c021be452b809b1956349c1598b1f1782097c294825d060236b45208ab9011230fc5d8819d0441007600289830a3e0e6422381e907da19bc0b18469087610e424e8679080a0d6c3f58505036619c40128311087d006e002866f16ce147c223846902c610144c4835b0762135c26488b50fd606cc04d89e902f9001e5628cb70e9618e42b4862101fa26f2002c2af003a001c4c5800513061aac150400580a2006c6a38007131600146878023003e007401f8989162e22345f580bd1a3e050c1d480291852260c097850304560ec40268bb1173a28cc4478d0b165a1f0c317802d11461f340d28d9700920ce45a080e702ca2f92028c97f000e262c0028029009a260a014c12f1301006e003801d130e2fb44c14007800e00140148023003607240284029930619e44c0400991fe1e9c4714007800a260c4bf8029009a001c0048c29162e223401f8beb017a2cac54b804b146618bc447834f07ce1f346a389890d5e2e7c1d4840503d2106c02e81d10a362e7426e855b114615040418ccf00de0a1c298808509de0b142af8072810b365c04980851a16361429f40938f9a2624357896702b6118458f854312060984284825d1b0a1592042c01d113e292c24b4083803a25fc38d85cd131234dc22284a10cfe2f1a026c5cd0046007c00e813912520fd2014c0af1305001e0048c29162e223401f8beb017a2cac4bf8a97009628cc317888f130617343e68d47000a343c011801f003a26243578b9f0836) (ReplayFast.packedGroup 6 0xc4177877f091620ac14d82cd0ab20cec41d850506b630c4202839710b2074425e851b01961a2c2168679040629b44c0849316a9010e073800507de00ac1578033010e261c02a89830d46072c01e84cf06b630c42028859097a146c065804280ab260c35886b3123e039c5c8885e8087039406b803105de033c093868b090e2c82019c0e7000a260c01586a301e20fbc01987f303d100ce0738005007a00ac0738005055e260c35181cb01e20fbc0188327064218e40fd84bd03d100c609d8031123a24541778a5305e500c64c489830d621acc48a88eb0d0621fa015c0e700560164002402b930601540738005131200c449b8987069e248c1f78bf1130619bc01e80f101c61614371849501c2029c6748283125200ac09c8235008500ae073800507de2624018893717e2261c1a78923007a03c407185850dc6125407080a717be361c073800507de00f407880e30dc612540708ce9130e0a0c182812900560d3c53b84d3013600ca02ac679130100ce4c1866f099e1b8c33f8b7914ee146c02f40318066039c1578005007a00c403d81c907de0d6c07c8981179e30c461d832d097a311406580e517ea035a019c0e7055e001401883ef01a636fa018c0e7000a00c46c380f7097e1b8a018c4cf006600c407980e7131221dc0e480f1000a0fbc02a84cf006600c407980e7131221dc0e480f1000a0fbc26684bf0ac207dc0fd813b0452088c6688ac10691015602a84bd0a361fcc0fd823f0276334417a405581ce00141f783d5018202fc07c8981179e01540458290806701c44c4403181e6039c4c48877039203c400283ef050a00c41b084d509820d9c0fb813b0d9e3344245803d0dc603dc17784950066038402d80d68063260c33780c901ce262443b892d0a1e03cc07a84bd000a12fc07b80f913022f3c02a827f039203c4398828501f6039c4c4887701e2001401e8285097a12fc07b80f9130200640d8803101ce122c14280f1000a2f3c02a827f060a19fc2d3403182ee09ec01840fb860a18e454387ed163a122c01840f98cf2260a07bc983000a361c5e78679130100c60738005007a13a42768983125a25640e480f107de2be439282ef026203dc00c86790cfe26041a580311b5503de3f3867f069503d614281c901ce262443b80f1000a0fbc0fb81fb02761b3c668848b007a133c3718d870e4a134428d84e501ee29da079c0c901ce262443b81c901e200141f7898709e20d3c043837d00960db424588eb01d1032607380051b82261c2208d8701ce00146e08987010e0da41f784ef06fa03c4489891b009600f40718441092a03840538157050626241ea84d30db2026c1b680c901de308424588eb14d503c607382530009023604682de81db0a143de40d98f9a333c65c865d16fa295c6558beb12e603644b387c507ad03a604384ef04a60324371809916da31f401e8305092a08b4070409981320df2073c0290a3e15ba072c1c9064e0c8406b40e386c2357206ec5971315035e31c82531a5e2cf206ac51f0e9230aa062c62701c1030e0e581c9055102de0ff8731026e15dc68282df01e626e2058c25302c61cd441240af930e0fac5c040ad84a6058c056813915b502b66ca84b68043006400f8021167900a628f802880c723b4031409d930e15246d1409b930e13cc0fd816d06f9026609381e680670fbc16f8a9900661c92049c98b0c36185c0e5850f12b21072048c585184d022e6c3897c8113177c2f189e6810b262c4ac8d728107120c492400f801e01ba03cccb90f9a199445740738636015c57e407186860372031c253091600f449840618176044a02fc9951692121c0be404b930e0fac0f3403f810e096427a81fa801f003c4c14029873200a405b800480530e6400289831312001c014804b007e21c447f848d029e043c02f84390401017e00284468097001415c8d99081a19bc223816315c210e421d8231060e1ffc16f836507be022c49482d6807f00a40e48551000900a60038029130601bc4c48005009637045418435039619bc2238b67097e132401f8989126e001c4ab86f311262d1a01fc115083a00fa025c35b000a260c038897f00c219bc2e6871b02c6012c0e4897f000e16f44b184cf000a127415c89890b8607a420284110e7216141f18b4905ae0c6418d805316ee0a644f388091ac6096a01fc3050c72017c01f406193060014337844702c6018a025c06f0392260c002866f099e111c2348163093a25fc2e682b91312001c27785c50096141c27f834507c22d240be803509b6018410282070356069c029815480e3260c0148071000a19bc223816306b6018e267800508d207242e181e90822180c282873907c62d240be80350df2018c4de81e103ba05fa038c00712fe216c2e6898912c6227c1ff8d3707f615ac43a842717ae1e7c6404029930e0f9c037898709de07246a489d30051006e00d8af480df260c33c800500de147c003898100e200145c2806e80e3111c21c843b00e225fc2e6811107e207a2038c00505620f4c61e8169180901be4c5800713061a8c150405d99621f341434045893e011202cc983001e19e44c040518436229405c8b1f12062f04130854d04ba1422022cd1f0089013e658804d8f9a32aa025c15313150126684811b008a14d416c40459a12046c52b80279a120a9c168401d9a3e)) (q (ReplayFast.packedGroup 6 0x1b1c148831b0a36145c054404593120fe420f8371142e001403289810dd20b7c006803106ca36140428d47017230a4524800f17d619bc6398b9d1762026459589af005a03fc519862f0cfe094c66786af10de047420286c705220c6c28d8517008a01944c0800f13120fe420f8371142e001437482df0522101418d85b7032e2c4c2eb8253001a00c443787d904aa026a022c045163e0afc07d854d1782365c25080568157347c61f8a108153026c00640459a3e011450880a9004a17ea04dc1c9037e1fb204cc41f001a262401880918caa0012042c00500ca26040078a49083e00344c4803118522fac5d880850cde2e74639802d135e19545954085883e00344c4803107f21d1c47580651302003c0e4800504a630a4667898910de2fac07f800d0cde19fc6398a33020e18bc52c84cf0f9a009408a87eb0c0e14c44c78d09006e332a018cb23006101ce143852c804f347c24f802680af262420280651302003c006800503921d2428282df136a0a4404a805706362eb4039812d08ae322c465809080fb295c655811d00a101c61ad80c880db0aec6e6406b8392141420e40698556281c55840658cf2260a025c4ef165d010e24a8ba3018a0d62017c08707ee0382012c1391575002e0078baf001605ac0128dc51659005e5ff8afa802713dc27e400d801a00144c38013069e00bc28d8517002e012c142811f131223ac4378043006f260402381b1006e003c277808705f6072409d86d9106606fc465806917a2124c0db816f0ce1010e00b8981000a261c009834f001e094c057402f8026000c4c340178cf2260a009c989130619bc00688eb008600144c380870026005c1f589b9050a033c58e8253007a0b945a68ca0802f261c0068983000a0fac1298013007a005c0ec81d70e7e039c337867f130225840218005069605f417280f0802f260c4c383a70746107c1b88987001a23ac021800500260fac00b8087155a26044948065026e00bc16f8b6d0b0a2c743c0811080cb001412980650cfe2c1a032c66f130500be4c381390aee033c67d89b8802f26240218005130e004c00683eb0182005c00286e8802f26043b282bd07b61012009c343130d00362028005002e00344c189871312010c009803d010e0fdc129806501c20304157806b01e602142b0806d000a261c00b8983007a016404383f704a6019407080c10cfe00bc0068013055e29a44c48043079e06140c680f300e2261c09d813701da0b7c2a3828101660dfa038cbb30cf204ba036c013000a00344c38989002e260c01e8059010e0fdc129806501c20304157806b01e600bc33f804300e204ec09b80ed05be151c1938001044e01b405b4071800a0fdc01e8a6913120164129808702f22cbc0ff8bb309ea088c11f8a9b007e0db4216406d925601c420f406b87ee00f4534805904a601ac2a54065930e2e7c0668004807f0fdc01e8a6900b2094c50e80651792070431c803f151501ae6de813706d62a6c5d94013800a00340178015002601641298987010e0fdc01e82af06a202fc534807d01362e8c070806d02a2102c2a38305038204a4032c487190500364c3806b001a004c0328405034501ae0178005013204dc03582df0dd22d344c040998396005c4c380051312010c02c809906be13c40fa4099805e01ac00281c5187501ae1578005130e021c1fb8281069a0dfc54d8576805f00144c1866f02122b0a00bc00500b2261c00b813905f5005e4c3834700b201ac00282a3039e048c4c089870882005c277867f04a6021c1fb803d06fa026424a8a9901c200bc620406b930601644c384ef000a2cbc00b80ab000a261c02c808704a6005c220803d07ee13bc092809900d60c1409189811252026c59784af0cfe03a4002803d091219bc0be40e9892a146c070812b01de017c0ba80e8825f2604252818d19d904961a38986824719e44c1412182be00141fb826d153208da08fc987010e13bc1a783eb0131044e193804705de352c56b4111946e238a084c253027206b433f8b0681a7094c09b8aee8157091c05580d281fb0c8c192896d0211027612981b10d9501d601480bf00e900ce01980288047008c64440178022005c04e40fb81fa03ec13a40d980b20362057c0af005100e601c80288097012c014410f9b0e00a2045c08b0cd5000e1a38003135104364db802980520012076c1c101da0bca085c6cf053610aa083c88f1b4d04161ad835f157e260a081cc8d0fd9040648180fb0a9a03f607e850881ff2ec44c0800f17d612b202cc05900dd03f6134800304b900e600180388067000c019405180060142024c003009103ee001826081f3000c2a940f788ee262a07ac00302b903ce128898a81e330344c540e79a06262a072c85f1315038e001884881af000c19940d580060d8a069c00313b5033e5a9898a81972a7c4c540c98006170a053c00308a1022e444898a80f71f844c540718d66262a02dc7db13150156438898a808721dc4c540399316147c1ad859101820352019c98b06b6262c28f82b907de0f5406080d5131500c64c586b30fba0aa2015c00708fa2622001c98901ce260c0158003055e001435886b30e56247c1f7841f01ce00145b587530b9e0bb2001c98300561aac48e89150d46247c0e580e7000a0fbc1578033010e261c02a8043000600e454d8327050a) (ReplayFast.packedGroup 6 0x146c07e804716f200fa00ac66f13050046019800f0052021c277834f07de0004337844104a600f4267801500220304118816112d222b45d1802f12fe009403680530a3610540a886270b9a0c1451085250506310c04f805f039205345e54015801e00a404384ef069e0fbc129803d099e00c400a81cf017e31640508ba303f600bc04f851b082a05440758d7d0b2625fc13580c50a4a05343978a6d00a62d2424881a080630b7c49d82948037161c00d401f9532007a013c005007a122c0318c9f05dd007e49d82888033001433782530cfe0092009c21b16c60ab2000c989003a001401e825307de01844bf8019002601944c0806b008a00c420d800080330014001805906b60fbc42c80c10096342420c84051a8e004c3e68c2917d600f412980611656372c05e8cb90cca291400f80191a3e2d7c6cb80650d5e26045d88a4900d6084c38d8a330c5e2b8c61b80270d521a9c6c280b902022f04395804d163d009e68f8a450cca30a46e580bd1762084c519862f15c630dc00f8019134e2e746c289af0172037c6e881010236009c5e0404d999e266c055402781562c7a009c04d000a000c02c86e9009601ac52482af080a133c1ad83ef04a600f400f8027008a23fc3378ad70cfe0bbc0bd82fd0646004c23c40279a1201ac38d82af080a0d6c00283ef00c22cac5228ccf1a8e216420c802716be128423585bd00a62ddc4f388091002179c04486ec804f32e433287cd115e30a402c8beb1b9602f46cb80650d5e2ec43378213173a28cc4d78d850c5e037c013404d80ca2602025c01f0032110427781870502023c1b2807505bd011600686f3001a227c20f4031800a007402c82530b0a072401040279ba201f2000c065130200740138003000a262443782bd05560af400286e9001e0c1c0008465050a1a0c2ce87790c8e1a0446a810a804f01944c08003003a003c002898910de0af407f8beb18e628cc614862f099e0454202835b0d5e36145ce8ccf00f21f3401e8253149232e45d88027003e2914040807700620a14022851b1a8e195459589af01be35c40288405000a0fbc66780790f9a00f465c800f035e013c177831b02e60a5c0258d97009901461a5826d05220a0418d8d09047a013c03e890504e2365c0c882f88063001400e835b004e01dc0328981001e020400182bd099e0fbc12982f5098a00c40b981ff047a146c1554031800600141f780651302003c15e82f5003a009c04086e904a60594583813705be09f401882aa809f146c267835b151600c4071404d9a1201f2022c2bd05560012018c4cf0a3612ec1f2402780ca2604001801d131221bc15e81151252003c267800507de00f412982ab00d2146c05f802705ea02d411e81810d1609b425d827c804f04544948405050a0d2c1368291097204e418d82d3126100760018065130200345f6866f173a31cc5248989164611f402282bd003a0114006898900621a04395401d809a030c0328981001e2fac5ff89f301fe019c32e86e71972333c5ca8d470f9a00143328ae31b0a2ec4006835f01b630a45958017135e295c4b9828700e6009c4b380b9163e144c184801d1a120362026c04d008a0af400680651302000c3378989164600c45f68b1b009e1a04395404f880a00141f78749007a094c08a804f0a8e12e418282ef05e60a44245828504da169a027c025134609b40c881931751013600680651302262459180311636024c02d841e808b00340328981000a000c3378989164600c401e8b1b008a01341f78115055e044c182809300b6107a026c00d131200c420f805b0e1101160328981000a094c0b280248007003400181d903361db402280cb01c901164c48065008a000c441800d009a309c2c28a4b0eda29e425380051302003c1298137039a07f40af81471302313c31c828b06b610143f580711952145c0d981a6809b000c3b68a79094e0ff40328981008a057c465804d001a000c525876d14f222a420285f706be232c25380651302003c022813702be073400282530a0a051c5438c4f08ae1fac4278305022e1d841068209034e1a2c2768218809b01ac6278457022a0c12022c0651302000c0008005006f1ba434e4003883e262400680310122107c0068989006230a403280ff1302003c5f5866f18e628cc31783f9020e2e740428a49199e1abc4378d8506e22ec404c8b2b135e00b452c804512e6017400187c51a8e333c658800513021ba400687470136342402680511b2e128414b893b16c228e469c400393120fe4667800d006230a403280ff1302003c5f5866f18e628cc3178a5900ba072400282530e8e23ac437835b080a1fac2828d4700ae013c6848737000606ec65d8517006d015e6c280b9001a2624018835b1a3e0fe4002806513021ba443780f91b2e128434d82af00ad0246048897e813714143f58405001e072437482530882000c25780d505be285c28b81bf1a01011620f85b7032e2c4c0068989006230a403289811492003c5f5866f18e62e745d88099165626bc01685d701fe28cc317867f010a001412983f9199e1abc4378d851a8e02e402281cd088204dc34d8d09013a365c08e81011782009458f80ab0fb209543f681150c71011620f898907f2001403289810dd2094c006803110de0dc416f80451a1200140328981001e021c1b88a17080a))) (q (q (ReplayFast.packedGroup 5 0x14c13b845f0e9e237445f4015931200440038033005e005400c40259312001c00b8987167500764c48011000e00cc012802d083d000e001801c8067000c2b8402b800600aa018c003012500be0018356805b000c07b402980060dca013c00308f9009600184068047000c078401f800621dc4c5401b8006022a00cc0031255005e0018af6802b000c06e4013800601ea008c00300a900360018b228017000c40b4009925202c2001c00300220d3c00f898300720004014806513022ac420280190972110414884948007019401483ef03d230a400f8983007200a432a8b2b1b962fac05e800900ce18bc00585371762084c00b88a3130236144c480231a121f346a3800d140e0f34001866f1305000e5ce8a49135e25cc2a0898f002602e400180391306000401482af004602fc060810d029a128400a899f052600645c940039b2e000c35781011972006a004c9890052008c20c89830072195415783ef005e008c08280090392043405383cd0072260c157800100ca260458a80391306019400c89808013007c6c28989004610644c18039005219545958dcb17d602f415783ef1a8e00046148d9700ca000c3578981176232e41098665146618bc571802d0072260c1578065130226244378023083200a432a83ef000200343e280271a6e0094004402d9a3e00bc6678115037a012401689af08362e72017c065130221bc4bf871b000223fc01281e511c61a0439587a51501009e01c89830052000c65c86651852007c5f586551656372c05e80651762084c519862f15c626044c486af1b2e361468487cd1a8e0004667811500fa06f401689af0cde2e7200ac029017e030400a402591d6009a011c029055e01a200fc00f1b1e2602005c28d00162faa00ac69b003d0046014808709de260c07a8001069e0fac00188ff00b2004405d8015057a0ad415d8307131221bc471803d091615541418383025a0baa00ac34f0052036c008c0651302260c00a801101ae10dc087401592fe03d40328981130623fc014808709de00041f58015143615a4012871b00461734494898910de00bc3d18040805f21bc4bf85cd007a07ac38d8065130223fc56b88e311da23a40be80a5024228bc1b88753083d009602c80290882043c0124015802a00bc07a898300060164014897f010e1734267803d04a61104277834f07d60af4012871b00860a041c18ac107420e9401481c90192146c127402f81ea23fc014898300ca260456b8087007a13bc00083eb004624a40b2817c804b03d403289811306000c2678029007a094c02c808709de00041a783eb039236a439786d90446008c06485051916) (ReplayFast.packedGroup 4 0xb0c00089871312009c003847108ea18a2003c005051610143748bcf08e200dc5d6812716dd000e0018982800300144c483eb0dd2094c157803d0002072c0e287590a960a04011800702c6120c00f830d0032002c28787f5030632f2003c00313050006002800f010e260c6d480070a8e0004002800f04a6287408c83eb05861ba42a38323064a00545d28995026e152c5ad4007800a00f43748253002e260c0018005001e021c6d4803d055e33ac00283eb058600f424181df001e262400f8253144a0a1400383050ce6324200bc01702c608bc51280d316ce031c2a5808c802f000c4c1401581a20012009c1cb07561d62003c005010e089c0518020800b004c4c0800712fe08c4002801508f611d4237851d0a3200ac4c383e7012e098c5e78bd90f6e0b7c2a58281032a26e408b8305158e0ef45a48166802b0014003897f005608444c340138cf2260a003c989000e00cc00a81cb003600a44c18013083d00564c180170b0a2acc00a4017800e00144c182b9090626240128017130e2d344c0806f005a0f9c23a801d179e0bd40e08281007600d416f898706a201fa016c989000e005c4c38005023226240038017130e01bc4e989830b9a00145a6898102c60044019849d06420c8c192854712520e3c5ec84570ce209ac131896d1196)) (q (ReplayFast.packedGroup 2 0x7c4c18001130e19bc0be8083015a003404a8031006e009c52a89b50a3213ea003c005001e00044c389890dd2094c00382270102025401380110026040a003c005000600044c389890dbe003464882c3004e004400484851056232c22b830508d2001a004c0050006260c337800901a6001437487490006) (ReplayFast.packedGroup 1 0x201944c04001930619e4002800700060b0c01e83ef09060bbc19181631312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000080020000000000000100880a00004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000080020000000000000100880a00004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000080020000000000000100880a00004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 79, 87, 91, 100, 157, 171, 218, 231, 235, 250] 0x4000880040000000000080020000000000000100880a00004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0xee19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbdd742e6)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x121892)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1be2844f897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846e8d1)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f80e)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x11518f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43b839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13783e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762744d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2cc52835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd7da8248)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x112a23)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xced96242)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc758723e)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e638c69873)) (.fork (leaf 0x10d19b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd5da4346)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1141df)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc357f2fc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3b472865)) (.fork (leaf 0x10d18f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x10c177) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd259d338)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcad8e240)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16626c49883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcdd94242)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x10f1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc658523e)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc2d7e23c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c678af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c244)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644b889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc9d8c240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5702e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438861) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1111a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa25449815) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc0d7a2f2)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea39471865)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1151a1) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x124818)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13e2644b893) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc4581300)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11218f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123816)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcbd9031e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1d239434865)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d80a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xcd593242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10e1f5)) (.fork (leaf 0x17e2844f88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11f88e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd4da2246)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12689c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2cc53837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e88c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd159b244)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x120890)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13625449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb956b236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10d1a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a25449815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc05792f0)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x118629450))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2ec598ab) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc758730c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x116a2b)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x10e1e9)) (.fork (leaf 0x115195) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd2d9e33a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744680d) (leaf 0x13683c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xcb58f240)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbc5712e0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43d86d) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12581a)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f871) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2944a835) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a893) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbf57723a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d44c839) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xce595242)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1161f5)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc6d8623e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd5da4246)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc357f23c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c22844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d459893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c336)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xca58d240)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1161a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744c895) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc157b2f4)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a472865)) (.fork (leaf 0x19e27c4780f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x122894)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x124898)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846e8d9)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc4d82302)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x11318f) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123896)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d639c718a3)) (.fork (leaf 0x10f18d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x121812)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbd5732e4)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a835) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdb5af24a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x12c53a42ad881e104406542ab90aa217c06642a994fe226c59a889c854f29cc31f80a50c750a9644b8a7e814f22dc05388ac85430924065429d9d8a261c763429b94fe03342c181d711390a661018aa9040d0a564dd8a7a809b01342a88a7c8523199c3348a8c851f161c30942139106084a146cf0f1e22283453f428b9596070a144c22113d90a1e49f893d01910a161738a7c8503331466d427f9a220934689427b9212238208dc11b14e509e61d2821684ef1eec4ea821c84e712e4103426b884e2a2a06fc67f12e102b677c80df1df5029e05380ac84cf3b14763898f13220332127c7bb146a093a08eca7304fa0472131c11d14e5045e5398ab1022d025604a85b114e5097e7048e1e84bb39fc06e8e8084ab3c6c12a425b8966126a12cca7d08ba0b9a071c0e31e4909560718f2284a3128456d8496849f088445642439502133c10b42339d8a104c763422994f6201c59e880481c73c7c0718f20844b1bac37480c8844321f4110414192760502110c87b0191071e0e38a74842f2a040f18216843f23d453f40ad815a033210eca7d105e2cf441642178966127a109c881019108461758a7c841b1ee445641fd917e28ac45741c1838229d20fdc831167220d20fcc943128a03220fbc841107603320faca7d0fde272441641f3946a2a020f8c61714e107be267849683af22f40eb41d986160c3406341d7918203320eac61b14e106f604982368377048409180ca8373218c43380c8836f20cc53e41b59e823d42092c1251af106960928d76834704946ba41a1824a35ca0cfc1251ae103be0778c8a833703bc644419981de321a0cbc0ef190906560778c8281f703ec63e419181f631ea0bfc0fb18f105f607d8c7682f703ec63a40fd81fa317a0bcc0fd18b905de07e8c5a82eb03f462c417381fa315a0b8c00b189d05be0838bf682db041c5fa416b820e2fca0aec10717e1051e07a8bd481ff03fc5e2414581fe2f0a080c101176d04360808bb481e32e9c08680f11731050e0868b94828328d409fc7bb12e104c651a89ec825f034c2c4886f0af904ae08b8a72824f363c3de8d90824b35b40008d6e822306f453a410b9396272453a804914f904265e68bcf0207165c53f40fd98a6035462a40fb98e231cc07bc68514ea05aa079cc61158e318a077cc7f01b63202076c5d914f103ae61f8c3d18222afc6094087984e03f4614400b801630e46138c2901d2002c08281071872021c5f38bf71812002c08380f51872021c61d8c1f184230446098c0517ea04445f240e997f62af45fe40879852309c5ee8ab317bd002e0928087020e2fe40828beb02062f6c07f8bcb01da03ac07780f301ee03a40058f4f1e9a2d6a005c00b16d103a60748b7681ef03dc5c040f381e62e3a077c0ef173d03ae0758bae81db03ec5de4087820e041407a80ff020230346078bfb17fa2fdc5f38be917ba2f7c5eb8bc5176e042407880ed172e2e645c98b87010e2e12084cba717422e8c084810a824b041c08280f5184630946088c13021e30245fb8be902232f545e68aad179d043e6098c1117f62ae45fe410d821a2e0c0678b84821b03b45c3410b8c5229ca083cbed01ae2fba082c0f502062f6207ac105020e03d407880ed17522eac5d18b9717322e4c5c380851709041e0808bb8820b03fc5e341038206040407d8bba820703fc5e441019762000c5d940ff977e034c5e040fb81d603d45d640eb81de03ac5ce40ef81e603bc5c640f381ee03cc5bf40f781ee03ec7a68f4b16b103ee0058b6681ef03a45ba40f581d603c45cd40eb81de03ac5c540ef81e603bc5be40f381e603d47a58f4916ad03d60058b6481e703a45b940f181d603b45c440eb81de03ac5bd40ef81de03c47a48f4716a903c60058b6281df03a45b840ed81d62de407680ef1e8a3d0c5a840ef80162d7a076c0e916d903ae07580ed1e8e3d145a940ed80162d82075cb6f01d329b45b5400b94d22d72004c009160a002a073c0091606002a071c0091602002a06fc00915fe002a06ec00915e6002a003c00915c2002a002c005153a001a06dc0051536001a06bc0051532001a001c005152e001a000c001152a000a06ac0011526000a069c0011522000a067c001151e000a066ca6f14d62a22065ca6d14d22a1a064ca6b14de2a12063ca6914da2a0a062c91d001502b63e6800681571e2c00140a98d2a001a053c5b9000d02962da8006814715d400140a18ae2001a04fc56f000d02762b58006813715a400340998aca001a04bc563000d023e2998002811b14bc001408b8a5a000a043c52b0005021629480028107001c29380048103001c292800480fb001c291800480f7001c290800480ef001c28f800480eb001c28e800480e7000c28d800080df000c28c800080db000c28b800080d7000c28a800080d3000c288800080cf0acc0024063855a0012030c2a90009017e153800480bb0a34000405b82fa001202cc1730009015e056800480ab02a40024053814e0012028c0a5000900ee0518004806f027c002402b813a0012014c09b0009009e0308004804b0174002402380b60012010c0570009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x68a12ece6b04ba0c0473c425d84ba3a1a1c5ce3b071338941c2ce11070337fc1becde9060b374c181c1271b7906666c58198832f36240cb417f9b0a05fa0e2cd8102f9049e00381c5060635fc0938d9286070c146d041c5860636ba092cd4d024905d66a4817482bb35140ae419f9a820512003c37b033e001c69f81c51aa9001e0038d6286f734a41bccd1506ef33fc1b9cce906e333641b6ccc305cf32bc0cac173193505ee621810c82e70bfc173819502f63194620817285cf0b9c64742ff98560bae5ff8c1482132e4c08441b5972204220b7c1b502de0bac79b416f82de3cfa0dac1b505fe0bac79a42ff82de3cf2056c0ad1dee0bfc77640ad815a3c02183c3071dea0bfc7754307815a3bfa170c2e11de60bfc77442e1815a3bf20d2c1a5060239f20d2c25d1d15068e0d183011cf5068e12e8e88834306841808e76834309747424199833206840938d9a83430c146d44199860636da0cbc1970332049c6cc4199860a369a0cbc3031b6905fe0bf8197024e365a0cbc3051b4905fe1818db282fb05f40bf81271b2905fe1828da282fb0c0c6d84125824a05f40e28d5c82fb001c6b54175834a05d40e28d5a82eb001c6b4415d834605740e28d5882bb001c6b34145834205140e28d56828b001c6b241438286066405b8c6902fd050e1738c92821b04340cb817d02ea319a086c2e7192104260ae82e1021205140868143060d05264898a73071a243c53e40d581aa063c0b1814886d700043f387b70f1d0da606985830af901c6069807900e10d8606a83a3029e0522058c0d30162024c03842d581a60b52159c2b315010a3e53885d1051d09de13b8a7c83df1b240ed8c3f187a194c32881ef027229c2097c5e30dae04ba1afc1ab158606b21adca81093e2bc424d4117822e046a057c0d7015d0d5624f8a8086a7125c540435189422a021a7c0010f1d0d364168a7c81cf039c27e434b8c2629c21a4c61514e10d1e3aa8a788687035c2e34341913a29fa19fc89914fd0cf607b8a6f0d110a4e00082928677226c53f4339901e29ea19bc80d14f507ee0fd8a7c866b20dc53e4333906229f2198c0d5029100b6067802c8387070c53a418181b606020dfc1bf14e90196001806485cb0b9453e432f900a29ea196c80714f50cae0738a588653202c53d42ed85da29f2171c2e314f90c9e4fa8a808013002452e432593da2a02191c9f715010c464f78a80822b04545394113822629ca0bbc499150105ae3208a728203034c2be40b782ee02dc6238c49187e30f4075816b016e311c0758c3d187e31243288c29185a305c0808bfb01da2ff20b5ca710252309c6168c17020203a65fd80bd17f902de188816b1852309c074816b184e0c8c18880b7020230645ff815d05c204240a2810d060e050c5c88aa117250c8e0b58c27062229c46098c17016e0402074cc11182e03a408040b797f602dc5fe42c594f22c943aa42bd857a0b140634321818202fc063431f94e21d742ca81f0863b0ddc4728362863729d40af81cb038d0c66539827d0086044a18bccbf0d8e330218ac3a9018d046608c8a72860f0c1c5d2416b82d630c2146c28d1e290c4e1468f12862305ac619410982122f42170c2e117c10c2653f879f11ee225a17ec80914f50ba677789cd1de10a0e68887331a25094671b88c31c7107be36581dd019a001406541c59aa603e46a841719a3e34846888d131a0a2b7c67e416d9bca210c6f3414786be2adc1b4410f8096153c5394107838a29d2082c86510d203f60f78a8081f711740c3844281f329e407c82830eea29d207cc77914e503d61288a80813b29ec04e80a1100903ce1748a7c81df1abc35880c8818721bc43580c8810f379417e8de6801703cc18480ef01f603fc63780fd02da051c00580f5020a041c6278c3d18a22fec087808717fa2fec61f8c3d179a2f3c06185eb14e1021e5ea8be9010e2ff45fd8c3f187a2f745ef80f90c3e29ca043cbf717ca2fd46058c1f010e30d20a3c147180a05c40758c1a82db05c4075816d183e30dc0058c5086130b9c64b40f39952329c18480f319310c2607f8c6b0322066c0bcc2e7192903fe0bc830902d630dc07f816d18410c26626816b1862309c6148c4b187e2b0461e416b81fe307460d810f020303c460040ff81e2051c60340f182d60c2418880ff02020c1c078431182122f4a184c2e117c50c1e184830714e62e842a78ba2861329f4184830714e62e8c2a68ba0861329d45d1804f17410c1e5d0804b1745001e6af80071ac10c166ce80051b3d0c0e6d58a7b060636ac1618dac860729f43ec8dac86030c045398e71071239ca180ce71122639ca17fcee5052a3b9a146c28d1e2212d4787428d851a2a02175cf3101ce3cca0b7cf3900123cea0b6c147181605bc170810517cd051e0b682eb0212051a175c2e117c904265e6810914e202245e742e7991a1acc53c42e197ba02545ef42df987a30fc332865f01990b766ef8df31bea37946f38dd915d6373a16dca7b0fc223ac29a880685b3035c06542d79d8a108476342d590e6161c2be42d381ee025438e823685a3210c53d42cf912a29fa166c029006e080a165c49d15010ae65408a35127627b215bc933126a0322153ca730c7e0a9c15ac64b01990ace503892b13ed0ac630c8a70855f1fa43f680c8809b02d4539404b809a) (ReplayFast.packedGroup 6 0x33621480cb131e033226cce451d9e396475e81a309af12dc75444d58bca178c06444d182262ad408a44cd812a22b2265ca3913f1131e4bd8b1d12e9130e01f811682071d742ca834a8113022408144c18db2282c4fc44bf8f2629ea0a5c14b048e0a62066c003019912f63dc834e84ef240c13b448194ea070c551810688c309b410042b584fa04420eec92b146a27e2015c12b0056044a0edccbf1982076c0ee80ca821f192415a404f809e043c53e442181d605ec2398c2687eb0fbc240834e85d30ba423040ff82b632b453a8c9903a603fc65a8cc8879b0ba421041a187ea0f32084c10907ea0682170c2e905c109761fa825c8727056c1c9419f827a067a0bfc13d02fd065e09e8196876704f41d9414382b6050a25dc15b01fd05ce01a815b02e502de0ad80b6800f056c09e8035000d0bfe0ad803505fd049e01a815b027a049c7004305806a056c182436d806a056c1b68d2a85cf056c01a82e6832b056c01a819482f7056c01a817a81d7056c01a80ea85d7056c01a82eb1a0d0e660058398828b056c09e803502890e36174838c815b0ba4056439185d20e42183c2e9060d0c06174830087a304241e843cf82120f3a0d1c3f5034506961fa8e5f034912e60848e96896f042474c44b58ba2175406444b191f20caa1f7c3ef14fd059e0b38330804706a401181ae895b09fc68f44a78e8e1d1406644a58f6e10c219fc33f16620cea250c87110e6032224fc1bf15a6071a24ec5a71161126e61f8651187903a65fd8bfd01d2173c538449992062382104c07f0492082224bcdd11bea12566ec84939b72370a248cdf11b720df2245c2e91d7e04341f38391060211f6071838f04aa11f2240c7d10fae03221cbc45d08d21f7c0dac9b51359002e0ad83970016074c655400b8286002a084ce8d12823a3a01aca7b021200d4538853b036904f609e8a7e87eb0fd453d447d9e5e05ba20ac41514fd115e22b844288f70c5c64c44798062112423bc159035111d63c887ad069d11ce61f8129187911c6022846f806200b2236c64d0c9e2a3220bc41714e10a9e53f83ef0b2a0a9201cca73019a1514153402f805e00e4016445988b2110a223c9b5088d11ae25284a288cf016c065446385e6032a230cebf07ce1084086cecf1da208cc7588eb881e33ae476540eb81e203ac0864035836a00d4084445f9b8637620e9ccbf03a633020d5c0cb07f200cc0d54335866a29f222ac5ab0191056e631815b18c1114e7528eb8888f0a54219444599ce33ba220c159040110f64a38430886705641ef44318f260d3a199c2c10576031a0dbca7d06662cdc0db43f59cc20fd4731413d9af60fbc6be4139987e30f409c813d019510b67178e44808f011c1fe44279d52109675e8ece88470e0c0a343358f76272419a4421871a0c04071838f02f209540cd441d8f6a1e54499834e85fb0bf459883288837162408044198b0a040204fca7b136a1e7c196809f0671105e29b864b056110560eb80cd0f320d020b5ca730c9216940b54413889203ea208ca7b0a7226fc19643098b56040211eca7f14360c2205dc0b90176031a11dc23b159608f2207c1ed03d60fca206c9c3036326c44d641ab83562b140d8440b8316031a204c14d03060cc21f6ca7f0b12286c53f879f07d9101e53885910c9207c2202c0cd03ee1ec419a4403925a24bc06443ff925a0ffa200c983130a0332081c10314e10a2e53a828b03810ffe3cb836a862b0e9c18a43fd806202ec0c2802c87f7058c19843f98396073c06543f78bb604021fac8f714fd0fce16382c9018d0fc63da834e87df1e8453d43ed94fe239415243eb8d3229e21f4cea11d750e567508eb483433a4c73381a0871738f47284145828a38b21c4ce131c590e167098e26870337ac700437d9b7e37520e2cdbf1bb5067e0cf81c486f7345c69543799a2e34c21bbcceb1a010dce6758d0685cf0b9c66d417382e632da1b8cc9d196d0c160b98cb086073274658417d82fa0e2c729417d82fa0e2471f417d828a0e147144145828a0e0470a4145824e0df47014127800e0c146f64007800e0c0c6eb4007824e05140be80071b05049e0938dc0828b0dc40a2837b1a850dc61b683791a590db617f83771a310bfe17583731a050bae175837119d90bae173836d19b90b9e0ca82e7198d06560b98195196505ce0bd8173193d0a36529899a81e303c41ca410d81e230b408682ff188905ee078817b05d630ba056c0ad05190e460568390871b0e341c843e79d863b521f2cec11da90f567618ed287a73b0476943d19d363aba1e7ce9b1d590f3672e81a4879738d472543c79c66392a1e2ce351c910f0e7198e488783382471043bf9c16387a1decde11bed0eee6f18df6876f378c6fc43b38332372a092cd3702490ec669c8124875f343c69143a19a1a348a1cdcd0f1a490e666718cf68017002c6694397801633421cacc2d02f503c61ca80f118050e565ff8c1882df3ca40b7419b9e4e05ba0c8cf291e5905e67938f2c816f02dc65d4143816e32e2005c0b7001632f207fc143194102de1ca81790336064405b80ff18d90e560a18ca48727050c651416f9e5605ba071cf1d01c50a36786828c87233c2c14643139e120c4a1c7cf07062502b677180ac871b3b8405643079dbe0c1a180cedd060d0b8676c82e0834b39bc0d241a39cda))) (q (ReplayFast.packedGroup 6 0x754702442f8a7a338220ec53d19bd0c8e0ea8e068567027421b8a7b064629f404e8159086a10bc20e82b2886f10d421782b903ba05aa20ec16b083a115a191c435085e10e421b80fb0d4e29d2159c93b146a0c8c15984c507b1115e37580ee856f23d429d834a824f1fac093410f850e1a044b8409d813a2a041878435086e12cc1a8409d821e0adc04e410f821e29f221dc7bb12f50d46540835115ba05da1f1ca430075043e5408435085e10dc1e7824304f20564259816b14860f8c49487bb0ac9027621d8437086a10e42178457150205ac4948439086a10bc21b80fb14ea2a0421d83cf04f2056425981e302d6290c1f18177130e14c426380f70cfe19ec3d98331096a076406780c90b0e043c138876308f206a453d88f50f3e14ec14d809d0561043e2c38a7b11ea1e7c14d8537051e1874059810e856f10bc21a8a810ace0adc0b5456b812204522b4c14f0661159e03780730a7e29ea2b2c98712f505ae0ac84b307b1049e47385d7093100e653985cb121a05ac01c40078a7a07542a3800707020bec093447d84ca0e4423e45638a7a151c18281d305010de61bc815c85f7373c17d8dd084cb3c5c5218f1883ab29fc6fd88691bf905c66858170814307c458481d4813b29ec04e80a1167e0cda130c26504c2032a2b0c6ad031229d21fdc14f07f50cee53f886111ce0cea29eccd503ca335a256ccfd1a1212b21a9ca810a7a0d4a2afc13302290ebe7658e2b1d7239041d7440b89ae3af20c6c18d081515761bd819e84a734441298d128ab7339c13f8cef09c1156625982068aaf05641044555874a12cc219420984da08222a9c36715d20d922a8c383016a0d8a2a7c383016a0d9a2a6c54714e630a423981948a97054406a44218a8e29cc613849b03290906150824082f7151c0bd84208a8f2fec05e8bfc8a4733c468285228a8712e46ee42cf94fe23d42ca82ce88671124219453f8fba1f8c064453d95ee0b2a299c6d50dae03220bdc17b01d6126c614453192ee2cec4bc452f831a062c0ec42c594f21d74162452d82ba346c69743af84763a920bac14f07b105760be815c806b05f401a412582fa066468581251a3e0ecc69983bd02ea097c25c83c31bba06846f983d31c0e0ebc1e6419f82fa067a295c17d02e90ec60be83b08a5305f4092400782fa001a093c17d024d149e2e688eb11c1134e49d89c913590ba6758813d1d7a0ba41f38ea5079a3a7414e8ece805b0304021802c884f134c09f43bf9b86377c16e83b71c0e0efc70d83c31c5e068472283d30a0e109c1e642dd9bbe0b72292ca8110ee0c92222cd1f02e20a0c222452384fe346a257c4af01cd14864b88b4912e5147e7658ecd053a3a741ca43d19d8a3b1c4c883d088c737946f3808708c5077650381dc80f701ec0408414821f043c539451d848e081a28dc207040609c4044834a8a33092c1228a8a801f004c00781d889e3024427845178b420da2155cde50556379a28aca7d08ca012417144b781de29e20becd3d04e234ea05bc17d016e11a465a40b7816e3332234ccbf198232b456b8caa87a33b140668ec6879f11a44e48a7c83ff2b640ff427984f22a020e8ca7d00920e0c17140af83a2073454540538b0e040201dc8ad168222ba014c03b00a600a405743af9c363b3c7178ebd1c8a141c26b420d99320dc46648ccb03a632ac181404f90f60832025c04f009629ca1cdc10b022109767658306834b34441308d1283330ebc1cd8d111a26342467e8ade81d329cc61380e901d5056e0d2815a82ff06941e7415d82ba05fa0a1c143199905f605b8cce82b712dc1e8413d896e3aaa084c25d1c7a395a01ac109027a00d40ad817c832f065c09e81991b99132e0cb8dc88973065c6e3425d84ba12e20d1ce5b034511a64e5846914e910162028a7c883701b420d43f580e6251c1fa8a7a856f01bc15b447190ca132a059c0b308e112963e884a4887b1f7421e441d8fba1072289c3ef12ae056426283d88a231b5c2c483f689fb010c27e40cd8856033219fc33f14fd127e24f8a7485fb0bf453d43ff90d60ffa1b8c39306e1143e53980910231143651a83228a171e7c4da832c8a1314dc19b45079cb2068a282ca7b137214e4196450390ca2a02280c93b15010ade03588630f720ada265ca0b0da6132a076c3ab075a031a05ec0bd01da29c2208c79f0821046e53981191546046a0d0c1a1079d13fe6dd8dc289fb02cc0c2846e89f70bdc1688a8a89f30654173828103a632aa27ac25114fd013e027854d14e913c65398119154a098a014c029006e0812274ce41047712e472a825c80af007400a82a1012208ea02ac12d0ca229ca029c05300ae081201dc03b00aa081209cca7103e22c1c158401b803a006c61f8c3d027204b4538849b14e50d3e01d84e885a337941688de6856f0adc3cb834e85ef379c6f282f709d729f40b68a7a85f737945758de685a30b4417d8a7c87170e2c08444e980aa080a273c8e711c113963ea8295135907d653e87bb03e9138e094865f14e1106636885ad083104fe4e4813e883706e420d42c3858629f43ec8a7a80a30804028820689c3341468d442194e2304c2104427896e109a26fcecf06010b7616e8496836700cc0e781b28543091c15044dd9502133c0f1835a89b721d443c80c884d73b1476382d704d5129e68884a71a25) (q (ReplayFast.packedGroup 6 0x16c24041e983a616b20b0c161039101c60f4807088470afc211402980fe00a2270ccef09c20572198c1f90979063e0c781e702ca0cc2090ca73024213c2302c24702ae0a62301c9430949180653981210a1d17fe68d852a896303ac0bd8c290962304a2f8c4b90be114de4da87d513590d2653885370c960d222faca710baa17d2099c133019515365388c130a9906ae00b81aa859f2d0416741ab802a00640d545fd9be60c8a141c55d050617722c9c79f02d50dbe53e8dcf02da159a1b2c36f06fe0d922a3c46301ae0aaa23bca7b11ea14d411442c584da11da0b7c4b50589038e071816e8a8b17842b94405898a282c1a84137826e30fa13dca1b0b26151a0fdc5e104f507de53e81f7080a15140fd41a39c82068a236c4cb1bb907b623682aa816307b405845bb8b2216ea148cc3f052230f22fdcdc51b7210d221dc7970979066e51a843a82f305e40cd45f78cf625ca152c587054917d653888f50a6a040a2f9c0eb060517c66ee85ef9be610ba07ec1d901f912ae2558e168bdb3a9c75c8ed1060202b4071816f0b1e0b841198eca86e736e421a40e999ce33bc1b980e88bd71ed421e45e99c62391217ec1b7012e0bf221ac1c50b4e10d40b68dd106f90956765825489bb0e7c25984dc8bcf178c2e445dd99ce0bfc2ae827e8a53230445a43f18d5e0fc4077451f8ba2147a1d8c06901dd065e1d88196876714a40cb439987620eca0c8c5290765038e071819082f3038c0bc432386460e622ecc3231c3910be1918e1a8287050c21740b7816e10ba295cd350a551076665841c827304e453844c7898e29fa27cc86309f10ade15b8a7080f7020c03d4427899e109a20dc06908350fd603783f48b9f0e740c3844908b112c62588a7887f70eb41fd40e789de039a21ec8710879048e0198123039e00f40324287850e170226cc4d905d117264728498898729cc09184c28b8f01e405845c584da110221cc4391d8d00fe01f8133025514c64c286790a61170e54081e3047e170a14fc4b302ed0a4e14f8292866b06dc19a804b0292044a2ccc5851d9d0ba678282e886db06140c180c6833f0db40cf455195e215422c2c5991d8915ae0d08e450b09015653980550ad508fe18685c4806f08dc01b823e8b8b076407683fa8a47346c1bc444f889e148a174ce311c8a141c0ad82e9047639047118e2a866f08940ee4103820629c2197c337167e0cba2e1c4b301da05da2b9c9070ae50d0e2d28342893b3b1c1338961093911062598440884b0f4c21245c18a7e159406445bf81da0d422dec0ed02d516ee46083408b6f0a041b943c19c5639141e045af860209520d6c1af153e06b207fc0ff08390836106841c886b37c421a44b18b961dbc2d744ab9b8616ca227c5b71a350f8653a8cad03a6001a1edc9b70ece12c2189cc3f026630f212ac0ad05c2038c189819104aa05ba13ac3e1158a0f6a073c44f09560dd413a80e68b730eb4076833307f904de61e8135826a04da218c6af01de14fc218446d81b6118a050c46d014116de1418cfc86f70dec0cf42d99d8a3b1c133842b08520b622b7c2df0add0fee0c183fa8b6b09f408943cd847604f41afcebd079a0f9c7528e9d053a0d7a1eec13d1d790dee2cb837a87af0f7457b83d6819b264406645a3993229d465681d30b4516ce6ec85a681d309fc68d40b381d205ec0598c108b6334cc29545af8d9a1d741a3455982b215622d6ccc90839169e6f784348b470c0c140459f83ce07a406345798faa15e211ccad9047116662bd8ec68783141c7208598840b37cc1e183230342386c1e98e2f0781080e1018ac3040916761408cf08b3706d44d6829507b1166611d82e88b2f0a041bb458f862609522c6c3770ab913666f784351c2d0bce6f282f31bcd12462488434898f281c26343c189b20f022c1c4d71e0a160a2c5ce2b09d10576697815c84170a8410545858a0e0f4c26b85839d7a0d7e767830108f904de09b8a8a84b7250449d825a804b073c012835e8b030a4408a44af925206d2137c26f095d15f61e984d7084b10941e0457b885210ac0654579925227240da45778bc224242b94575927a12922b6c79f136a15b21fdc1eb07f515ce47287df11c115c606485118b5614422b7cdb9000d130649d8a35098115b6339895c8acf0df41c045658f2612f22a3c8c1067d13462688a7284af344412b8d1281230244065433182a20cc229ec09500751276460849c8a3f1b7c28f43f1855e0fc228fc5ad00a50fc63cb893307e113e63cb83f0865b23d43cf832c83bb21940ee44919ba237146ec849080132444004412790c2049a263c79f0549098668882611a25122e0a6833085630564132413982720ac429d81a888d71324235443993122634546410f821e032204ec09d14f10efe3dd890d0b5e290401d438f9d623ae428f42b3871e0952132c4c5140e0f6204ec09d10ca0aca0eac1d504ca0efa174c26505d110de29e854709f100d60ea85470a7a00d2092c1d504ca04921e6c26509150f0613283cc870307541c0439983aa0f0212fc1d504bd05ce2a3817285ff151c29e82fe860b151c182436d8a8e14f41b642e78a8e14f417341958a8e0652075c54701d50a0629e828085d714f42a382ea82fb14f41cc400b8a7a002c6718cf8828b075429e854702fa0512071c26501c509561328254886b) (ReplayFast.packedGroup 6 0x49c7268a8114fe078c7828a7b1b721f542858e9d09ba15642ab8eb11c1a09341a183d10ad503860ae85b1032e132c53f8a8103c63c1453d8db90faa12cc2858e9d02b213742ac855708c23ac47118e0d049a03840938251068639341e881d51dae11241d281a90a5e0a7a072ca7f0bf2052c0724209950213dc0f1817706aa14bc10a81d8829715b453d40e594fa0e0c54080b514f21d7453f827f19fa339c0be83a10c421d8c64c84bb016e33d42568d270b62065c2ad815d09960edc6e88ddd092e0c8c0f18e4d1b72370c6ec8423061a2bc47118e0d0966094421783c302962a040f180e508c1052e1b182bf06663b5c0a6814b0412137423184d8884737446938cfd0c4229e43ae855b02ba29f46dc8dc31bb209fc673817d07421d8c64c84bb016e33d425685b1032e132c1db8ddd092e0c8c540875d14fe108c76b8e4d03c63c142e2814d041212cc0a584dd1c1a118c75885a70799171654084f103c60ccc2a780e50b890bc617882128c43188407f86a714f1142e2858a7a8c431d8c53c42a394fa0e0c151425994fa074415f83830092018412c431794ea32ac18b86168c3f0bac2d842ef8fba0bba30ec3a50b25041e0838a74877712cc1cf8354876f0edc1dd82fb1bb9043e3ea87bb0982043a30dc4cd050d0c0e0bd830289a301241c184d0856b29d40b482b4840b12e41de8ddd04be081230cc3f3028d139e43084e68c2f32d42d64615946a21944fc46139a12347a2d9ca7d1b9e05b42d945158b2a1872083c15f0396041a192c32515010856245814d04290a8e53e82a30a2916464c2892912e903f607e8a808813058c204410f9482133408743438b220d0a196c32d14f5182e53e8dd108c60ef2292ca810dd2149228eca810dd6182a004ca3b0eee271c004431186222a021cdc3cf0735055e0ab851c8c23019c223455f94e600f42af430990fa0c2219dc8bf06750a4e14b82928687192446083428c072194434829e8bef04e453d45ed8fc614d428544b18b56014a0b3ca8112760dca0a8c15102cd129e34f8a78871f0f9c1c742578962168a001c25700050d4e0a880130b3e12cc0284253948628d41a94229845229ea001c4a70006094c06545e7932217da260c93d098109de0258045008609dc53a410794ea041c55381c6862324c4188456983f21492188ca09062113f616482c707e605942b4445b859213f2228c45108b62a2a07dc2bd01f517261dc81d88ad3031c18a85688b8f019c2194133987e04cc61e43cd9c4609441e642399392066a11bc239046d01a6035806901dd0c9651a837316560c922e0ca4304f10cae47a8a15137a1d94195459387de164a2ddc155039606b22dac02f018d16be5408221057111660c38458853f0a7c540427784ee29f20a1c143197e02dc25d8c9915aa3302099c6510265168643385e68aff06e42e045738d4e29e2173c38302921eec10e428185ce0a022b8c0ef14f1021e0438a7c866315c4540406f80de0cc20b7c16f14f115b643085728acb286c2b643b180d60ec2026c9030099154e03480ee8243048453942ef925a0bba21cc43914f50ed643085c8831f0ed40c7454b8b7629fa13dc27b14fd0e3e2f6838e8983218c2b2432790ca1302188ca81064e2d1c188454593ee2a0228fc0f90c2114461d4854a808f0b04023450d90e2180a278c1e10b8d0f6e50283da89bb137454044cd90ce147a1f4c8670a2107a61f481e886e71434540428980d601cc5408a35051106c64e081b0827307c41388138835f030c2bb402387be008c0d741018afe0402176c37314f5084653e8211154e0bb2233c3a5082501360a4890d009a154a011c02308cd074653e82bf08ba074225eca7307060124015444f90c215120d3c26d02b20b1456781a6888b2b3c0df43e98b5a0c5c106436b8d5229e206fc93f1396037a177c79509790a06140815c8533163c1c783e909e20b82134c4cd04c5048613e812084270bbc28c42078bca178c0fc80c904260daa0e4c15f039105d6224817482a709a4103402984da0a84014815305310e3e7588ea71d720e3c76885ae879b10bc7178e450786141c0ad8e171c5639041e641e9872629d46568cb503d10bae67784ad1a161112140c17b072632d42d68cf105d6113c140447d860211f2284ca8109660e7c0bb4439908214220cfccfd033d0e1e21c8ec486ff29cc04985b486d301e423040af870e0dfc057428f94e223d414740a5814a0da21b7cdb906dd04062d0810087db29fc43783ec8c23025431a81128c172a0443b82b88c1329f43ea89c90c1114965408a350a4911e6136847887c71eec1f1460994fa1eec486834c8c0f29ec3ea82950892134a302cc1314e229cc61484730bb916366738cfd04fe1632140c17b072632d42d68303050203a467382ff04fe0de22e4c7d30b9117ee302802888c30564230456b9c4609442b5442389ee108a143c1b9050d1576142806105c50bd612f83c285e70a8417a85188393061c1fc81c8810f169c2fd82f3010e09842ae443b925a10ea2b8c59f053d104653d88f5082229ea111c7bd0f760742014c2a10052032a099ca7300aa04ca10ac2150446081a2a5c1df0a9508a647a8539045104ee150813b0a3106f613e81bc8ad7370c16e8ddf085e0edc7178323079615aa278c2331d95120636c81dc80b706e42b8405980b2)))) (q (q (ReplayFast.packedGroup 6 0xa0e0bd839281d703ac1b84275830e13f2135c569150109a63e985a0807b272c01e40dd81ba29ea12bc4d114e5077e1dd8a8082a3077c0a84087810e29ea074c18301d101be433851680d701ac037424b8b521b7c1fb424983be1022103c7dd098107ee035855283d3218c21d41978fa6239406181fa82eb349c0bd8393016e29cc614815708e607a40ba83b30b62065c103843707d63262106c7d30931081e6568a7514e630a42398562835332b40a180ff02ea349c1d985b10352095c0cb41f990fa10620d6c199035906fe2d883b2835b187c1d941a999ea12b20cfc0eb0725065e67a8cf102e1062e67e827f0c2505d60058cf50331055e5398c2908e605ca0a6c4c509661512010c0210195042e4e484ae81d305941b040bd85fe067a051c36f14f5022e539838304290166156857b047100f608583cf14ea06fc567839a80470fec199400d801a29c42e8802310f603ba011c00d14e217442ea81f914fe03bc3dc843114f5003601e84f7001a29f415f83a50d4e104c53a400d8d3e028c01e8449074a13dc00680bd0116052453f80e900b212cc19380230b8e05aa051c86514fd022e35787bb146a22b405182af0f7628d4456803d074a272435784f7001a0164259814d01160afc209408b814606a41a68a730116116c064800107ea05d4063414d8d4e29d2074c18b0a5e1862011c26d02b211241d2847900460d4c0ec8618817b1abc26a8207097e29fa02cc75303ba29fa01ec03d0d4e29d201ec69f00b229f401e87d514f500f62b08a7b00b229f4303800d007a03b401882c4807b24ec51a805914fa27243a986af00d208844fc84d30c0e16ec25987bb035a29cc00680bd04fa0fec01e8607029a29fc30882b0807b023c025803d0086087406381490c02032c14b82b114fd023e095814904d101660d68c2901d60e4c05b869f041a33d435385a319e205c400581991a4e16c40cb8a73050636e425c83b714f6092c024826b001a16e41c18e4d1d3a24ec51a87530d5e023c11089f9098a32b42b081d319323b5c71180bd14fe383412883270afe097c1e180e90ba206840ae86051b860b7421a842f1c2e38bc7158e451c82141c11d84d71d4a3afc08683e70602055c056838b01c60e142c782e100b20b0c0f1824908c2034408b405994e6012402c827514e60f24033814d022d09d67628ecb1d723ac4039405982b21314539893b04ea0ac42cd8607079e374402c837d0702118c09042838d5e023c49d85e314fe15fc53d426b8ea6077453f419f8506067a125c6a714e906b60d68a7a84930d9c2468362835b177c2ed86af050e29fa006ca7f00220034259859f03590856539804906fd083e008800d0b3e0da2104c32f14f506b61938368835318ac314834c82ef11240d641579d3a3a940868301015a0a64071414d8b7606ea0a5c0e1004503ee2528a7e81c3019c1ec407394ea11940b480e104fa0124222406f80e6088403740ab925a13e405584a481cb29f453d884105f900860108027022d038653a804908ca0ad2059c0b30419037647a8438808b38340708c1102f60e4c05b800b0c4233d40cc84ad19fa29e43ae855b0a56065c06e8a8101ca011453f8d2702ba132c1db825f15e213bc27981e301f63b5c3b18f0504e2156426e824504963ac427d814b0f76243435886af03720a1c0d485ab07c6096a0a5cdbb1b860b741e685a7038a163435385a2823f16ac14340fb89ee2a0206ec045121a2a040f1814b14ea047c06e8a7f074a1124259827902ee0f8c186863301f6182453d411f81c230440bd8393016e002c3108cf5033212b467e8a790eba156c295819704fe339c3b1814b0b460ddc1bc84cb076e047c02280e504e229fc76b8eb11c462a040f18f0504a2349c2c68dc505ba0c8c1e18e0d085e38bc722850702b612cc2ac815900a209341a183d1084a135c74e857914f5052e3538a78823f2a0426781e307750446222811081bb078c0a683b901a9011653f8dd10c420384608817b072602dc67a84ad19fa29e43ae855b0a5636e425c8ddd001606640cb81d51c46039454087650eb21d8c1388251008a13dc27984ef1a4e057424b83230786137406e404594f623d453e8a79162e0e0c070875d1502078c13881571dae0e94259855904f20a7c1048219041e14bc0608045023e19440a5415794f2094471180e515021d740f18cfd0c42156c0708c1102f60e4c05b8cf5095a002c0cc827102ae133c1dd40dd9ba2370c6ec8ddd092e2a040f18f051d62002406e821505ee0b4428c8558842b3b5c2d385d91c5e3914283815b07a60e3407182b306023b3c75e813d047639043538e2b0b4638642c6856682af349c0ab4201889218720abc52b032e07546e88db9097237740ae849706460f0c6e18dd914fa2a040f184b30ab2055c12484630b4e17641748e171c1907561db8db9097103760f1838701ba1564122826a83532c5c218874b0961052e2248159040202242fb40e594f2393407287df14f501861e789cb1392042c14582e314ea0a1403083f881cb241c53d852710ea21e407740e181ca349c67e862114f21d742ad8763193212ec05b8cf5095a09fc673817d07421834307827101c22a0430780e514f213dc76b875d04e229fc13f8cfd19ce05f41d086210ec6326425d80b719ea12b469385b1032e156c0ae84cb0c1a) (q (ReplayFast.packedGroup 6 0xc0a041c3330b6901de689824d1a21007e00f801d06d101d603a80770555020604080830555005e00a801706d103a654086d90621026e6dc82ed038a0b8a046c08d03c5025e2838f050af9023653d8a7f0f3e03a42bc8a7d136a29c4046809714e61abc0a7408d94fe02340824097812e026c1c180b501fa0824161831c829f15041c041058d5e286c4948105050e10040fc856503ad04160dc827a81d303a45388a7f020a014c53e87bb0096071c1d2823f01ce094c23589c90faa148407b86c1029e29f405587bb0a922c341f48393080614c40fb85a50645053e539827d016a053c0888365039a1142082ca7f020a0ffc1f680ee820b014c53e40fd81360ca2074ca71040a29fc10f84cf073e04140748a7d01fa05a40de827d037e14dc13a85ce81fb29cc1f483f081d303a41cf8047090203f210fc4cf128224c410b420594e2081402580e903b2011c0e3857914f9081653f8509126211c20fcc58910ce0cfa0e4c4d50769071e16483fc837f012c1e786c5022106b60d68a7b14fe174410380ee835b29fc53d80370eba081c1a386d701dd040e54082b910fa040a0d4c2c908b600b4118821f0695057e65a8354829f012c07b86c1093d040e540893b051203ba054c7bb139225ec054813e81ab053c06a40039d3a388c706828302f60cbc2d881bf0562097c1e181a119fa3ac404c800305b2341418982968203011c11f4099865e06fc2d88204810b0fec1bf80c680b307240654053857e13dc23340378e9e00da027ca730642022c0634037806e023402c4037809e13dc01b8a7f064e137201bca7b00a6272401b808514fd00de02586c314f6014c02786af011a00dc7828751041a39346938cad070e067c65a8355055e074c34f8c990be616740b885b1035215e474e8eb11dae388c67e8d0506d60b1453f88f504a202640dc82870202099c706825f078606841e9847d1d9e3af426b85071c8a38bc17d8db91b8500de35781890ea2123c241893b044200da027c04f011a016635785ae809f013c1d286af009e0624046875114f61d7453f859511ea0c9c14380d307f60e841f9815f047d013e357808d14fe06e453d88f50b2a0b3c153894100a61f540c4875101f21d7402589c9050e0e041bc89ad01a629cc04a83fb075603b4190811d02be008c19a87ff035a040a01bc3db0faa103407c82390af2272451a814113f203dc4ff81c7006e1da43b881f90ae21c540278a8c806f073c05480f7006e0cf41fc80590d1600141468998859f023435785ae854f29ec53f83270d5e02340dc88f50b2a06243a880530eba0e841c0837914e6025411f815f01820d1418c4085821e1754042426394fe23d41f782cf054d06b6094837a810b27243dd80f900961dbc520810f14e602142fa80b506f604a40958263029214f20afc04b07fa0adc0f8802d073503162eb81ac80a71abc0468a7b00a60e0453f4053876e2a04062805306ae29f4011405394fa29ec5398383076e2a040628af103121abc04687510d8603e4025815f016a02fc0608a7f11ea0a1c0dc8053063e025402a855f01da0fec1dd40238116008a1ddc31b01960a4c190415f94fa29ec53983830d5e02343a8804b0a3e29fc14381b900a50316357808d14f603141c08a7e818b29cc06280c1017e0edc540823f01da0e82062ca7d14f629cc1c1804b0a3e1abc046875114fe106c143402194e60f3c01e855d050a057c010404f8f72031402743b7864e29fa1d9c46d05f90dde6e182fa80073ac47068e9d1c46150c2f78e2f1c8a0ddc28385a709ae37642128dc31d8a3b1c2968429131e000a1d0c4b306a10e6e3118a728727152402d438f8b3a16da1c3cc290c72309a1c0c3e9050d0de63a8857506f10df600d836885f70ad417d437b91ea08d2106c4db0419026604c809704690de6077874f00a506b643b820c831b031c0c68478802706b46558a75184e29c4608849b060a004a1bbca7f1c1a094470b83c0804300ac010437199fa09fc1bd42fd892a0bf21b7c27f09c10dae13f852c82ff37146e884911bb2385c1718e31079605fc1288e44846b1d7428a422d845a08d408941b3830e06ca062c0c511610836475820c8653025c194416b889205aa120c13d1d7a0e3a048c0910481064e0c9836b14e907be47a84c6802716746608cbf14e6309c0f7801285570aac53d436988c613aa170c5fd05ca0b821b3c14d06d106b665581ac85f717bc17e82e585f63762079c0f315ce0b92154ca730706130a151c41f0301004e2ce847b052d004653e801300220ccc15140c394fe030c15443399042205c19c42318a7629ea0bdc17b0b5a107423483028223044453a422b845608c40e343639486133c4bd43618b6e14b413f435f94e6309c24d830486ab074c2d64353827a0d7a050c0a114e10be60e9859685e71694294421384260be4150421384260bca197c2ad09590c8e486803a862f174c02942739516146413942ff99fa09fc68285fe81d703ac2d6841d08d217ca0d6c19f196a107418b8c990be505f60be81ac837f002c1568199095a06fa0b9c19f02e50bf66fa842e85c737d42ec42e19bea0c8a16ecdf30bb10b1626583b6856b132c6ef42b189720eda0aecd1d02b9050e0a18cf2855f050c67a40b7816e33ca156c0b719e9002e05b800a853310dc1bb4297886e33c20bdc17b06e1) (ReplayFast.packedGroup 6 0x3ba0a0cdd11b72370c6ec8cad18220c6c0a04115859a0d3c08a412b885604aa0a4c86506e503ce71580f2801702dc00540d79d623a741d9842d0a0e102c1f28a81096602b407480d701c601440b9410d89ea02b2028c3d104ce01441388348820b383c74e84f5078a0684080ce9d0bd20e2428384e908163a941f2810d020103ce0d180f281b730a45398ce71b72370c6ec809b020a17740a485a7187e30f406d84e3055502b674e83b31b8610b46ec8507015a102c75283e509d203a471580e31c2e03642d38301002e16620b8c9910a8d05266dc8dc31bb20502096ce2b09ea17a40b8403f825a00fc06540759b7230441818eb11d3a339c67e837105da052470b801700ea38ac16c84e902f105267588e9d038a06947588e9d182229c40e285a71c2e38ac2748ea51d7204340728ecb02923b1c1c58991131e07d41c241a58b4e3b140f4414185da169c1be80bc825b29cc096850e8123339c6088a710ace001c04080db034a15ba002c31305be0014048407d80fa07b2066c93b0282066c07b842b019a0054048407d80fa0b7a104c9fd0675001e6738567003e005c1b48261000d08162f782fd003e005c130852c81e70f1427481a101e5001e00d800683f330441af8a7083ef30fc61e801b0cbe07b201ac035048107d616f8006825f3a7470683b31c2e047471581a10246141c09784e909e907be24982e08303032453c40df837a3832064c6a714e901ee53d89d114e223d43528a8109ee0e940f182790486180c52185750f76037c064858700f6155410085e7053504f62ff827e8263161c184412b848e0602079cea501e5049653d879f137e08a208cc92b026103ce095813d0249009e01380f28203046408041718a0e102c1e284e903423a941f28eb91da205c20f5c40b1d9e0c041e284e903423a9409e8eb904a907a67678e17075e03920ebced70601039618380e483930af420941799d4a3b3c75c825d01cb03940bc415785ba04140b684fe825f3a740ab40ad9d3a02b2001ca7f000604bc2278a7a825f000c53f81c914e609f412b8a7b012a081c09780ee839329f43578a7b038f081c0e4416194e602d41544155823a068471581230a0e102c1f280e901c6036427a8154829f0fe40b080ca824b04640a741018202038a056c125021a0c0406c80ad01c506ee0e9861682e303a40b8417981b205e20d4c11d1c560684091819e8157074c055419f87a6141c2c141998bae08320abcea502ad025e1e1842d0342025a0b8c17102f105d64868455049d05ce26f80d882e30c0406c41579d3a0494086830101b205e4056c0ad02530f9409482331d61055627483011d4a04320a8cea50249053e0718ecf02030c0408041099c8204220a4c3951d9904f609e83d4825704f475f412989ae0f52092c4d71d7d048e7188e46823b38bc1e3400b8016066208ccf030719040678182b281d33c141c640e59e0a0e4206ccf050565035636b81c681a307bc53f409d85e2084a009c01314e50266437831681171a9c53c405b87460542001c00315021b6415c887d12760a24077404d921a0f8a001c00314fe0fa453d820701dd000e53d8a7304fa02d400182a900920e0c095808b0046040402385b90a9e021406880d9052606ec0aa803783c612cc105400394fe081c3578003096a03bc47a85950eba29f43dd89c90faa29cc13e80b50dae219c0e38347012a00dc02d8335069a04a445382350ff60d02001c04d14e629fc00184f71b7230a40cf8a7d0d3e326407582ad1dae349c0e9816d1b9e0c9c782847304a2393474e8c13052e05d40b883bd0b62150c2fe84dd1d62388c1e181a11c1a06f47178e450a0e0d4c11d8e411c56385c2d98dc305021a9c65640039a4e013453e89c90faa29fc1938a73185236e40018099150229fc2ca84f7074a11240c3875d040e075c221809d04c6101411f81a90d5e12d204cc1ad1dae38340fd81b71082210c09182d90d3e13746e78a7d02da067c64c80eb1e0a09447268e9d1d62043c7118098800729cc53f832700060e9422d823f09660d42001cc1314e629fc193869f00060a540d38031047e13c42e140039852067c0ab835514e611cc34f8c99052e3b5c156804d1b72349c53e89c902da1f546e78a7f064e3c1400582511c9a3a7407289ad1282383413f81e309ba085c3018eb11486388c001849d024902c622483f308b1016e539811d0236012c173404d94fe02c40268a7b040e1f7c3f186af00b502ae0b985ac80b703a402d80ab14e5013653e804d0af229ea010c9c914e609f41c18049004102c653f81e9016202d453983e901dd02c602680b114fe29ec2bc84af0d5e1ac41c08a7304fa0e0c024803d0042058c0df40b1809a29f42bc8a7a81570b0c53d87e30a7e06e42c4823d0aa2153a049c929135e27044d6408d94f636e40a7404d809a13dc074404d83ee29ec0268a7314fa1eec4e48093011a03a2049ca7d121a0872026c0e9074a01340498a7b011a013422d8a7f015603544e481d905ce051c1f680ee8127104c53e404d88b609f405a82bf14fa023406a83f303b2024c05881f50292243402680d1023102360d6808c81ab07ac06a41f780a603a20ebca8109ee0e94164840f047e0a7a0e3c5d1083506fe15d82c1009d06f66dc8a7b14fa373c0b685f0829f370c2d9410585ba0b9417140fd995a))) (q (q (ReplayFast.packedGroup 6 0xac4047825f069e01d4003869f193101f60078a8109660d4203dc18104fa074c0ac8a7b19ce304453885b305da01241c18371032a04dc22683d907be019c20f813280eb3ac46dc8a7b1d3a370c1bb80970046161404185b2804f3a745388181000229ec0078a7f150213dc1d284490faa164c06e8a79024e39340b680531b9e30441418ce7001636e46938191077a02dc47a8505193205ec17585b10a8617f406f8251078a06844e481d318523ac47068e23085a141c20583e5004e33f413f807b000e32b46e18074804f29ec0fd810e801f29cc53d8001030229c401389c9127629e403484e503121abc0ac8a7f11ea143425080ef044a12d42c38139014a29ec3ea80690a1a089435784b501de0b542c384a111ea272449d84e5135a09f451a813f01521854007810305a6105424385130871016e0ac81cb0255009e53c8a7b000229fc013850d00b607ec112405b90ca0ae2013ca7303020004303815904fa29c453d8a7f11ea12cc1d2886503c608042aa83d91392019c013854b0199009e53c84cd14f614342b8401187c23862000c0110002137200dcdd11b72001c6e18dd91852339c608808700fa006c14c401194fe004453c8a7114f6081c01f40118302000453f8a7b00b629f42328a730092073c05f80110182062453e8a73070600440248a7908ca020c04580d30d4e03bc0e1843d044e1ef4013811a80b70604000805a817f060c05f405b831229cc00880c100b609f453e8a730706012423284bd029e15740df40c18642060c02d40818526032a03ecce7182205ec6778d051b7229ec53e8a710042169c14c808100f9022e04581c0817f059404581c2815b03f41b840258692105c138802480bb388c74e84f500b9008e74e8eb10045026653888f505ee0b440f6827304e2101a042c6a714f101be5388207007d017e12281528003000402f8a8103c5017e00081e514f224ec0f1800f051221f4077402581121102000cdb914f600046e88a7d03023a74608828319ce002c05b8a7100be2a0453c85cb02b2014c76b8a7f11ea094410380631c9a349c0c8806f193205ec67782eb0b62075413f80251c460f0c0d08085099a03ba042ccfd1a0a14b406b8e0c80df1a7c53c40638b9a15b202fca7b000229c453f8a79040e00fe2e586b101de0894098402f99ce169c176801f03b60dc2012c25f1c19008e70b812c804337440ae845f010d001e6738c29004900067068dd11b7209fc0038a810046349c6738c29005e32640758cef030229f45398049070629e41fd81bf0002085401f8cfd1a0a14b471184b302b2078c13e811518220a0c05b82eb0b62150c005819103aa008472684f71dae3ac474e825f040a04740d0810c807f29cc13e81131502078c259822d04360d6c2ac83ab0d4e03b41b6822b033a00b2000c18114fa29cc0248007150212cc0ac838303c609f408a83fb04fe37446dc80231a4e30441418ce7016e30a40178c9901d60bac2d88543001606440ea8cef0042393427b8ed714f23ac474e8a71064200047118a7f04a200fc67e8d050a5a07bc1e181a1015a383201fc4cd01dd00be34f8a78804329ec0038a81004613dc57884f309de29e453e8a73070612cc0c08a710bae23ac1ac835d0fbe056401f8185005a00bc11881e300420c6428d82190542027412d8211135a018c02f829507ad00fe53c8a7b000e2a04011815906ba0d6453888eb0bae2bc427984ef14fa29cc1c184b30302012413e81e3010a045c25e811307560d6c14984c9045e08641fc8559040609c404481f1007e0a8c09a4023817e001c540818114fa008c53e8181000e2a04080805314f629fc10382511b72349c76b8c9914f229c40378a71030229cc0608185005a08c453e8a7b14fe081c05f8a7907060c640778095051e1d2c04c406f9c9a388c0378cfd099a03ba060c0bf000e060453e8a73070608542e140bf800e29cc0c080c1017e170a080c69f14f101be608828319ce002c0c880b7185203ac17585b103aa383412f8dd10a8633bc0038d05040a00946e18dd91d62374453e8e9d012e04bc7628ec70b4e10ac0b8402b99ce00aa02ec42d0b0a067a015c5b7027900960758cef1a0a14b403b400f83ca078c15c4007830206240c08a7d14f2074c0078c110506339c05b81730316002c6dc839914f629cc13e827f19fa01246148eb11ba23a740128ed70d4e32b418d815f19de341417f82b10a861a7c64c83030b2e148c0f78d270282036c1b880071c3200ac53f851d040e03ba015ce4d005638340bf8251020100ae70c8eb10209009649d818114fa0564539827d00921174224851107060afc12c81d1050a129c012805900560c841d3805d14fe09940a4400f830206246e88db902e630441418ce7016e062c0c08c2914fa29e453d8a710966078c02986a7195a057c67782ff0a8633f46828ed714e601240ac827d001a0e0c08a83fb03a6002c1cc827f1d623a7418d83690c1617f40df8d270a5a1a7c64c86b10d5e0c0c0a080db06e2159c70c800f127629c40298a73001a0e0c1fd8159037e018435886af044209f402488eb0fbe23840d889ad120a26dc14a8a7f040e0a1c11282d50b0e025409c82090b01003e7268a7f040e0a1c128822500de0b542f483d1012a141c08981eb064205141d5800f052604ca0b9ca7114f629e453f84cd040e) (ReplayFast.packedGroup 6 0x266dc8c110506339c00580b70046062c1cc827f19fa29e453d802514fe3834128800914e6003422782ff1a0a3934158825f00561a9c53c402b94ea32b40e98d2703f214b41b88dc306ee0bb41e28e1705d2014c76b400994fe09445388a7b11ea38340128db918220a0c673800b016e008c0c5839904fe33f40008a7900563b5c2bc8dd1006a074c69385b10562150c12f86a7195a06ec6778d050a5a08146e183c51bb200e4024827d14f629fc47a879f125226d42eb87df072e218427382db0d5e002404f81110a96034c2c380f702c60ccc20a80c3044622942c840399c9a0ba470b80210b4e165c00f8017054207dc1818305193230a429c84b302b2172c28d403594f21a9c53a402b80a629e43538a74804b29e453d800114e229fc47a82070bda0cda011ca7914f629c453f84cd040e03ba009ca7f10ca0342008ce171c56048c0d1815b070a042401a400f80ee14b2006ca7114e6126c6138c1119de02ac009400781ca3ac414e80f0800b07e417c4001800a13740008a7914fe29ec0038a710bd600fa003c007000a1372004c20701dd001e0008a79001229fc34f8c99001a0604002800f1c4633f41288a7114f6031472681d31dae08cc74e8c111a4e001c3538db90506339c00580b703160e640bd8cef05fe0ac46e182b505c229cc65680730606373c046837101b6028c2168e1901e500360c0800514e6003c13e816914f6000453f85eb14e229e42678237012a01a400680ef044a0b52007ca7b000229fc2f58a7114f213340774009800a06040048a81031e0e7427b85cf01620b1c164830d0661002653c8181000229fc0028a7b10ca17ac00482b903f60892004c39d031e13dc05880d3096d001653d8a71000a008c540802511ea29e42e58009080e09c40f18559049a0d0a004cdb918220a0c673800b016e060453880050936002461380ab05d60e640118a811a4e16c41588cef14f6009447a8001001e29e40e9869f193210841b08dc3056a0b84358802b1c9a05642e584b31dae3ac474e803919fa0dc413f81e3086a026c0288e2303521a9c008403994e229ec012800114f22724358810e80571abc0d740259c1e36e4608828319ce002c05b818114e2001424d8009184e02ac175839919de000453d800f004629e434f8c990842074c01582b104be1ac476b8eb11d3a1abc69383611b860ddc71181991c9a055470b82ed017a15cc6564023801e24ec0008a7b0faa2724004800514e229e42e586b1135a1abc48687bb146a066c0548175044211d403580a7007220043a48348801f001453d800114fe003c53f800514f601bc53c400f950213dc53c890d0f76170401d85ab0d621abc143400994f20024540800514f601bc53f4009800a3ac46dc8a7b0002060474e8c110506339c00580b714e2003c53c85cb1c4624343dd802319fa062c13f81e3073200241878af1061a0c2c53f8e0d05e615dc47a82511c9a00941fd823f06da099c69385b10562097c02183fb074a09e40e4804d0c661822021ced7012e06f41bb83330a5a341467781bb01661a6c6564009800229ec0078a79000a008c0048a710d621f544e487bb121a388c2e584b3004e3b5c02d8941135a26e44db89b11932011469386af041a393402182870b56161c0fe80a080b712cc0138ed714e2001453d80010d62078c3dd8e230b960d6c52186af0d3e08346938c991c9a010c08f8322808736e4608828319ce002c05b818b073216c4158827f19fa05ec6778d050a5a370c15a82e10302074c7588e9d1c1e0ddc0aa8e1705da0214056402789ee0e941a84023800200141df8a7e801f001453d800114f224ec35886af02ea088407d40059d6236e453d800103023a74608828319ce002c05b8a7114e630a40078a8114f2009c76b89c90faa074c693819114fe010c4a089ad137232640bd8cef05d616c4158800509121a9c23f86af195a1ac418183611b860ad41708e2304a2049c30d83c31c9a33f402b8371034209fc21a809b02aa017470c831307c10016608828319ce002c6dc8a73001e2a040c08d27032202dc53d8027000227243ea8a79008625044d689b9193205ec17585b105620eac1d6832114fe3b5c5388251024e3934711807b19fa078c0038dc3056a0b84002830d090a38341b6805700e9001653f8e2318220a0c673800b1b7229cc0078a810302349c0c880b714f6009c00089c90faa29e40218941135a26e464c817b05d616c4158807b19fa001c6e182b505c2078c13e8a71024e39343dd81d31dae12cc61482cb04a6109c1b180a901ee016c002819506e210d404d80231c1901ee538800114f629e453f89c903f6043a021ca7f1b7229cc0078a811a4e000453c84b3185229c402184f309de1a7c64c807b14f62724358810e80f733f40f1800706b6370c264807b1d3a29c4013800114e6003c53c8a7f024e39341288e2318220a0c673800b1b72349c0c880b70d3e32640bd82eb0b620ac40038dc3056a0b841e181a104fe3b5c6148eb102ae10b40aa85071c32102c1f280e901c603641808ecf05ae04dc35383e08087388c538802703020004539800f14f229fc0938e4d04a21eec608828319ce002c6dc8a811a4e06440ac8ed7096602dc03e830f061a0c2c706836d008629ec4e483b1021d010e67e818b04fa085c0f183fb047e16c452183210086)) (q (ReplayFast.packedGroup 6 0x118200ac00303c609b400a4019800600840238038802b1564015809d0032010400a81cf0066113409d806480371a9c53c4017803e005c0144011830e0042004ccfd06dd0016000800508b6061c004803b03b217240b1848a8013001400484f70002006c0a38001008a0014016818709ee078c01380af02b205da004c02300120fca002ca73000a0b2401f804314fe13dc04a890d07c610fc01a404380860fcc0044005809200fc002402d80020dd4016404994e629ec000804707fa012c30440458d3e29e2021c001017201c201fc5c903b20922015c001000600aa012c4f70049008e0118000805b13b4016403d81ce000200ec4ab003900ee0f381d8802732b453a800319ce050a003c013000100160038004801b001c0064039800e170a01bc00709b900d600380f4806321cc540402f8dd62a02004c3b90491001e53d8007005e1f5453c800109a60024353869f052a29d42b085bb00060084259826d02b200540d3803101da16f42238067019601fc01b402f805e29f453c80010d4e29d401a802b808e09b40f184b30bf600841fd823f01da00aa01ac03514f21a9c53a800104da15840d540358d3e29e2017ca7900061a9c53a401d9c4609442c540158066069a003c01514fe29e453d80070d620cda00aca79002a1a9c53a4015805e000c25981e3003a000400a826d0bf500be0c983a514f212cc34f8011800209b40084023861a13c200dca790036008c53a402d889609ba00dca7b005a29fc00d81e303ca0ed413485e504d500b60008a7f005e113c53d401b805a006c25984c514fe21840b3402d805a29ec53f83ff04d203ba016c001005a00be53e845d14e6058405a8259009209f40908058805b178453d856d14fd006e000800304da006c0ac8449036617ea00dc01b074a29e44a08525003600bc0c9800105920e9c1d480bb08de29e40168a7d14f6033c13b8a73032e29fa00dc01b006a131453f886102cd00d6224815901c210ca017c00112820e9418a8a8103c228d443b832506cd00b60c9804708f21a6453a402b818e0ccc1494027895213241d284a2804b0e9415f84128007000c00040238d4e29e2010c4b3041d006e2aa806702d5000e0018a78800b12cc002401394f2000c3538a74802311240ac814b0865003e1c7836a801b141c0ad80131d3a0544094800d01c60364007801104663ac4229401387ba0f9400680e301b20a7400740119da2075a007cecf03ad003676b80e8800b009c54040018002078c53c800103ca040a000c001000a29e454086d902050006000800514f200343588a8102321abc110400d800a29e40008a8114f61ac4374822504420bba005ca81146a24ac50388650a89001e43d82ee800b29e4353800714fa29ec3ea8a71000a29e453a87bb13921abc0d681fb036e087453f8a710eba165447a828703720a3c06a87fb114e0d02004c7d50215001e53c8005000e0c9c53f400794e229ec0028a7914fe17d43ae88f50b2a081c299800714e60e0c0058af1001201b406985d101aa05bc18f82b7068e02542b08a7501f20fec2af81bf009200b4083805501da0204027400b94e21d7410385f50a66001c5398595001201b406985d102de0adc53a84b303120fec0df802d047e16fa004c20701dd001e1f480ee800b001c000800514fa13dc2bc8a7a800b388c0108a79000a29cc0248c2914fe09445388a7b11ea00043cf8e0d136a001c608828319ce002c05b8db9125213dc1c186b10056349c76b8dd103220024758829d0d4e081c19b8cad037633bc17585b10562150c12f83c3001a1f7c726827d001e29fc10384cd01dd003e67e8d05001e08146e1842d1bb2141c0ad83d301d2038c06c83011d9e0f7427484b302b238ac08a8e170b4e00bc0fb8304801b29fc1288e0d18220a0c673800b1b72001c5388a7b1a4e064405b8001125226d427b800509e613bc00486a7195a06ec17585b10562097c1e1879f11ea00ac6e8854319de081c7588ed70d620cac53980491852074c20881b50d5e024c64c83cf138e1584006861b0606283c67e85b706e20a4413f80250516006c10280910022015c0e68012804329e43538a748027132427d4009804629cc039400594fe09445388a7b11ea00043cf8e0d136a001c608828319ce002c05b8db900c613cc27784f714f2349c7268ed70b96064449486b10056374401a8cad000a29c40008a7900121372002c1bb1d6233bc175829d040e16c413f8013066e0ac42a18cfd04be34141e182050a5a10b46e185071bb2056c1e980e901c603641808ecf07ba13a425981591c56017c70b80210b4e001404c84fb0992015a01ac6a714f100ae53d83390a6d004e0098a78804b1a9c53a8a7304fa26b401e856102c606fc1c1806080471a9c53c4013899a03ba003c007099e29c40008a790012077a006ca7f0d5e03bc0dc82a4801329fc53d80130b0e00243ee80ee801329fc53d80130b0e26d419685350d5e0a1a003ca79001203240e98a7d1392000453d816d1b9e26d414e8eb11b7230441418ce7001602dc538827f14fe38343cf820704a20494093847719323934087817b19fa062c6778d0507320bfc1de81bd04be0f1400686a7195a0c0c2cb8523011a385c2f4850702b60f4c72681d3053a3ac46938e2306e238ac05184e9070a0f741c58ecf1d4e001a006c45703b9) (ReplayFast.packedGroup 3 0x800914fd000653c800d0002006c53a400194f21a7c003800114fe29e40028003002a007a001c0010006003c0084005800a004a004c00b000b29e4002800914f500160028a790d4e29d2002c005004a29f200ac00100f200341d483a70d3e0632009c1f30a0614040a6400f80fe007a006ca7b001329fc10380ef00421a7c000801b14ea000c259801f011238340f1801703a600dc7588d2700da339c0098a7f193203fc175817d1b7216c41588e2304a20bd400a8a7d1b9e06f40e3842d1c9a003400e886719ce0024007824b099a153200ac03d003213cc00a402181de29fc018802f0571007e0ac826d03fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880008000000000080000000000000000200850100004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880008000000000080000000000000000200850100004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880008000000000080000000000000000200850100004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 76, 84, 86, 91, 101, 171, 215, 231, 235, 250] 0x4000880008000000000080000000000000000200850100004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)

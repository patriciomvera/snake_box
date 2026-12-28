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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc041b044ed916a2d1c45744eb83e609ea274ca7d105e2cf441644e78966127a272c4810779138e44186e70ba615f2270c88104e50bae1758a7c89bf0aa427544dd89362a0226dca7111d6175c309409987b20f8404c840f04f1136653a816908b20d4226bc15f048113463dc88ac896b22fc51588ae895f27544eb84a9838229d2242c831167220d2240c943128a09ca23ec841107609ea23dca7d0fde272441644778c2e29c2239c8fd120a2a32238c30b061a099a237c61b14e111b6090812304f111ae431886704e511864198a7c88bf0c0c17f8266860f0c24183826688af3d047a8438f871e35e2223c38f1aed11161c78d7488830e3c6b9443b871e35c2157c2af191510be1578c8888370abc6434419855e321220bc2af19050ace1598c7c882b0acc63d4405856631e2201c2b318ed10061598c74856f0adc62f43fd856e31721fcc2b718b50fce15b8c5887e30adc62b43ef8016313a1f6c33917ed0fa619c8bf487cf0ce45f943e586722fc21f1c2b917a90b7616e8bc487ab0b745e1431186222eda1a3c31117690ad65d38347056a2e621e9c34717290f3e5358674878f29bc2ab43bd946a0ece3dd8970873328d44f643978caa195c546408d811a099a1cac2870b1221bc2be4393822e29ca1c8cd8f0f7a36421c7cd6d000235ba1a8c1bd14e90d164e589c914ea012453e431380f601c2166c947129209ca165cbcd179e022a15bcc5305123152159cc7118e605ae3428a7502d50ac66308ac718c50abe63f828f19010ab62ec8a78821330fc61e8c11157e304a07ecc2701fa30a2005c00b1872309c614814500160c5c19c8c3902122f9c5fb8c0900160ce415c8c39021230ec60f8c211822304c6028bf506a22f920a2cbfb157a2ff2084cc29184e2f745598bde80170e3c084833917f20c5c5f5831317b60b745e58145055e0ac415982b7055a002c7a78f4d16b5002e0058b68855b0ab45bb42b785962e02159c2b7171d0ac61598b9e855f0abc5d74145859a2ef2084c339062e0ae416e8311181a303c5fd8bfd17ee2f9c5f48bdd17be2f5c5e28bb702120ad41588b9717322e4c5c38145170904265d38ba1174604241a2438f86720c5c15c8c23184a3044609834f18122fdc5f4835197aa2f345568bce869f304c6088bfb15722ff21a3c34717060a145c2434785622e1a1a2c62914e50ce65f6828d17dd0c5e15c831317b10ae618b833905720ad41588ba917562e8c5cb8b9917262e1c0a18b8486730c445dc431785ba2f1a189c31306220b345dd431385ba2f22188cbb100062eca16ecbbf050e2f02166c2af05722eb2157c2b3055e2e72159c2b705662e3215bc2cb056e2dfa165c2cb059a3d347a58b58859b002c5b342cb855a2dd215cc2af056a2e6a157c2b3055e2e2a159c2b705662df215bc2b705723d2c7a48b568573002c5b242b7855a2dca15ac2af05622e22157c2b3055e2dea159c2b3056a3d247a38b54856b002c5b142b3855a2dc2158c2af16f20ac41598f451e862d42159c00b16bd0ac61568b6c855f0abc1588f471e8a2d4a158c00b16c10abe5b782ad94da2daa005ca6916b900260048b0500150aae0048b0300150aa60048b0100150a9e0048aff00150a460048af30015001e0048ae1001500160028a9d000d0a3e0028a9b000d0a360028a99000d000e0028a97000d00060008a9500050a260008a9300050a1e0008a9100050a160008a8f000509ee5378a6b151109e65368a69150d09ce5358a6f1509099e5348a6d1505098e52d800a84bf295c005425d949e002a12dca4b0015095e4ef800a84a7277400541f993b6002a0fbc921001507d648e800a83e71f3400341f18f96001a0f7c7c9000d07663e1800683ab1e2400141bb8f06002a0dbc695000d06d63388002836719bc00141a18b8a001a0ccc5c3000d065e2e08006832b16fc00341938b7a001a0bfc5bb000d05f62dc800682f716d400341798af6000a0bbc577000505d62ba800282e715c400341718ade001a0b7c569000d05b62b2800682bb158c00341578a66000a0a5c52f0005051e2968002828b14ac00141438a52000a0a0c0070a4e001209fc0070a4a0012098c0070a460012097c0070a420012087c0070a3e0012086c0070a3a0012083c0030a360002082c0030a320002081c0030a2e0002080c0030a2a000207dc0030a26000207bc0030a220002075c0090a12002a074c5010011039e27f800881cb11c400440e188d6002206fc3950011037615c800481ab0adc00240c5856a0012056c2b3000902ae158800481530abc00240a7855a0012052c2ab0009028e154800481430a9c002409f8522000204ec17d0009026e0bd8004813305e4002409782de0012046c147000102260a18000810702b400240778156001203ac0a9000901be053800480db0294002406b81460012034c0a10009019e04f800480c7027400240618136001202fc06f00010176034800080b7018c002405980c2001202bc05f0009015602e800480a7016c002405180b20012015c057000900a602a8004804f0144002402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xa4e00082928d530a4449346a5901e29ea351c80d14f512162428a7c8d4320dc53e469d906229f234dc28902910e6e148839a8d2f0a1c03840f581ea29c2077c0ef14e103ce0798a70805b0a1401641c3838629d234ac28f030106fe0df8a7480cb000c032428b800e0a2a172c2e514f91a4e4028a7a8d23201c53d468785562962342c80b14f50bb61768a7c85c70b8c53e466193ea2a02322c00914b9190e4f68a808c8327bc5404115822a29ca089c11314e5126624c8a808c7f1904539463d850e15f231dc64514e5141631d8a7287f3190c53943e78c7a29ca188c63f14e505160048504816f0fe405b8c47189230fc61e8109028a02dc6238109187a30fc6248651185230b460b831117f60ab45fe414594e204a46138c2d182e0c445fd80bd17f902de33083e71852309c0a283e7184e1a1433080b7062230645ff83e50c160b2c1ea83470cae0f4c5c88aa117251a161f38c270cc229c46098c17016e0c420a2cc11182e051418840b797f602dc5fe457b9c6e15ec71c42c594f22c943aa42bd857a0b141334683818202fc133467594e21d742ca84768ce729d40c7816306a1075e53a815f03ae06fa338ca7502be072c0e3466f94e609f402181128cd332fc3638cc08ccf0ea41334119823229ca32bc65717490f9e1f38c308987130c78a466389863c4a330c3e718650b2e1658bd08c17182c5f0465d901229ea30fceef139a3bc20dec287060606f2302cd110e66344a2f5ce37118638e222fc45f0a9f0dcc1b343ef8d96077413d800504f10fa66a982831aa10f8e68f8d211a22344c6828adf19f90e166f288431bcd0d3e1af8ab706d10ce6025854f14e50c5e23e860504f507160e28a7485fb28144ff8a8c85d322fc45d8a8c85730db41be8368856f11740c38442850729e415b82830eea29d215bc77914e50ace1c1838514e616bc31d42b185d229f2157c6af0d6209ca07ec86f10d609ca07ccde505fa379a005c2b10cba0abc15982dd18de0adc1f483e300160ae418b8339189e30f46288bfb069e03e45fe8bfb187e30f45e68bcf018617ac53840f997aa2fa407e8bfd17f630fc61e8bdd17be03e430f8a7281fb2fdc5f28bf51816307c07e8c3487c70f8c60283ef0212306a1f4c3ef02120fa460f8c370016314232ec60f192d0ac66548ca70cba0ac464c465d85ba31ac20a842f07fb183c64a42dd87fa19741f38c3705ba0fa4610465d989a0f9c6188c271852312c61f8ac118790f9e16e8c1d18360d3c188c2b518010b7615a83e3180d0ad61f3865d0cc20b741888657056919861658bd28cbb182c5f146578cba195c5398ba10a9e2e8a32eca7d0cba195c5398ba30a9a2e8232eca751746013c5d046579742012c5d146559abe001c6b0462f9b3a00146cf462d9b5629ec3168dab058636b2316ca7d0fb236b230dc61b14e639c41c48e728c3739c44898e728c333b942cd8ee68c2f3cc41558f3287db3ce40048f3a87d30f8c60583ed0c160c5c5f343e387d2185c16583e28c2f182c5f2460f991a1acc53c460d873a0262305cbdd012a2f7a304cc3d187e199432f827a8383377c6f98df51bca379c6ec8aeb1b9d06f603e8070812f29d40de80970381181e14682788c0b1e64407458b8b0a16242c58a7109620dcc301c299063118062c7870a8bff3b142108ec68bfb21cc2c3857c8bf305ac04a871d046d17de4218a7a8be7018403382028be3020c03782028bdf2c9c4d6449d893a2a022f6ca81146a24ec4f645e9926624d413945b594e618fc2da85e78c9609ea2ecc1df03c2099a2e7c61914e1172655782068b8b091c0a98208897712ec12582048b87078403845c18fd21fb4139404d816a29ca025c04d009629d22dfc449074e0f622dec40f082209e22ddc3b9076e099a2dcc91314e516de42a885f04f516d6539863f02f618ea275c8b709d622b22d9c247047d16c6124827881db021c07645a98cc2198c54645a3930a26044bf898304f6196c32e8a8c8b3b3b144c38ec68b3726ec53d455182aa13ea026c04d0aa229f22ccc6670cd22a322cbc5870c25138644184e08b271f6c139458d8b9a23822c0ca790ede1b843aa457b919e232413d45798d3229e22bbc4c1063115d656581c28ae7172c3aa45718a0627b22b7c93f127a09ca2b6c7dd100d0b9e1738a7c8ad7331466d45699a2209346894567921223822b2cb0d0c89046e08d8a7289cf0e9427345638f762754274455f873e147a2adc7b503aa22d22abc57f09c515562138a8a8a8f29d40e38acd0951150677c82a71df513ae0be84ea8a7f3b14763898f132209ea28dc7bb146a146a08eca7304fa047229ec11d14e5045e5398ab1022d14e61b18aed06bd025604a85b114e514ce7048e1e8a6339fc1488e808a4b3c6c292452f8966126a296caef093d14ae1d284988a5329e42eb87548a4f29f422e82e68a1f143c79245258a1e3c8a291c98112fe2a32290ca3114522a3228fc4b1094114762e4857c8a37140c4564519896e078c24e4517896e127228ac31d15c60c7a289cec508263b1a261cf0f09863c42288c8cb1519143e78f82a91e41143637586e904e5140e43e85028a1724ec51a89708a1324ec4d6450792760ef227cc8eb09f1140e43d8272838f071c53a4501907a20fc54644ff8fa21ed441644fb87ba2b8c1ef44e79502078c27344f991f6) (ReplayFast.packedGroup 6 0x1a440b886a4901329cc32485a50c7d201e25b8498856f112415b48058b5618f23f7c17302e21aca3f6ca710c92163c23b47e5817202ec13347cf84762b2c11e47cd83da07ac3be47cb93861f264d889ac8f8f06ac56281b08f8b09c435547c38316099a3e0c3a30742099a076c03101d91efe0a681650d351eae0a681830d351ea653885910c9211da3d3c27b08fa1ec435047a5925a24bc13947a38f2a1af218bc31714f51e864c1898504f5199e14186aa8aeb29d42ba84a8874f0e9c33340ed94e209b4076479d806202ec0c2802c8abf157c54045198a322a023cdc1ed03d6099a3ccc29905251e3e3b587570d5509de13b86aa8f1b058c34d478b834e2b3c0d447898396073c13c4787810e0c623c2c3ad0f0712c4251458184e216023bfc5db0c791df616382c904cd1dee49b893904e51a6649b87b50d7903d634c8a7881df29c407a8aab01dd1de604080f08eeb3a8475d476d9d423ad2220ce931cce11023b0ce3d1ca11c762018e2c8dff384c71646fd9c26389a37dcdeb1c010e461c88dd48df336fc6ea462d9b7e376a21dc43b0c591b9e68b8d2a8dcb345c69846e38bfa340236dcceb1a011b3e6758d068b3f167c66d43f187e232da346cc9d196d195e1f88cb08cab3274658462f8c363b2437f8eb28c37186437f8eb68c33186c30c86fd1d29186e30d8ea28c33186422086fb1cd1186630b86f91ca5185e30b86e71c7d185e20186e51c51100e20186e31c29100e1f486cf1c050fa61ea86551bd90f561c8862f1bad0e461c883d508060fa46c14391872237021eac61707aa195c6a146178c1e1864696460f8c16185c68c460b8bfa183c68145fd8bfa182c67645fd8b3e17f466e45c9800229f43db88370ff21e3a2cfc4170b92331a20bc3f1082e32ca189c28700220c1c18943f188020fc464f451d90fa161414386db0b5614722abc2870b3e155a2b0c91b0ac119de524868c8b8b294c51145c394a6266a2a0ca530ced0ad615a871c868f0ad461683470b8a3112200c2b50802170c61744c38a82130a388c5410e211c2e38587108eb73b0c76a47559d823b523a6cec31da51d0e7608ed28e833a6c757473f9d363ab239ece5d088d1cee71a8e4a8e7338cc72547379c6a392239ace331c911cce7048e208e6337846fb472f9bc637da396cde31bf11cae20d8dca871f34dc1c747299a720e3a393cd0f1a451c966868d228e47343c692472199ca33e2005c00b19a51c7e0058cd08e3b30b420042b58e3a0ad4601471d97fe30621f6cf2907d910be79383ec882b3ca479643fd9e4e3cb205bc0b719750f4e05b8cb8801702dc0058cbc85bb0f4c65040b78e3a0ff42178415016e0b74636471d87a6329238bc3d319450fb679583ec8a1f3c7428744c39e1a130a388cf0b0985198e78486628e1b3c1c33145419dc61502385cee10a8116e676f85b88e073b742dc458b9db6162a380ced90b151bfe74f861b8dfa3a42223ce6f088d111673684448a6339ac298861b1cf114c62988e868dfb1bec37e8e650c3639d237ec5311d051bee72786f99c761b9e71286e59c221b8e6ff86cf9bd219566e9862f872236f220dcd8b083510666c48418880b3614202462d9b02100a1c8c3e90c5a18bc6bf83911b2518be3178da08c5b18b46d7438f9a9a0e3a1f9cd4907e50f966a283e4887735041ea43e98cae10ec32a8d3f07d2355232ac6551ac5195e69486199a2a185e67f860f99d2182e66c85fd99861726657841787e2326a200cc43068d0fc62e285c9082e10046328c4107e117263078c8e8b8b30ac2e1cbff18290b2e5c982ca88af2e4416543ed88ae0fb430b8f3687db0fb479f445788ae170c30b8f348b870fb479e45418a823bdc30c8eec8a83150478045b98b723bd430c8eea8b73150477f458b8b163bcc30c8ee88b17150477e4447888e186c73e44478a623a2a222c4450c3639ea222c5311d111106220861b1ced11062988e848837106c22083911b3511063178da8883718b46db44198832106c1c88d98883718bc6d344198c5a36d2202c40508320e446cb44198c5e3692202c62d1b65100e201840507223652202c62f1b45100e3168db0871f0e3c20183e91ab9100e32a8d6a87e7111c1f983e91ab50fce32a8d6887cb11141f283e91ab10f9632a8d6687ab11041ea83e91aad0f5632a8d6487a70f4c20d80b718d210121e9c60f19250d1e1a3841908060fcc63343478c1e3242165c3e50c160b2c1ea834707a6195a1c6c91314e60e344878a7c8ae70a0c2b94289850e024c2e141498512063c0b181488b0700043f387b70f1d15f614385830af90aae1558a588713162c1c485b88b1723541b2430b8616162a038c2870162024c03845b3850e17f20a9c24702a617242e24551882215422d4c15f0b65168e4bf89810b52168a004c00914b9165e53885d10b2d158e2b18a7c89c70a1c27146c985061dfa1f7c6c903b630fc61e86530ca20fbc09c8a70872b178c36b83948c2b29c430a8b1108dd0606147841102c2072c0aa8180893f06ac56181ac89372a0424f8af10935045e08b811a815f0a3405746cb893e2a0224bc497150112862508a808d8f001c3c246bd80021e3a35bc2a914a11ad64168a7c89fb0aac27e40f181e229c2309c61314e118463088a708d67185453846ab8eaa29e22e3c28d0b8d1a260b58a6f0d11))) (q (ReplayFast.packedGroup 6 0x38dc1998e38939b007c00e8c3f187a04e40968a71114629ca4cec06b1339270e3b78a7285f7379417d8de6937f17a43cb86bc85ef379c6f282f7137729f41c28a7a8bef37945758de685f717dc17d8a7c8ec31d8422049b39516114c0e884a88fef379c3fb8a7a935729e436f89a68fc31fc415745938fc2164a4d3ca790d560b14141876f14ea29cc0248114933b01d4101499b8bca178c2b7499794f21da43ac86aa932b1f542cd89ac88f729f43dd847a8cbf04a432f8a708da31b442d6880a876727241d940f381e629c23ecc46b0fdd0b0e1618a7d0fb229ea4c9c0c504f1263e100806d040d262e6828d1a930f1304043820a91e329c460988f09037396438684450e0613d440d48e39d7a238a4b7cecf0e0507060e0889c92db0b343f886bc8b63091c2d8496b860212dc25140ed94e20dcc53880bb01d925a654084cf03c6126a4b3c87510f209ca306c4c1053618322aacec51d8e17fc2aa47459a221d14689490f8902243a058c0b10166099a493c42904f2263c49349659c8a3b3c72c8ebd088a258e27a8ea892bf11741a8475f8ebe26f434349578116080a4aac5e50bc609ca4a7c29b127125360898ab50229252604a88ac928b1b8449fca3913f124e61908aab063524de01f8116926b1d742ca861292671b6450589f8925f1b8451b89f8924f000c13d49258f721af2491ca0913f108ee11f8ab1047524860a6891f84da08023d1c7db0f45247613984810f7224663ed86bc922f09f41a849158bc229ca489c92b121f28d44fc48fb925623ea02bc05700a206b246cc2c50d560a0c0e345298a52236414184a880c70e4c031811291f728d428189f891ef1a9c53a45dd8bba20120eeca370c85076e65f8cc103b6077413c45e78c92179a479c125024e2a2a295c0dd04f10ce654084b10a55013e027833914f907f603a806b03fd07ee0fe81fb07b123c60848401110a309a477c4b3011d23b625b831891c73b3c381870c8ef71dec3d148df91e223e454648dd853a1f5c35e48d994f2175c16248558c3e215216ec84b195a29d464c885105ba32d466448118c3e204230dc37b059600d4416884b0c351cf61bd873c88830b2c1bd84408e03187c380461990960b2c1bd8035105a186475d453186f614c238bc84b0e2d10ee416843a880b20b42024419905a1062395c82d0e550f4e42583d291af212c16e43f1806a212c1f840b7909602da201c035105a212c2018e2687ab212c416803507a90e4601a884b105a0e42371c84b006a1b8a305c84b006a182a1f4c035109620b41f48e008caf00d442586568c1f00d4425860f1a55167e42580350b3d105e4258035082d10064258035080104264258035021117f642580350bfa341a390c00b0e411c76425882d006a1c72385c61f0e15130e30f84c28e23187c38845b98c3e16e2381c61f0e051d0616587408e7f0b2c39f444586f61112223c37b1cbe111a46ac2cb1d2d13d61658e9889ab17442ea827288ab23e4343427f89aa11541c3827f09ea05120b3c1670d35234e13c85bd05360f6a468c1a900a606ba464c169047d22fe2b48d1e8e8f29cc09785430b691d163a3874504f503ce0798a9f01e120ce3db8832917b29cc05a8118917702ac13c48b9837e2b4c0e348b395021b8451c86429153169c45848a586e61452451cc3f0ca230f244fc90311c101fe03f824904110ad626082b4913b37446fa889b9bb222666dc8dc2912f0b2c1bd8e9d1ba237146ec8df51c0e386c7178e451cb2111474c8ea9111e3a9474b85311caa39047158e171c0a22566f88db90df1223e30f8ebf068e1d6c38887031117143c386852511151f5e3e887d704e51c7e22e84690fbe115e4da89ac8017212c38f800b10a232aa005c3d300150b2e74689411d1d00d653d82cb006a29c429d845686f7398c730837b111b216c538488b9e5e0fb2444c6691931221e0ac81a88f5b27a44f38970807700ec017802c8f231e443d686bc910b30fc0948c3c819f0364067831891070114435c031005921a658786b290bf19343278a8c88b329cc13d85450b6900e601780390059110e22c844284af270412b897a855726dc155485d85320a8c149485b91f629ea42cc4a50945027604e827883df0bcc13c408f899e128a039c08f00e50026519800882fb22b40f788b702fa09ea42bc5af1159215675f875b10220d1e7678ed10a263ac475c42b5810e2112084c2b502120d1a01ac457006a0b2a429cdc31bb1214665f81d31981213e13c878900661f1a40ac81514f921362d582729097318c0ad8c6090930ff4217484799ce33ba422c159040120de4a38832906b05641ef4009939e0022419c7930d7920c616082bb04cd1a7653e869d166e1182417ce0f1c2d20b66bd829d1af920ae14c826686f739841bd8e62881710342054827916e05f445648259a221d146894139987e30f409c813d04f1208e7178e4480e701cc34b4821870629ca3d7c0470f390a96152829283df29f43d788b703de1a8240fca7d08fa09ec3d786a0903b0dcc1b0481b9d52205e75e8ece902b1eec4e486a090270cb413c48118e161c0c287870d07fa1494217440b88162a2a407c2d705be0d3a406c36515ce0d8232ec65d16621a123f7c5890c79158e2a5856282e729c453d85370cba1fbc0b98b0f0b9d202e2c2863c8d2318ec589831082e3) (q (ReplayFast.packedGroup 6 0x1cca299c3050a650fc655783f088070c145578acd0e82100a371caaf159a1b8a305caaf159a182a32bcaaf0cad183e5578acd0c1d167e5578acd0b3d105e557841682132abc084456b959a15aa2fecacd155e17f2005cacd0016338c67c471d860a2b3455787410e39143e56b850e8a4b2b5c2924b05860a3812581cacd19c12c065668cde95ff0c147034afd898a12cc3204afb84d207340d74af58dd60aba579c8f50a76184a22cc7eb08b115962b2863e95df29f44868545103d2bb62b7868112e12bae53e890d0a921ad256ec7bb12f500de01b802c89432a042508add09312b9652189d69577172c2f3861c86d30d8455d836895c7024408a4ae182b212cc1ec4adf8d060d7a22cc8e70bae227a1f4ca730b962434404845887ab2b341828aaf07aa1bec2fb83e891172b5c388888a95b71b941f24a6b82b229aa2fbcdcf0bee374256bcf1714863c62182cdfb060a37f2390cacd19c21c821f1cd0b07c52b4e14186aa95a32a0449d8660904311dc584846e84cb02f42e588210a710986132826104f11ab6356818914e9053e0a7878c959b33540f28cd6917f33f468488be95972a04258830109310ce654084f706020ce2550ca811542125a564c3e115920f72563c13302291f0e4b18ebc831b06343e1420982a60822560c6e7087508262d88279010a082255fc7b108c1262e673856919de262a55ec4b3040d01fe0ac826d00fd2ae61b38ae906c90d8e1c180b506c52ade1c180b506cd1af613989670d7927c64f8869c829305440a44ab591d6216c1b44ab3955e29cc61388a3082d2ac62d8824088032abc20088f0955f2fec05e8bfc94cb33c46828a649073152c4868838955b022c23b4aab928e3772554c4b1074a0ce456e84a0923321d448c481b9c8a206a41ac449106905e61b980b506c905de0bc817711612a963ee87e304e52a8e0ac8a3c95432bdc24e4a9d8daa1b5c1394401880204244518c28953725dc59d897895330df41b78362952f09e414d8098952b29c409180ee952729e43ae82c494470f9468d8d2e8137026c13c43f3829e0f62037c31900de0c821f2c74107c90e3e3a087231a160e3c68f872b1a661cc41f98533128e1cd46ee873d1be61d0c7038a23102110ee3a0843a95231d041f947298e821ca2547c741071d0f563a083d487231d041c843e98e820fa2544c4c102b20f5c57a83d8950f173447588e0950b24ec4e489ac90ab3ac420d8ebd10aa1d6c75288111d3a16747674a838182010c01644ad89a60eca253c4a7095a289a53fc4ad09f903be538803301dd24fe43b893e94ef05a420441c19bbe0702536ca8110ee190a423cd1f07c618144234a6b898208024a5c59b129625041ec4a6989a6133c4b94a67948216b44eb4a658ad2346a531c971169225ca530cecb1d9a167474e876c94bf3b147638991149107be6f28de701f207ba52eca071225296e138861294b3081c10182710116184a11ec0750479295e12582451515295600a800f08e115f62d0857c8b6f37942db8de694a729f4232804905c529462328a7c949f2a0443f8642949b131425886608e8334f41388d3a816f1d0405b8a4b196902de05b8ccc949732fc6608cad15ae32aa524cec5124e3b1a234c469139229f2523c4f70cb30c0440e46538ca6196413d4a4585360f5a1d8c1df0762059a51fc6a714f128f6043826d040228ce56c81fe836300a401381b0863f0284052831e9463063405944e789ce2a02517ca75030e0d42516c5db0bbe09ca514ca7d00920e0c1714a2783a207345454a25926214344fc49db8b0e18f24ebc8ad168222ba4e8c2790b6202144e889d713b602ba511ce1b1d9e38bc75e8a219c8a27cc4b14a1f99321a346648ccb10a232ac32a48c5870620c429c451190f61342027c8c50a21012e027804b14e52876045846e94370d141a84a1194e2164432485ce90db081c55782088e4f0c7c55783208e471c9c3918d111a26342467e8ade8e7f239443688e089eb1acc0bf8612888f111c27a4405888e1cfa1f2c3e508090f4e1e98ccc8e8302dc66744f589ea1d0220dc4f51d55106620c882d083637324dfc4191b91251e20c8dc6888b396c2224469939611a453a47a78f4e29f23ecc1030fb12176083894711ba29ea3bdc1050ef50bfe15d82ff10b9220e08289be8f0f13043c34747821e1d1a059c0b3110520ce3e88832906f1f7441b43118b961dac32683108f1f1e3c53c469990f61a622c4c6d70b121dfa3dfc1830f7d147e49d8a811282147a189c00d062528362628a2093c3010c4f045dd90f21772493c42b124d22e645c8a748013242c004465d8cba29ea346c7170d19138e2c385ad09c51de63bc8a70823329cc04881188fe71fcc3f882729417011c17149f582b207fa4f9ce59088927c62e08a7c93df250449d849893db21944f647b393061ecc4ba49bf8202218c3dc89be93db0b3450586d38da624fa4f5c3ab075a099a3c2c7830f0a0eac13342ad87060daa05ec0bd055a29c24f4ca7302322a8c08d473d8e7a1cfa4f3cdbb1b852786059818510d5277e17b82fb1515153620b859f0ad62144655404f809e153453a49dd94e60464552853c93b70184033820491ab3904298c8d51caa14c23e7c01f002e16c404887ce93b304b43288a7293af01bc041820493a301ac03a82048dbb1b7c36e8272939f) (ReplayFast.packedGroup 6 0x38c43c68b82977f2a042f6888f17652eee53c86a714e92ece37582ae96b729c447a875d0b2a24d433a8af30a6a2d6c4a0893d0ade2a74143880b0b120254539866716da0e0c4188115022604cc0608683176611c45dc4b5b8eba1abc3538793171e1ab454e82871016162404a8a7303d62eea2a1ce410a62106c75e861f0eb63a942a18e9c8f1b388c715429f8966056453881e30b0e0a1c4ed877f012a29cc1c1827d022619c408a80c108e227ac3c6899d04ce0a4c14f82790f1201440998b5b0f8d2ef653888f50eba165433a8af30fc61f7454e875d05861a9c35682af050e202c2c4809514e62eee3338383150619c408a89d908e227ac0998b6d04f2099c5dcc29f05252586763853f12c223040bb4bb788da0e4a5dac69d102a012c1c681129707391472089f317052ece35386ad055e19c43bf89d904f10a2603e82888d031a044034bb196b23b3a5d7c38d10291fbe520884b0b5a1fba2fcca9b12f6290c2fc4b2d94822cb2561cf0515852eb60c2818304cd183e307843a9757349c373436395e20d8a441c883055d2ea66ee8df2974f1094211827896b32d647624b3393123b1a571c73d1c8a2cca4ecca7313b22b8a596c6df1095150e2ce85431d9e3c145964ba59e5e0fb2238c30d08e108fe11b8067047d11c623889eb16d92e8e52b8204974316843f74b9f9a362b6a4c9c99314c92e7604981bc97370eac3414ac39c622b0a59fce23071d2b0e72289f3088e11042988e4112af388c7154911943209c456189570c25150e2868910825f29cc0978542926b24d453846938d462cfc3494b998f4225ea5cbc4b3172b27ac24c4b559c8a2d525c9c90310292c2e53e87bb161528660a984b713a118ee4838a188b8f16942e345b594e6179c31d85b4972312cc42248178e86205a5c7caa50f2609ca5c6c9eb09412e2e4f58ae0971315ac3674b838a622e0a478c6e30ad21b9a2c6c7df120e1632416c7030e0220b2473c8e70b9a23c25c3c70316f52a7e0d78a9f03590b7616e8b00970b37c45824b839d4a106c30f402f936a1abc3588aa5005d2e062e5876f15792dfe6e184bc9327264c68d4b7d94ea32b442883d48ecf26dc3b384548ca730fc0998c3c827330fc61e865302712dee26186638e02143c33184150a4a0fb2562c3e1158a0f6a255c76b0d550dd622784ab06ea09d427e4b79875a27ac418879c829f060c0a741eb858207ac4184b778246073c0324b75987a2cae09a8b2a96e7114c5454b71851e07ba5b7c85f1041264e3028cfc8f63264c21d46079d8a3b1c29f842b0852181a0f5c9eb03d507663d881d912f5260e4c187b112f52db60c181ea96d709f40894b6988520f825b3c53108362cbe75e861f0eb63a9474e859d165d2d7e20d8ebc878f012c1e34af793d62b2a4c9cb4b0dcd0f761ee8af707ad249e4c889268bd3326453a8cad10a22d7a25ecdd916c1115e0ac844f097a0f620f8c5691a3506c6234893108ae1a9c3ea8992805f17a44d6402d805e06c401641d983e20762590c457164226b25b2cd3315212af6366875d0d5529460ac8abc9327294453a405b80b6264a5b1ccc916012d866f78b048ca70a3c3294397872e1e825afc6550ad507a60f381e904cd238e471852496bb385c715431791ea0c5a5adc27110412c6e3ea8b1a95b32b6411c4b59963a3b1a5abc73d16ab27cc591420584062b0c1024b5382d6071a5a8c56b19e1296e3c481c682e729c4763853f132205cc29b892714b6263a5a7c457135a166c1ec4b4b8ad61b6a5a4c6630a492d1636d8ac0968737bc5828e1685e737941798de6968322545824b3d8a4227e2598c9631e0a2cc259dca0713f12ce669783e4966f16c41054b35982229c45398c2711461b8a599c9f30e86258c598cebd165f3b3c596c70311152cae09b8a8a8a5f250449d852e80ab073c02a849e965324a422b4b258b3626b2591c74312c6205e40b858a9643166c5704b1d885210ac13c431788fa0c5a58dc9291392115a484c5e112122862419c93d106507ae0f5814e962b3b142158ec6943323943ef88e0942728645098a8c96270b641494b1184e616262d58588926724ec51a8932961f1be437d47938f2624924a6c94d14e52c2e2e08aea960f2a041808aa895db024413c4ad7812a275a566ca9d152522a646088a88dbf1b7c557c5ad13b529862dc888a8eff161c2d5877e905b130c331882c94bb079c34d491190ca297244acdd11b8a376444a47479222191222cc86108b107660ec8848876305341d842619a22098468945438bce1d1c2a1863b962618ea478c7f3120e238234dc14d0d35201e52083b28cbb2a041808806862f197429b83168c2f056430b4897904229ea447c8650f7220da42cc4c910b100de017803690ab26244c68a8c90972bb4139484994fa118458686a090231eec408482d8a1e14944244811921a16bc52089d68e833ac475c8a608c5f1c3429244a5894a12ac5454617898a281c1ec4391959a2abc6088a7114e6309c45183908a9b2abc478444195ae2152182cacd155e153201ac305155e2b343a08441105a00d442586171ca10e3e1828ad7071d187e56b888e8c372b5c18288968b172b5c408437b959a2abc18287410c350b2e1828acd155e1d0430f884b05960dec41680350c5e162a30cc305159a2abc3a086188df70c1437d4733860a)))) (q (q (ReplayFast.packedGroup 6 0x2bac588412580fe0b8453c8a7b024a03820bbc8e5113d049641982af0d4e06b453a40c3824a049c47984a508d901fe53e85f908a6119c553807f12762a04494893d128229e453d80e116da030c03f8a790bf2038453e8aa7035a24f415740c384da115c0ac84b303c6126c1038201055e134c264820f0432295c045807906de0df4418834f0f3a18ec402847104ce0d9c14982a501860b3c0bb88c3073506b636b8589009a06b2252c4a508462b120d6c0f7035917e653a86a714f10d3e53988f311790a7e5398123126d09065538b7916da20c43ce847104ce2c4c1a741eb80f201c203fca7914f60e4453e80e10d4e29d435680e9154e0a1c12081e50dd61b5c0f5879d0a8609b453e8af100fe2de45288b6d048e099c5dc884e848311a453c8a7b07221ac407486a714ea0a1c53e845308ce2a9c070824114f229ec1c886b101d21a9c53a828714fa114c2338aa70d5a03842778af10c2e06b4136829f03d6078c2fc8ab706de295c5284241848203a41c880b514e616242fc4241835a09b414f824105862a640f183750cd7295c52842418d4e090453a45f983c609b45398805011617e20d6c7d90b12025453981ac8c2f02d453988050b12022c13681e30bf32bf442243919502223c5d985ec853f2a9c23487df04832de459041ad87062daa0b9c30106e62032074c6af0d622e3a070ca7b14f229c407085d10baa15bc3578b8e81c329ec53c829f106603840b98a7914f60a7c41980e11706339c2b48b1b03ca29c422c8e4d1d3a0e1475884b301d2250449d849b1b72134c7118c9911ae02dc3908b031822100450f8b0119ea1c8c67783e30e521cac49d8f050e9629c447a85eb1dae1a9c35882af0bd21b7469385970d9e07c467e8d330a6e34bc36d8a9112c20f9437389471b8610ec39781c10c5a2bfc6f78733160a1cd470e873d1c5e1d0c722870b13e6143c4b188e3174903a60708a7b053e20cc53c80e91e0a29e453d829f163620cc0708b8308d21f544d6859b02b21d2c64c88d7016e1c845818c110802287c5808cf50e46339c67783e30e5215a453884591c9a3a741c288f51d6217ac76b86a7055e1ab453a85e90dbe161c2cb8d270d9e07c467e8af30a6e34cc69786db035a36e454883e51756073c39589471b8610ec303872f038218b457f8def0e662c1470e87370e7a1d0c385850f174a149438687031d9e3af44b189f31c8a388c7174173950203a637582ae81c30e4449d8a8114f229ec14f8b1b0966250423481e3093603a457080e1158a05644a5845702e620cc3dd87d514e223d435386b1055e2cb42c389db0efe165c3338821012a16845398537062e26443558a69037605ac1208a57052204dc1bf866b022a17e448d866c8bf3012c17087810d6a242c364439182e611a453c8a7b053e1f544d6859b0bf228d44fc85ed0722185a2fcca7b08d20a7c53c817315021f544d6859b16362b841c8c3ad07561f544d6883314e223d415789db0efe165c333809514e60e443ff8683176905ce53c8a7b053e29c422c8e4d16363a7441987d5070a30442008a1f16023ac4138875d02b215a42fc894112762a0478284b303c6252c562849b14a208747118cfd1316326446b80b70e422c0c6088401143e2c0467a872314e21d746738cef07c61ca46dc872b1a6a2a444a3872f096609c40ac8201011623d42f58ed70d4e0abc2f489db1a4e1b6c2d08d2f175605cc1f2843b1b8618b40e08def15fe2c143998e1d0e6a2e6a2fcca7914f60a7c58d8a710eba056413884690faa26b42cd84c10bda0f5c0f1898f0bf12e6e7178ae28bf311a43ea89ad0b36056413888330f761a9c15786ad14ea276c0d788d103722c742fc485590aa3b1a5c1ca7111ea24d429a8a9c96b71a0c44acb9d118900fe01f813307250e46538828713b602541c8478d950219745cd85388dcb14dc30a45439502078c2388b96872329cc1c183ab075a27ac341804502260a0c355429f94fa29ec53c8eb108d22eec5538bbf1ba229f464c88d7016e1c845818c110802287c5808cf50e4629c447a85eb1dae0e4464c88d7016e1c845818c110802287c5808cf50e4629f45de8ce719de0f8c39487df1c9a1f8c3ee82c31ba229c447a85eb1dae1a9c2f486ad055e1b3c36f81f119fa34d42b486db15221b945d5841907ca10ec4df8dc5112a37740e08b050e5a2bfc70e87330e6e0a7c7118e2e853f39144f98447053e1bac3a58f050b2e1fdc6dc86f90df638643c6854287232ca474e8b5b19ce12cc67786a707c61ab435885e90e521b3c0f88d35152210641c88941127615bc78282870dbe161c6dc8cfd128e15a40f181eb0db6377424d829f0dca2eac39684d30e960f9421d8e231042165c44e88950df214dc57f8b0512c21ccc70e87351c5e391420287430e16143c5d285250e1a1c0c7678ebd12c627cc2228e4d1c82238431d8e2b071a29cc70c827d0df619c44ec81ee8723326446b80b70e422c0c6088401143e2c0467a872314fa2d6c6738cef07c61ca459486a70bd21b3c0f88d351522106465686b10d5a3a7435788511ba229c447a85eb1dae26b45c78b21050e1b7c2c383ad13d633f441885690db60a7c3728bab0dd61d2c69383e508763c145798597137e371444a8a830ffe37740e08b0514e60e446f3872d15fe387431d86fb0e661cdc7268e190e7a) (q (ReplayFast.packedGroup 6 0x1042ba42ab8eca28041554ae58f762b92581ca7d0f76243435a47e78fce29ea527c301149d1f9e3ea859b08922a1235bc2fd0d6d1b1e15f82648ad71f9c4aa419399ce33f42b48b4482ff05fc0c986c683e3100438b8cb516c619542b581f119ce182c2b48ada9603029c1724aff899e13720bbc7d302ed247e0ac891e841f11ac107432386560c8a57ec2e701460b8a204c2a108111afe14186be94630a040a246639d96198a447ca3b0e8d0bd62d882f514ad07260c3878903910d86518826685e71f941b040f996c2223c17980f904c22b02339c27d0ce51e5e49687968af315e46564af982d6298a57bc7bd0f7628a250fc16b15350fe653989d9143d088e10a8223040d05260ef814887cf0fe458c83e695e7099c2ec814895d70be413c4ae38d060d9a56fcdc30382377c306872d1c5e187c39d8ae295bb1f941b34ad38a263b2a35bc6b7151906462358b10831f06440c746bf82d61afc1a847bf83ce1efa566c16103911fce3f988e0957b16ac4564aaf815616c209dc13b00c90e5e4bf8981072d141602580490a092aa62678169046d29de2678a769193133c4644aa38902249254cca73012e2eda054c0a101520b92549cb331d892a461c18ade831f063c1334a8f92622512537ca7302420462534cd1b0bf1299661f8c3d02662992533c109080230a417f8c1294cb27345d388dc92ef25ec58f8976908b251c4224a4994e214dc32586b28a6b29c42ea8534943f04cc13c499b8b9612b24b6c5370d6525ae00c80170036213a4b4cdf30c3d258656086050e55252e53e8dcf070a2c3a1b7c36f06fe0d9249bcb6103de0a342db488784da221a48dc4d5152523c66ec8b42882b10541f648e58bc218ea471c1e312d523765ba8c3e8ac729f44868562825f043c09745678bc2159a222ce410889230e3ac8476855b02d415648bd937e377245ace43088907b65b885b680e307b403848a984ea29fa3d2c7a50f4609ca269ca3509a6145a1d8c6830559062e0c583b0911f37146dc877a8f2f1e5c492442f946a2b721fec3fd085d14d653888f50a6a24d2442c65d15f2145a438c941159521760848654908b377441bcdf30c19208671186fc8a2f0c0428b481b9d4e3ae47688703098610541f68b490e02144c76547ef9b721dea26dc08b09b507c66738cef0d9e07c23ecc7b502b51dfe7188e448ef718b45b08b85070a374437c475b9d962dea399c39f096625a2395cce70c162b042b44729896e25a2390c26b08151b7e2e886de8e1b0404082896c88331ca420c46fb951e1062373c7290e5519b6547872a882b143c20a43fd8a1e0ff230fcaff0e65185e57f8e1c8c1b2bfc70d43d387a62c0a05bc0b7160517e669a8a908aa7332c580454d95ee2a020ecc1d914f90c5e18b8a7a8a4b2af453c44ad957a29e2252c867155d09962eb826488af2bcc538443b95522a021f2c4cf09590f3e07b87d88723041442e4375803e006c306434f820a041c46e431182021dea17fcb8114f10b861d68b6c859f13bc1ba42a5904229c2149c0bd15a506b61d082fe82b721c441b40e9862229ca073c15b079d03860258a6f0aa5030e0198123039e00f4032407f94f21ac403f40b391e210ea03fca7914f60e44070807f04da078c15a407f8186373c53c89331e0a326446b80b70e422c0c03f8a7b01d217442a68a1f160233d439185db18520384539888518260c1467883e30e5205d40598b1b1d3a0e140d68e4d07223ac43538a75195a349c42885fd1a66264c5488d2f08320f9439889bf1bba37cc57f8733054a049453c86a714ea29ec0598b1b072201fc0d684ef01ce030c6e783851932235c05b8721160603a42e8854d143e2c0467a87230bb630a40708a73110a304c1828cf107c61ca46938d33152210643988851195a17f44c98d2f07ca26fc6ee8df315fe1ccc13e89331e0a3a743dd8e4d017a3ac42f58e230e6a1cf46dc8292854b373c3dd87d5070a17ac76b838d102a299c45a8e23108233f4460873511e214fc39e843b0e8637143858dd90a1e37bc5d28b050a4a3874717881a8527388c5398885185217ac76b8dc31bb237bc5828e1d1c5e39144f989631d7a187c3ad8ea50e1614c42878e41174a38ac2928e190e1a1bec38186f91d9e10ec7628ec70bfe23c4213899119fa23cc52088a902322922061ca7900fe29ec07485db01c20a1c0598b1b035a02f40618390816729e453d80e914fa29e453d807f035a02f41c880e1050e176c05980c28483108c212846c818729cc1c186a70d5a29d413e8453154e119c120867107262de427780c2816711a40d6839114fa29cc59482c30d4e1ab453a80b308e22adc1b940e98ade03a2107c56f171d06b64cd85e50bc61abc5c7407f80fe29e453d8391096603845514125860205e203fc12514f229ec03f883301c211a40d680f7055d06b664c88d7016e1c8458187d50f7620cc35781ad1852042450f8b0119ea1c8c4998a73016a0a4c6938a8f04fa22140bb8dcf070a17ac1398a9d17421f643f7809519fa22fc5da8d3310822a4429f84190e62083c1f28d2f14ca17a41828acd1825083e7268dcf1e0a0e144df8ddd1be62bfc399820e85271a9c53a420f9b9e2c6c74e83851d623b5c6dc8dc31bb237bc5828e1d0e6e1cf43a1870b0a1e2e94292870d0e063b3c75e896313e639147118e2e835b) (ReplayFast.packedGroup 6 0x250c3db834e97db163c1524ac794e600f456348c190fa201231ac4c5096218d20fdc0850982166c4dc89b5011a0a6c0fd452b94ea073c29546498b0a177214bc2971771171e32488c10b8d059e5948a7a82a305440b34beb89622c745b484fb02aa09e25b4c29b16d12fa634f8a7894cf299c2f44be78bd2064a5f2ce1703da2d825f1ca43146a2a82205c39f08160f7a3c1c3010f0520e648687bb104e22b423e85ab0fae20e25f0c93d0c812f7e52087bb12e52a9e53a81c5154e071a3f8c93d0fe226b2120c24111e52f564988bd497bb27244c14bdb8af6000c409409b8136058413c4bd98a0625125ebc2c9006d2f5650486349797154406649e185922782228c45108b62a2a242c841090916fe14c85be8cc3131423c8660978330fc1fc8c3c964f1ab42348b2711092e5e53a818504fa010c3384b75950212c41cf8afe95a72724217458b9c2e38c439d873d0e862b4c2c54ad995b208da5b8c10101ee0aba5a3c3fb06a12cf629888219042390a59dc86512622cea50ac39f019b09e42de8bca818f031c0668318937b14ec35144e79486139a343c8f5142a26f43b28686963f1b643ae866696170c0415640ab815603741eb491d94e211b448e82789613161415246a594f62c243524ad584962b5221dca8109ee10ea56ac42309bd0ad613682b4954705540e58a9e940300e413349f79502140c2f649d5830e110a473c4c117810b1616286ab14ea0a0c024818906a10f4e1e98cbf016e235c64c8ad5198103be20880ee917722ec53843f98ca20fe2430c86111cd24ce3538a78912f225c53848ef87060e343dd84e891a3078c4774045808a29ca2cfc3af11a107c62cf81f0831f063c58f47758b3e1dd2496c2af14f103e607c8a7c92372e5c5404915820a2a8a484c91b14f118ee430863a8f931f24538404d92060132461c0f7161522a607b82ae910b280453a41a98ec606a2440c92d13a90aae47c82aa8ce719cc53a417790c205da1bcc3791151145e28b8a809037221454047af90362dc23c9c6a714f11ca63948a808c83218c3c9452d90ca24ca24bca810a5a125a31aca810cc22d1c320430993ee2a02038c30900e10ea6141863482930ea40a443e787ce29ca0f5c2c10f5d07860f081ea8ecf28143b347338e662a0236fc8670dbd162643385888e1b2204386438986ee0e22409c8131c6d15c60808107150228d42b847c98c9a230a2d0c9c10f9103f607e8908813f1e2454f409d84fa2454333408d87be02740d7405f85fa2cf2012c09f004a023202ec05d00be08122bfc57f0b411fbe3f78a7a90af290442b4a6185420bb245bc28f0af5026e0e2802901350bb653e82eb154e0bb2390ca35116d103e260829916e901161c1804484eb3b2c7818a6081df29c4207846d01de09d43904a478efa291a5e9c4f717a30e9415b46ef80fa0c6a100c07d03c20802376c6ef0dda0a925e7ca7910fa21ec157423986e20db4513406d80da018411c4bcd810601a411c4ab986e20db4205404d871a24340268ab897970a6c5624bc98ffe11f43fe84f4948b2c74522827894d7091c0c04a3382b213045198a6a977f09245df48d189ee133c47148139c72273c409409d91a202723bcca7d057e2f22295c04109510f2e1e68155079624e4037852a81df03bc3bc85bc979311745144bc794e60e0c024806289fb0e7420584fa89e313c427e4bc580ee0c7245dc37300f62f0c079831d00ee22ea5e1c37300f60c625e0c08504052efe04281fe96132c243424b0b94fa27245854bbd85320f6a472c86111c9266e4cd8a7895c70e0c5714029838a00a41a841a784da05644438acf034d2eee35f8bb7959e06fa5d9c75d0d6611dc29b858f0f412eae1b98ab680b701bc02d832080e301ec0384ba7810a08125d2ce310e761cf43a1870b082a18bc3818ad39d9e3af44b189f3119b255c72346158c2a11bc359808b06ee0c62463c8c7119a2a324eac795124920e64ea8838806b100c3b080350bd6383a3bac1f116711c065a48b710eea2b4c3804949929214f2491ce430a61160e36c892285df0bbc52b424382d209f412144e18bca178c240827309c2160a5d0ca7103961e24236891d810203ca1b0c87712390af615e8360973b057c0e44b9b88920fca5c7c07b01e52e065048b80970f0bf44fc4b8383de093c4ef4b8190ee244a3abca790eae1da43554b7b94ea061c22e8a00840f09a41034b7582b216fa5b8ceb11d4e3ae43a08ed1170d2bfe57f8a8096cf18347178e450e6a27cc2238e171c5639045b3484799de22fc685884696db29f448187eb0f761ad25b5c08300da0c6a5a2c2c30fbe14e25a1c59511ea2282599c38d120e0d92022ca7304ce1a0c02280629327166c4dc81ae83e3100438b8cb516c633c42fe899303e1222e381888a965b1a0c14442ad86e60ab2590c46912f1183e67e860e90ab2154762491f94e6024c5b5407980f2247a1c3c38706fe289a58fc2670efa2a0a58cc09502292c4e14d878895e729c447a859692970e742de8834874f0e9c5794621871a02543108a73016a04a44f4488d9b72252a2d0c5a10c790dde1bb888c8c6b025431a811293eb1d74260808504e227d20eeca810dc207720d4c27102b206a2588c1e50db20812582ca8110ee17b2581ca7d0faa2724581458d91d621dc2c64a6d950228d45364a01839e))) (q (ReplayFast.packedGroup 6 0x1842209caa308d90f864e483e086f718641bd8ecc87c325f44b8841307c115de3588a7885ef29d4232816905ee09f40248bb689e332b41e9800b05ba33d43918c13080217a467883e316ca1064398861f1be637746dc8946897f041c2818914892f383c37f882088f729c43f28b8e87b72fec35a402b8056016408b4377950212cc1cf81e315fd0c265b08b850bee1be217bca750092119448b42e380fa15da163c4c509620c22153c31d06360ddc14e86a280a7014c01388b883f70b1c596877c83830cac1928a26832712fc137837109e1054e43485ce829b290c51a8496805b0b0c46d836680472a0453c875d05ee33f460b898b183230442008717016e33d445f85f900161c8c20c82e3032627240e087650eb21d8c138830114f61ac427984ef1a4e2ce44df802d06ae0a240a68941004a26540d4802313d5053654084b71dae243471181e31e0a2bfc26e8eb11b721d1c3578b1b10aa3a74528814d1c6e38e43df8329054d053656f8e0f09322b92016c6b115020c0425b890d03c63c146dc802d0faa0c040f18941135a1a9c3568a7514a205641d5899305c2092c3418239070e30741b3402d95fe13747588a430f761d1c58d885514a20564100802d0002003c14c82af17160f6c2d580e515ca22bc52b836d06520c82016c6ad163605641008a331d3a1f540a98ed7121a388c0a681fb04ce1a0c4d6802d0ade204c2d5847b15bd12662d5820e854f0a9c52b447b95ca383a0e0c4f71501064e5838c191822100438b80b70016305c67a8723117e33f453c875d131617e420c856919ce1d8c40d85e90db62b6c4df872d14ea19ac17b89c90f763ac471182e31502078c138819305c22a020c9c19308b211ea0c9ce0f02a61b2c18085330a32290c1f2897b02d606dc5ed87351502078c25b849902a627447078ed714ea09f47828159075608041338d27030a010c0c981c71b8a073c0e08b590c1a38bc72289f3088e205c4b18e9d163629ea23dc90d1502078c180865d0a2e2b943198a3307560c543418369112a11ea40dc6a714f11b2e4a0865c8cd72a0426781e30d950bee5db835085ef305c60c8c1108021c5c05b8cf5117e33f453c875d131617e4005872308322d9c71182e31502078c3b287590ec609c46dc894705f6374460b8c191822100438b80b719ea22fc67e8a790eba262c2fc8db9128e3774005872308322d9c71182e315021d943ac876304e217ac33584f709e613bc6938b39113a187c39a873305ed19ae53d8a79162e18ec3ae827117cd0bee70784b702a6274429982fb1c1e2a040f18153096e27445d4860d1c5e1cec6dc84f709e613bc3998d2716721d1c17b87bf1c6e38e415383290cd50bee32e881b12823ac43a38b070bf210645b3853314f63c146938c2113a61f7c2d087be85ef37446e18dd91bba227454081e31e0a3ac43a3885518460bdc17d8a5714a1308e76b8b610c2e38bc72289f3088e1d0c38584150c5e1c0c7678ebd083614c472086a71c5617a470c8193161d308653e8a8103c619741d683ab16b52f9e53e8a8103c612cc0ac8acb060208041d683ab10622a425b3c72d1b72251a4e9ced7167226fc4e98ba916cd21560f1885505222944122855493a72d043538be6911f274c3bb888e983f38ac5a08e1685c729e47268c1d0fbe29ea051c469139627241a2857505c629d417380a30f1130764838a7b150e21d443c82ae9773241c3ef8a870d5e2ee260dc4690951306653c875d1502078c15a42f185e20bba60bcc1705ba1a9c53c4c178ec629e2514ca2901460b9a151ca7d07060a8a3bcca7d0ef20afc1c180490146149a334ca75195619a4600456d936a1e542b646439486120c3214a2f8fba2202406c3771019257e0c3895e81ef040407b82ae937b0a744de467f82d619fc51749d1802e007c4e845a58b4a29d260ac7590eca2a325f8c7b90d7922de45b88128f7f2fc471b43b5876a1efa397c37305e51b2e259839f0d951cb6396872f0bee3772607c8311615171e3ea87bb17c2171a606c6df041d1956200865498170c045ff46478b5e24343234bf782d22fda604c1e50d55301e27784f31515301653e87d5103d300e024838312990f361e483cd153d245e53a8169122d06ae03783190f12038c0d54c01996a2d8a5ffc83117552d3603d869692eb007c010801b096228524b9c975169a25ca5feca790ede1aaa5f6cd091a3d02be0958327015d12f653e8dcf070a12f20b3c2bf02cd2d1e2ca861c93f7179c11143f787ee2d1a290c521151a27ec4fc4aa991be2922464c9c90fd626b234dc7df165118fe3c48aa68b4b057c0e58aa6890b1514242409b94e6169431f8199115d00a60b4802911922aa4033809a846f05a455482371486190a111c75d17d9053634d814d04450a8e53e82a314a52fde5fb8a7497f705bc350467d8cfa2614494897497f329d40b28bf788ca0d425dcc6b112cd2af643c8abc8f57058c3d54295852a2ee25face37065238e2425c7590549171e52086df109516462c885c682cf0b0c0b3414588ce05125f9ca7d1ba207bc3984ba994fa37440f78ba88ee72a043758b048c9f29cc32789010c7d1b1602584690d8a0d42097c773025d1b8e371856915b51a463488a728e8f28ec3bb89c70e8d2f565ea8a80943711a450d44d7848e135a5f8c8c71c712fbe29b86149287) (q (ReplayFast.packedGroup 6 0x29f400a801310620a8a0cdc78903360a6c06a83d68f571e2413c8051093d14ee29d8a7a880310045b185531496195217dc6a714f104ee3c4813b04f108c617d8a74845708ac11881c68247240c09147a59486133c4bd47978d3e29e23c3cb89144615a23b2ce2f0e761cf44668e2b174a27cc7628ec70e2e26442988bdb1c811d7e1b987868e5b29cc61388a30cad1c864288b628e2f106c597470d96de29c2380c85116950be62608a3c85eb281c432892e858b0b144e186aa85df0bbc17c85b085df0bbc17a46fb8cf622fa37cc90d13ad174e2e989da81332d643a6870b082a18bc3818ecf1d7a3ac41cf80988dc733f42b48d0514d11b6e0848b630aa6292c42e4669870232d42a98669193221721f0c66b0cf61c8c45f83e08a4324ac29043f187020fc2306cdf50c19185e6fa86168c3f37d430f46d19be6185a367c9bf0e591b2e4df8dde8d47251c39646939a3a2ce21e9c3d319e51a361e98cf480170f4c00540b7816e33ca33dc0b719e919ae05b800a860b0c143674659860a1b6a319c30519e11006200868c8c57100438b410982121a3230ccbb314e1023e574808e805300a453a41f183e21b8a23dc01308f5055e4e581568c1f1f7c315460b92be29d22f2cc0314e5178e00e89d08447272c50d41df844629c20a8c1df02a112e625c8ad48bbf285c3af45db873e234207cc0f914f507760ee8a808afb219c2be400d817e00322b2c56514e512fe08084be8adb15b453d415382a629c22e0c1df0f55163e4838abc8b0703045eb456b8fba2f8207dc0fb1185138608088a8898b218c3cb4491920e259c47044218b1e2aea1c5c7db10ea22021a2c7d3113d0cce65683d305ba0ccc69386fb16ca0e2c533834487e721f436843e196ca1bea1c5ccf5117d0e060848716868b33d467883e2866f33f42b48bec8667002c67a87228623140c45941dd9276077215ec45305cd0a2653c876f13350a060d687e484bf09c43c5402b805609e20fcc18302c6071a0dfc60b0bb503be4468a7a801b0c0c144400994e60e0c0084007817a28d40068a710bae172c2e885d5090203bc53e87bb0ea61d44357850304e627e415e8007056e0c4453d40078922122c139850314fa1eec24083a5073e0ecc56989c90d4e00242e08391037e05ac12d81b714ea2a1409181890fce097c0fc838d11fe2a341b2800714f61fe44f8861106da012c140815907b90af60068a710ba217540778a7d0d5e140c1398a7b0fae250c3dd831105690ade3eb8a7a850329d453984210852109c545828100c6296a15ac7e715c1079e53e8501151a271435041bf8fd22492047c7cd011d05f62de8b1d15a505d63c4829b1452070419d832082af0d142348a75037e2b3c50d414794ea0a0c0b58bba81df03bc0068a710b9617442ea8481017a1a9c35682af0d5e29cc53a887b09ee11e4245838314f62a94492829d028e0044092414794ea29ec5398049070605645a7827d00c6028a092c2e1106103be0068a710ba2175c2e58a73070602f415780ef000212541af82c10bb103be0068a710bae172c05e8a730d4e29d41c1853906020b04144883113d61eaa03cc29b01560c6a006c07909ee003453e82bf074a1a9c15b8a74801b1abc03c84f701de01e427b8157001a0e344868a73024903be43f887710f6140c5168147139229cc0bc88ef14f5003635787bb146a22b40ba85c10f7628d44568079074a272435784f7001a03bc259817d03ce0afc15b41e782ea186435a8a73028e2784139800107222e6c133417d8d4e29d20abc0790d5e0e940068a350bc2178c2f2890312aa15ac2708a730902000414e815703ca1b6415a4157949a243c4ad817d0892272414e87bb098a256c1f983e1057a055a0becb9b14ea278413341578cf6048e1ed817c81df24ac3dd8079001a28d405e875302ae1abc281858313f2131404381e7148e178c3d28a7a80f301e43538a7480f31a7c0778a7d00f21f5453d40798d5e2a145b885030ea60cdc3568a7b01de29f43f3800d00f227ac018888680f324ec51a80ef14fa27243578b710a061f9c55184b30f7601e453980bd04fa0e043f38aa31276048c090833287030c1c025803d09d20e345378332866f25644894333952e2fac569430787260e344a440ef80f229cc006830701de302c17040ef8bbe1abc0ab85030d3e1ab43538753060e01e40068a35017a178c2eb87e112aa1ee4386829d127627e4262889101de29cc0248b7881df2b143078a73009224ec06e863301ba012449d838d066e0e2c1c08721104e2e840778333124e25cc4bd816b08d2070a319c63308d226b42cd8413022d18ce06e8a73153209f2307c30112710516140838b0289177e49d8a350ea61abc0ab850313f2131403c8a73001a160c04381e71816178c3f08955110229ea0f3c1e71241176e4b0860e860f1a9c53a407994f6177c2ed86af04e6083c55284bf06020dcc14e8786802329cc024891e801b003403c8287017a0b0c3f08658801b0034008830700f20a1c51a80bd00e229cc2f0817306e629f459989c9055e1edc30c85108c570b0c3ea8bab14f918a63498a7a80f311e424780790a5a11e4246828714f618a43578aa48c53055c5e1829d050e12fc15746198c5618a435a461189de0dc41b245f99d3a3a941a3870309861c0420a45e9933a17cc4f445cf8116) (ReplayFast.packedGroup 6 0x383c306833316ce370c3ac8e231c5e1cec0a78a8106023ac415d82c10f3619c44518f050c8624a44c281670d8a058c41882870f4639340b985a71585190e3b78cfd11461a7c64c8d2714fa388c31c8e9d17c6192472681730c8512b65398a7d047a0aec0a78a81095a1a0c17044ad94fa08f40a784ac903b304405944f9841e11ac4ed44ad95020c041608009095908f676b86c30d3e0ccc6938cad0c720e0465a87210d1a214464c885d16a20f8c5b28b6703121abc0a5875114f6053c7828a811ba229f47118283009608f43bb876b1146188c3b78cfd17ee341475888f7106622f470783010a661834717873b09f2266c40e8287111207ac256481d9a4e1b0c6568639070232d4390868d0d3e214464c885d16a20f8c5b28dd1117a29f43068e2f00960a0c0c48bf7130a39144948ed70d5e052c157802f0f4600043628e4d02c627cc39784470882304429880b3183e390227cccad070232d4390868d0d3e214464c885d16a20f8c5b28dd1117a29f4357818917ee20cc707860d1c4638bc39d8a8106023ac433888a31e0a13e43308e4d103a26fc6088e9d016626145a08e17158526fe7118e4d103a190a11eca73047a030405f814f150211c44f5896093370e0465a87210d1a214442e8b5107c62d946e888bd1066383c3068a810602228c782875d1d3a12c417084a107561f9460881df111202cc48a8aa51682162c369ce4d11d61242330c7df0921190e3b285a79822385c0598b408a130ffc52944ad950212c45c6446f855e00041708682847b29f453d8a7307062d140a586af0a72259c3a8804b0752202c157856f0b4224940a78a8109f223841318b0b05060e4c01582e1135a26fc4db8803145616640a9414f94fa29ec3ae89c5029e1dbc3b487710ea2052c357899b07e60b34490892d0a062a9423c818908dd053e4e28a7d14f61b0c141804b02961abc2818947031219c451a8959029e18dc318851d0a220aba0a7c5ed091e122c0a7848d0a5a28d449d86610ea229f41418a73070608f419f8357016a1a0c0008299052a0abc03782791112202c04a8ac6847b29f453983830bda123c245814f09ee24ec3218a3503121abc3a88283047a00241d48831101600ac1578aa500021ee4284826712f6166c01d8bea805729cc234815715fa0b9c0af802a88df1b4c4ff8669000229cc1c18a390ece1b0c141804b0b421e443dc84bf151a237c14e81f5012a169c38a84ad0bca02fc060868308de27ac5fc827b158a26444b941f58f7207d428849c5946a271431b86310a3a144415749c592762714539804b05061b0c53e893b146a29ec003838302961abc0c485030ce2293c17089bf016a02fc0608683106227ac000829504e622244e1880a938b17b42b8887d055d270e1fc8b18937f0624539804b05061b0c4a38a7b0eba0ea40318393168a00444058c0f118a20c415788d111d6028c3c887b908de09ec4bd81b712e1266e4cd8a80937701dc28a499b8ea2052c35783f3059a0c424c2c671128e24a471b8e39139e2f6c409832d0f1226145938a1f038d262e0b1815692fb231c45746498d5e052c4b386370c62192426882ae92db22f430649659b861f324b0c4b30941257e3118a7292b70e341c1881491532d4445441a183421802413c8271731101e0b684068c7330a431c8c2692b3282447d494992fe26042d1c5a311be177a419c589041d1a663a888330d31251e0b48465046124be0b484d9125d250e4e681ee925f06c4118492194120fcc547887b1259245e46f86188f9b1b2c3e6486991ea21a248acec51d8e2a4c29f898d155123de69384ca91db01ac28a4897912e2b241fc84231655162e707858a91b7259c15b415d82da057443448ad9dae0e1458d88291d3a373c39e8aab0e8620dc45648d18cbe077a237c16d12d9101e0ae846e87ff0ffc2038230895b29cc1d484ac8fa33c140038f028d330abc3a789da824329cc04881210a7919a615f8bd285eb1f4434c405190ee0ada013c02700a2045a084c92b05e903d61c08109196a326407a8cac802b19a400a486590ca27e200accab14ea309c5388c111146195c00a48c394e2304445183f08057018c01547b199fa15a43d848b389ee2c1a44dce45119a273c5f2460d91361832456ce2f12ca222a454cd05099715a4511423d94e6024411e44c78996131c545489f928229b23dbca7d0f6e0f6a44ec08711d9184e1908939063629c4045885b0eba184a448cdb914f618b43bd860d0b1522364e48b6c91131d7458448878ca204f4538488188ca23da43fc36d06e208e45458453095121a63ae8b4690c712c42504857845a08d408947a384e6259c3dc87a2847b08f44ee4645938e28ec322485593c62794504834f158920861a3882c90371edc43d8344902f27ec5384345921a215a082c105074a29f453d83451286112457043458202041c28141f583ea22c215bc8eb0689041653e8105020e0adc34c8a7a8ff31184342c15d0d09048e0918a7c8fd32c3c46781ec8d331e5434c43ef95da2ac200acb51198232fc5398c2707de00522dbc5b714f507be0f789ba8fb72a0443d88b28eb325a42fb861e8957172c3ac84aa864f289c11c832706391f5e1248ba68cd332ac33447cd906e18342fbc5f71bb10ac61588ae705c90a7e5398383053d0a8e20f8694802b2d4444486328027))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c2b0834f0eee1dac31186370c62151416f8815103e22bc465850086cb12e41c7434f94e60f1c341816f12b60d92163c1c702d60f9428c41f59282140c2498487073e05f63b387d50f960a0c5698b1b139228d428389f902d627fc0e3817d0ed21dc41f9892d0e2a07d4546417d839e06dc0b5823f0d121e240be868b000a170c4cc42b582961abc4fb429186020a44296896085230a4456581e285230c04357802d14f61f540c4814b0ea21b0c141804b0a060ad42a381cd03a2137c3b787690ee20fcc4968a39124229cc16687b512ea1f2c52689f9069e1e2417e885500de0a4420683711572131c1c3846314610ad6357814b0a0600b453d87d51636272451a893b150a141c163899515a606dc5b48a7b005a1b0c141804b031205ac0e38789051a11f451a86af0296140c49d82c713921eec180869f0faa0b8415a885b100201bc25f8299055e0a1c28e8267008a29cc0608220856b0c0415a815911c602144de878b099a1324137832689bf151c0e6830102d2133c497823112ea118c258878900da2f3418e82391572095612a84de8287171c2ea8142825304a4434414393921eec141804b0ede29042e38a73028614d405a886902520e4c29e838d15ad153e025879d08ae11dc541895e85af0b5c54842df9146393474e875d05be0b5c4078ab518221fb448a86751b7202cc7078dc30ef614cc3e6858a8a1329cc3418125152113b63ea8a730d0601c4049811300122f245d744e58d8600b4540839f12820c0402581470766290c28c43db82da05bc29b83db07120e340bc86148367250421a8147076506863dd875d0eee1dac31b86310a8a152428e884909da146c272883d107e06cc33c82fd03421e9a25cc60716b20f6c1c6806287130a74352434b8eba281422a423d974a2c543b242218ffa0e2435040518bae01420a7c1bb1291032e4e781ed161d01a63f28172805b00b40a78a8109ee2c1a016c6c30d3e0ccc6938cad0c720e0465a87210d1a214464c885d16a20f8c5b28b6703121abc0a5875114f6053c7828a811ba229f4711828300963b5c11e8af1005a1ddc3b588a30c461dbc67e8bf71a0a3ac447b8833117a383c299860d1c5e1cec2568e4d00d20d2c1ab833f0442261472289f3088e1c5c2988e4109620b847158e17168202cc0658c10844312b41c08cb50e421a34428885d16a20f8c5b28dd1117a20cc707860d044212c417080ca80d329ec3a8814b0d5e00b42568e4d1a4e1b0c6568639070232d4390868d0d3e214464c885d16a20f8c5b28dd10ede33f468288f7117a29f4025828303122fdc4198e0f0c1a0ccc5b385331c4638bc39d8eb10ce2188c451876b0eee053c540823d15e23b5c782806905760b046dc879b1b8637642848167130a1b14722816313e620c422387170a6239047158e1716822d8405981ef00e63042034c6af095a39346568381196a1c84346869f10a2326442e8b5107c62d946e888bd14fa06245fb88331c1e18347118e2f0e763ac433888a315e212e44c28e4513e6111c38b85311c8212c41708e2b1c2e2d040598c1106e601a2065c0cb0c062b72284cdd114fa36e46e18dd905820aec3cd84ad1c9a0e0465a87210d1a214442e8b5107c62d9445e88331c1e183474e822105c21d944188e1700e607bc5b044b9895a0e0465a87210d1a214442e8b5107c62d946e888bd1066383c30688a315e212e417084b11d3a0e0465a87210d1a214442e8b5107c62d946e888bd14fa383c3068af11c460d3419a8e4d0eca385c5a080b300d2304225cc54f044112b6475866084433a744198e0f11461d74608888903be02cc55289151682385c3698ba480d307ac110806f01020a6428a879b04ce01a418942219ba207bc5b08dd91b72370a016c14f150208f4016835714fa0492016c23d14f600b402586c3029e0882092c009024908964a4861884432a04578875114fa0a0c070ca73017e030454089eb096202d41c181890ce211bc17088890d06276414a83f90f1204540e38221045e126a016ca7b01c20a0c0258a7d14e60e0c1c983a90d86053c540823d09e62bc40c487510eba19c4015802f16521614405802d0c1e0a9409a83f910fe132419584b881c31b0c34f8d27195a18e41c08cb50e421a344288c9910ba2d441f18b6514f6052c02580e10ac21e040a78a81047a13cc2778af11c462a04258869f06662d9c3a886af14fa29cc1c183a909f2383c299828302262f1c2848eb103123c146e88009005612b442b82250456126c3c489eb053607042d38a82895b0a0c5e381890ce207bc170800909623a743a886af14e60e0c1d484f91c1e3b5c67e84ad0d5e1d443ae88eb12ce202c3f982af0ade098c00087b912321fc43648267053a200c0dd879d0c2912b66828e4d11ee36e445e860d1b8612b22d3c53b0c2512b64788764847b3b5c361869f0666349c6568639070232d4390868d10a2326442e8b5107c62d945b381890d5e052c3a88a7b029e374453e8e230506012c11e82bb1b722aac25687770ed6228c311876f19fa2fdc6828eb111ee20cc6e18e0f0eb21834717873b0b4e0d6c4cd8e4d130a059c56186c51c2e058c5a087e51039169e6e88d270d8632b431c8381196a1c84346869f10a2326442e8b5107c62d9453d8a7d1b722aac3b78cfd1a0a23dc0a586af00960a0c0c48bf71066) (q (ReplayFast.packedGroup 6 0x3de53e80f711b50d96025857508d2052c15784910f7229cc4b8827d16a50c9e49483268127024c0388625155a1a5a193c14b0f450b7e2eb802d0eba1aaa16bc5d70d5e052c46d41d380961ae40e98574858f1b6454042b599fa22a2148c90b0c8909563dd89c912f606dc1d9422583d611c20facc270db62acc0d5c3810df6214407541a585c2247c133417d83ca1aaa0aeca7303b20fa20a1ca2b1156217c2b241358db22e02094caf9117104865ce827881d72d4437140e3857e13dc5e8402d8e9e00b2070ca73016a048206eca730d060024133407b95020c0456583ad076101b600683a6806f29cc04880630a7a0cd403d402d805a052c0d0402d825213dc53d802d163601b43b786c314f600b4094803700961d440a581890d5e3034141854714e625d43c484b115e21ccc04884cf091e0fcc496850304861ed41c88b6a80f701dc476406d85061b0c53d802d0252012c01b8169046213cc2778af116360fac0c485470ce201b4296873280db073c2678169096228540368bcd04aa0c9a01bc12914f6349c578802d1c461b0c0258b1b0d5e1a7c19987510296062446d817d1e0a01ec4a08475091200dc1d683ab14f604a4141875d0096165447a8833041e13e45398287012a1a0c4f581130692153a01bc037100e1c6201bc6c3195a18e41c08cb50e421a344288c9910ba2d441f18b6519fa00dc68284cb0d9d00de42886c3195a18e464c885d070232d43908b5119fa34142658283009619c4726868d07c62d9474e8eb11dae0e14707853301ba383c42886c3195a18e464c885d070232d43908b5119fa34142658283009619c44e48941132a0eb41d58e4d0d1a0f8c5b28e9d0faa3b5c40c8db91b861f3471787650e76385c39e87ef006e228c0598c110fca2de40398bc305360f0c04f4037875a0eac7268e9d14e61a0c1c18125178e00241b389eb10b62a0c01b89bd1026026206ecdcf117a20dc3b28e1716c237646dc8dc280f729ec0168b1b0252272403d81430962383c3b78a7300961b0c357814b02fa3c143a888db1c9a06246938cad0c720e0465a87210d1a214434f8c9910ba2d441f18b6506663a7475884f309de2bc476b83851c460a0c3388db90d4614cc06e8a7b025200b43ea86af1392052c03d8719100e15bc143899f17be1c6c58d82e109621dbc5398a4100961b0c0be875111b61eec5788283103220a44188c0b071222bc0708889158a06645e3892681bb373c55588370eca385c5b08dd91b86078c26e84c9046608d40e381d1070e23744a68c110ee90266510809880f7012c3618a7b005a04a4357814b02fa1d4446d8e4d1a4e32b431c8381196a1c8434688510d3e326442e8b5107c62d941998b1b15e20e14711828319fa0b8468284cb0d9e01ec47a85eb02ba20cc235820f09f215fc14380950a7e3c1474e8eb11dae037453983831062038408940dd9b9e22f44b487350e7a1d0c4458ecf1d7a258c4f98e451c5e1b445b08dd91b72370a03dc12914f6349c3618cad0c720e0465a87210d1a214401687d50d5e1a7c64c885d16a20f8c5b2833319fa341426586cf16360b841418189009619c40a5817d1e0a1d4446d8e4d1d3a3ac427984ef15e23b5c1c28e231c1e12c42998db91b861f343b28e1716c21fbc6ec8dcf103220a403d802d103229ec58d84b102520b8436182830faa1abc4e48189009619c467e87510296236c34f8c9910a2349c27984ef15e218e4656859b132a11341c4856f158a0a1c06e8a651816207206eca730c4622241b98939063201bc06e80e3109d01ee07587770ed6228c31880b318220dcc0f5807b050e20c41338299052a0f64037884f034a06aa03dc4b113921eec3ea82af0ade00043e589ad04ce1e6c4db807b09ba1454521897c81d70b840c486710eba29cc1c181f5050e16144188c0b054a03841b3839307f204d414d887f01d6225a0faca73070612c41708189055e11bc000812506ce2f1c004826710b62a0c01b853b137a09e430981b381ba2b120bec6af03121d4424784831276140c0be41298252052c0d0c6af13ed04a609481890d860a0c02584d903422904094802d0d86012c0d9802d14f604a425889c9060206843b78a7314821dc43b487bb02961d44361828300961abc4d4880711b625ec0b581471172116c21c836910b60dcc11c8427044a20d20d0c30114f600b43a8814b0d5e236c09489a5134226a43ea87bb0d861d7421d86350cd22b4c28381a1036e1a24539868f07b615841e341298d5e052c0fa846b14f623d42ca82b50522250401687d503121d44141875d0096272410788330d3226b41438a73012a0b841d589eb0d0604742a78125176a1ffc094893483eb0ad4148839f00961b0c53d802d0ea2052c0c486af056a0a440fa8f050602383c3ea89410f96214431c8cad070232d4390869f193221745a888db1c9a3b5c69383851c461a3400582831d622c6c3dd89c91d3a26b41d583ad136e0b1c302876f0ed21dc44038a730f7e13940b5868305ae071c6e781cf1b720d92163c2b503c6012c14186c3005a21440c48d271dae29ec3a8814b0d5e236c65686390d3e326442e8381196a1c843468b5107c62d9415a829112820c040fa8b1b19fa341426583330d9e0b1c3ea89c9135a26dc1d683ab0f763ac47828aa117c6133426483e50f4a08e40a381b70d12) (ReplayFast.packedGroup 6 0x383c6dc8dc312ca38bc5d2873b1c2e1cf43f787430166222c6088ecf03d61f9475e826712c60c4c4f980951c8a159432687be82871724577814304a906ae048811e813300b403d84f7008a0a4453d87d513920e143ae86af0d561a7c16b80bd0b9617542e887d109aa1aec0c483330ade16844ca89ad136e00de6938c9911ae0b7433d8851195a30a442e8b5107c62d945398e4d09ee27243dd84b11d3a3b5c1808e231c1e3ac4025827d006e19c40d58a7304fa0b8400084b10602012c40c8829024a0e0c06e80e715c6045c0898a830076216c04a853b04f218a40ea855b09a20cb45158099054d06ae6e787310a6636e455588370eca385c5b08dd91b860ad4403897702b205ac52281cf038d02662cc85ce808b02643a9875d00f613dc3578a7b01321b5c55286d91e0a1b3467e81e51ba229f474e8d271dae0c047118e0f1d62012c0a586bb0d3e0abc2b78cad19320b74199800110a20b840c488d70cf622fc5b28b670a6606ac707807b0d7613dc34f83331a4e326446b82dd0cf6026436688bf16ca2d9c299818905c21b5c15787b90002052c2b7875d0d5e29ec55286d91e0a374453e84b10602388c025846f008a2a94475866106820d6435e80dd053a1e7454183190a76136a022ce4d1b722aac022862501ce1bd415241ab94e6309c45184ad10ba393415a88bd0c1a38bc39d873d035632644288a7d1d3a3b5c707828f104a1d9470b8b4115822cd40f587e504ce09b43af807301ed06ae0d582e109623a7476b83011c1e07ac3f28267178601cc6dc829b1b861e246ec8575079a11a476289ad174a166c70b8aa3126d06ae37a8c11080e02cc2bd861a82db049401540f78536213a073c07117fd02666e8875d005a01ec27b86af1a4e388c7078a7b00961aac05e85cb0bae17542e887d109aa1aec34f818910a230a47268aa50ade00046568c9905ba0ccc1c0885d0cf636e45a883e316ca2d9c5558533008b29f4539838309623a7476b8e0f05c2049400481a504fa01140158b97007607bc4d68279102620dc2cd829b0e6a38bc39e8098819732d4390407b80f6174436b802d0eba1aaa03dc0e700f62a0436c8a09146a2b4203dc07b14f6039c58d80cb03ca1b6419c40cb81ce01ec53d8301163600b43ae82df074a12c41c384a080f7039c11080e703b20f041e28dd114fa01ec7268e231c1e29ec3ae8301074a0eac1d68ed700d23044428862b0cd603dc0f286cd0db21b5455285091652228c2e5838f1396309c65688c30cae2d8c0d5868d117e1c8c20c8b670a66349c0b683a51a4e383c59489cb195a0eac53e83ad00d2230c5b1868d0d9a22fc608862b0cd61c8c20c8b670a66228c36c8f0519fa3b5c6e88e4d026236e434f8c9903e2370c4b28dd91c5e226c39d89f3088e110429880b30612385c56180cb092d05b615a83c7117a18342db8db91c5e370c39d8dd916c2385c561816d0af503de53e80f684432a0436c8a09146a2b420ecc15d14fa03da0aec1e50db22b2a073c0e70ea6039c36c8a810d9a07941808aa10992133436a8a7b06722a945f18acb075a0eac4a08ed71e0a33f474e807b005a1d7413287bb13920ecc12a8d27135a05ac3608689137232b416e868f19321a3445f856111ae2d941f0815d10a20c047268e0f14f63ac43ae850900d2228c2a2838f18220f1c29f8c27016636e43ba8dc50c5a1a8c365861f112105760ae868304fa08841a7884915de07643ff8420869f0eb41d58301009613b44f58bad050a071c11c834e84cb21440f286d915020c0456583ad07560ce476b8f050d9a39347118e0f14f61d7453e8dd10a1201a4608838f0c56309c33588c316c619ec37d872304ca1d740f286d915022b2c1d583ad14fa0c04284838f00d2304445183391c9a388c53d8eb1021e04c4412869f0a7e32646dc86cd19fa235c335872508021bec3738ed70db23c147078c2703ea18cc5b38d050a660e446938a2284cb36e437383c70b6e1a7c3988c990a6607d455588371c5e1cec39e82650dea101a1e3c13f102d0e3e341838f11890e466e88a7d1c1e370c4b28dd91c5e226c39d8b56871f0c04341880d012505b60b68bee8713012c0b586c11171039e1c4875d005a039c16f830109620e941c384a087132a0449d8571055d0e1e08282ae85bf1b1c35540e786ca03dc16f807b005a1d7435585d50ade1abc18080e717c6078a073c75d005a29ec35584d50002172c614838113921f544d689b919321b6c33d8d27136e19ac539827d0fa202f46e787bb070a214476b8e9d1c9a388c7078eb1009625c412a897b0d8232b442e8b5107c62d9407380030f6e12e41c681a50ad236e45cb8bdb071d039e7078a7b070a373c3ae802d0d56172c614838119321b6c33d88510d8232b442e8b5107c619ac39184190e6214cc00387d10baa388c758857b078e1cd42ac855d0b8a150433b80e70d121c3c1c3860104b628321c3c57b139239347118c050a7e36e44564365950224ec2b882ae85bf29f407b42659d6215ec29f8b5481ef03dc03d82e1060200b43ae8265057614242e586aa84cb00b43ae82650d5503de540893b0ae20aba03dc2df0db22a041808a7b0daa164c0f288eb0bae2f8c56589410d4e06241b280f70bae2a0403d835b024a052c256407b8bae2a041808aa10992133456583ab047201ec539814b0959))) (q (ReplayFast.packedGroup 6 0xb6c16c826687f310cc75883f91e0a1abc213443383aa0c041cb86af084d0fe67078c130c5619ac33d87231b7219b432a8b5107c62d94351853319fa0ad46e189651c5e1cec1fc80b3187e30f4136889d03c605644c38887080f0a6c2d843f99b72383c3f78e171c5623344f98447080d0b6616c8798865f075418080c714e6183c53d430b94fa013458d8a7a80572724539827d0706012401540c7818e131418580b514e61624157430b809a0c2c0638a7b16362ca435786b1106629cc13e83830092055c015816307c10c2e0268a7d163629ea063c433087207ac0638a7b03aa0e2c35882af153a1774064c28705c20c2c13340c7887201340ea8a7b16521a7c0c480b903aa272c593818908d20b6a05cc0b903d60c041b982e1096227ac3f28831052a0a64063806f06321e2406442d19bca007c16883f885b705cc27984ef03d60c041b982e109620b6c45d832f17850b6e4f5883104ce0a541b3879906fa0b6a21cc04d14fa2c6c53d4433809a075453980b50866012453d8b1b008a2ca2219c04d14fa2c6c53d442d84fa0c040738bab0306058c1118166884f1b644ac436385860dcc1b18ab6884324a44d789c113590ade2eb86b1056d0b6e16d83f9836a15d207fca8f0d5e1ac428140bb82e602ec07f436f94f636e41b7404d809a13dc0ea409b918e1aa2026c3f914f601345398a7d0f7627240a1809b03a905b63bb86aa828729f448684e8809b075453d809b06e60c040b68a7d028601343dd89c90d6910664468a7c82870b0c3e983688137050c04d44139b8612f470b44078e2e14c424b8407081b08845874407892e3904587810d116d0ade15b86af12cd0fe607181d487e700f40e343eb8a8a192c32343cf8ba20f3a1f0c2bb058203721edc465031222121e6c047128d0f1e2c486af10c10f0601b8b02877f13cc0a2c4cd02890e5e54081ad0f362dd21c8ca810602218a1c7c8f90bbd0e1e4e6865314290e066dc8a7b14fa373c1c2884486f30e5c4ae436f9b8612f213bc6cd0ede09da1b2c40f00d90c261848a7c869f29c42e58131078d027e1e183bf013d0d2636885f70c2d0d0661f866518790cbe1e88aa2864f2a8c13c430988fa2afc13d42f3995a195216fc03d0a8d06de53e846112f625c40db8bc885af20c450042c988d2264c4d642ad81da20aa153c10d161d07660af81cb154607640e1429184ce0a745e141419a260934688401f8042007c0f7410d821a043c2db413f827e05042db4221802e00640f741d988d22c92064c0c90f8d075654086d917a907366dc87ef0c5a185a0daca27094e1e24040832f0639026e04d81e282f327cc7828b228137026c53d414d812a17920a5c7e1110504d65c98a7c81ff153405c8172813729c407f809b163629f40b980b903d6153417086d91412099c489800110fa0aba07fc09b0d5e2c6c53e8a71064e04d414381eb0a99026e53883010442026c07f845b08d207641b981d50f760534531814b03aa076404d8a710602088407f85450a920dcc180804d0f7611a40a68a63067224ac41381b50a05052e53980b504fa0da41b78389085a0734253837908a2132425140ff876e0ee4219872e8137012c538814b0442076418081d50f7603fc025822103b207542a5854514e20dcc180809b076e0ee421f82f28137061c5388373060201343dd814d125209541d98bdd02d61afc13d823104fa026c003833881ff29cc05a817900e203fc52389c9029a19cc3608a6281ff29c405a8373077216ec23d80ff0625099611682330461088609a833883b3038c53e416f82de1a120eac4cf073e1e0a0bbc95502ed06ae1be8a2682db0afc156414b85921e720a1c301006e133c0a186d90abd050e1808037099e050c003855e828700b43ae86aa806f050c53d80370ba215ac1574143806e29ec016875d0ad61aac36b82ae81332e24265407b91d6203201bc03700f5024e54085ed10fa0d9203dca810db217b443e887b055d00de03d8e231c1e29ec758804b060213dc76b8d270d5e00dc58d86a714fa37444288cad0126079436686d90dae33f47828327154a3934594869f08d22c9c64c82dd06660abc0c4857511ae19ec45f800103962d944098b670a661cd404c807b09ee29ec01b89b50eba1abc04986d7154a2c6c53e8b2912521a9c0c4804b08d215d415787950ea60c9c27984ef06020e0c13e846f02ae058c35280e702de12c402281750c4a0a3415286ed0f421bcc4ae409994e6309c451885d056a22f43068e2f1c8a27cc22387170a6239047158e17168202cc25882e1182207ac3f28267178601cc589409394f601ec27b8037163629f43ae802d00961aac05e85cb0ba200bc5398383001209f4015898b1061011653e8a73070609f40b6403781321d4c04c86d91e0a1b3467e86d703ca00b403d84f7008a0a4453d87d513923a743ae86af1a4e388c7078eb102961aec34f82af0ade236c6568c9905ba0ccc00085a1135a3934428818911ae19ec45f89b716ca050c27b89b705c227244ca87d50b42000419981e50f760e14258830100961a0c13e80370ce21894049830101ce1bd415240939092210c3ff87fd01261acc30e826706e600c4045879d06322ddc1a4829b04f2104c0d5414394e6309c586854510ba202415a853f0d9e14cc0a18a731146309c3ea89ad136e0b844288c991dae) (q (ReplayFast.packedGroup 6 0xbba073c0870bf9036e3578a7881b31a9c53c40d791662a0200ac01514e5034e43785d281a312ac53c40cf8d4e29e2063c087060902ee2258192813b0e8c0a84087880218ca004c00915021b642f6887d127615c41574033805a1a72004c0090066162453d856b055d00c63b785cb07d5002653d8a7304fa02d4018829f00920e0c1c98009024a08940f58b79156e069406880d9052e11b40aa81e309662cda018c0330062021c53e87d50d5e15ac26a875d15e21a7c27982cf139214b425880bb013a00b401b8c0916e902ee1b986af09aa29cc05a82af03121b5c43383cf0afe025418b80f5051e049c06980db01ae11b43e3829b0646289a043c04d14e600c457884f305c20784259815903c609b416780b506e6021c0768987152a03c44f58267049616c405d8bbc813b15ac26a8a7d0f7627243ea84e10d3a1ad454e87ff013a13e205dc41d11e502e65398071009a12c41708975018d00c653980330a5a00c41d289e108e212cc250409d8c4221a2018ca73006614b434f809d0b36069c018847103c2150a04eca7d13921f54019852d135a25041c8407395f6102a034c4490efa2752019ca7b09620c04019869f03d60b8403481e50db21b5c05d81890d4e0abc05c80e90002126c133807317860c4c14d8229045e18fa034ce0f009a00cc04e869f03d636e46938c9911ae19ac18082e101ce309c36d867b0e4619b406788bf16ca1a8c2998cfd00d23ac471180e31dae21441b98e4d0d4e32b442e82b512ca370c0c480f705c212c41808f050fa2047406488c0823b1ac4357850312760abc55280010522249207bc1391c2e1fbc08e875d0b96199c2d2808389620c041b9826d03c6021c0ac820b01ee020c45240f784da03dc44e41399d3a08f208ec26d182612c40598c3f187a22740f1808702b2082c09e8406819f00cc04e869f03d60b840c480b902e603a435786a7059e12c406786b10d9a001c49d8bd90e0a2ff2067c17309e60c040f580cf03c6126c2648233046a2a9c5a68a2710620df422f40e989620c044f5848900e62f0c04fc29b013d033e116821f093501a602682e103d60b3c258830106e60e7c23281ad05021e6c034826709e601cc18986a707b603342de8bcb030209441278a77089a083454583ff06fa0b541b3409d80660c0453980b51756049202fc1b3129d00ce707804d1d3a29f46e787d5070a27243dd805f1d6202743a380fb1606158c1e08849009632b46098141108620f441f869f0c56326416e88510caa19ec6dc8d2716a213c41f18b65070200cc180837301860472019cc2703121abc01986d9000e28d449d814a8067158c16e8851195a326432a8b511a4e18ac33d82cf14fa1eec4248843107624342428dcf06020dcc7078e4d1e0a22cc76b80cf09e6047400b8019003600cc4b58139027609ac3ba855501d1033e76b8f05195a002c1c284b1094225044ca814d039e00cc4b58065153e0f0c067414d9c1e181c45b8b3e813b017c53e89c90faa0c041b98a73013a00dc34e88430186047204eca7300e20b8404e411d8962078c136889d010e0564203820a813b0c041b982ad1139017e180805f0eba02742e58b03005a1aac0be811c813b01341cf8a7d139212c453980b512ea0b8413e807103121a9c04e846d01ea02443c482df0199047636c8b7481eb29cc08e89e9009623ba02fc39f14fa1eec4e487d501ea1d1c07d8849107a20fc26786af029a13dc0a786d9000e24ec2818a850f1e26dc02f414f873e1ca20a6c74709620c040ae84a10a3e001c51a814b8a061e3c5c340f5809a0e7c258837314e602d44ba82e100e2031a074c4131749031e5d0827d03121a9c2a3809d007a247204ec155172e10445de8266809b031c04e804d03220f1c5398383009209f44a68095072a052a026ca7b009a075404e856b163629f42168a730b120aba04ec09d01d21f7c53d40e981d2075407a869f031202e2074ca7b01ea0754180809d05860dcc1b3837d071a05cc27984ef018e2eac53982d90d4e172c3a3875d12521f8c3ee8a9d055e06244d186670d560a1c2d5802d07ce053c0f5830106e60b841cb89eb04ce2a6c14a816b036a2a9a04ec0f5018e1d744948a7b0d5e1ac416d80e9071602742e586af095902763d18967153a202c04e814c81d3062434f80f503aa02e4726804d14f61abc35884271e0a062459489c708d22c6c6e880c7071e36e434f8c9911ae1a9c16e867b195a108407a81eb03aa0c041b98e0f10a23b5c0b984ef09e6349c199842d14e6309c17f885d117e0ad45b286cf1b8625942998dd901d203d40268a7b16522c9c0c4869f03aa07ac15d879b06020b842588831178601cc1e8829b064d03a61b3838d06fa388c717873b05a22d8470b88cd1c5627cc22383971d6200dc38b80e90a621efc72042db8bea17ec2b684d485b315dc35784268323013453e8b1b14f503d60268a7d163629ea063c0f5018e0c2c53d856b0fbe1f8c357819084ef0fc45b1419183aa06441b18a7281eb075407a830106e60b843f28299113903d653d804d03aa0cbc34f8c9910a2031c3f183010c1e309c07a8b6306160dcc3ef8e230d4e32b47268b1b1ba207ac6938ed707f2031c3ee832f0d5e28b40ea82e10602031c16183730fbe0d9c1c686a7065e0c2c0f586af0ede16bc0c48277154a14144b5828716f2) (ReplayFast.packedGroup 6 0x248c0f5840281c33a744f987c30e7a08b4070813114bd04661b6836a807f046401f8278856f0e0c3418538825b1fbc5b08943037d0466539812d02310a4637485ec800b194c304800507dd04fe147813f0c110a067588e37139e17ac417828084c3339c587801f044207bc1308290855b20dc306801f04420984511429f9d3a069c37e873d12461d547528177068e3ae43b0882d1c6e38e44e78ecb119e297a0fccc1114e229cc61381f883cf1cdc46a873d03cd0a464e683d484ff30443968a7084eb0fd41fd83de84d722643ac420992d2007c110820884af090453c42539502078c32e42418d4e29d211eca690ad108962c388c0841b091c34a41e79d4a079a105c24911cd03ce76780f283f3228c1ea41f792560e620f5c653068222da0f3c1e103f208f20ecc29b011902be13f80ae836b1d04410418d8ec2082a0c5c3010bb5060618182e28247069c7078123045a385c4118b61044222da057c0bb08920dd40c5840f02b21304006818d04ce160c4a585b1012202145df8269015e13f20bbc7550f5d04d674e89231d4a07842fc8761116e0504329803481ef3b3c07b41239c46069c71581b3045903ee34688be81ef3ae4079405980b20ac2079c1d504e903961d184650f8220c450540e18eaa08940c08ec51d8e0ff421580e502e503660c0820c819327cc3e1873711aa1cf475287551d723b4415640b99c56111405ac7c31d9e1c0c39b88d50e7a3a940fc8eb90eb5002e1bd800a816312c45ca409f8da20d241c289e6811f0c941958a8a810336e453d87ef1c2e38ac0d989f3088e1d0c0b683fd02ba1c0c7678b5f11aa248c71c89cf0fd21bf2038ce9d0369013658083dc80130134004807111ca29ea038c009009a01c4539827d0bca29ec04a856b072a0aba038ca7d0d5e29ec2b58176809b0024026807101ee0e941634071801201c40918a7b0602023c02683ad07560dcc3f2808111d6172c35784e10cc1023e00480710246013434f808f0602062404f84b103d62f0c4f5408f8bc2250453e80fb01721abc4648491026a1ff453d4071809a002409183ab075a29cc058807113d62eb4021886b058607ac0048123009a27ac142894114fa04d448189c90d5e232453d89670b921ff44aa88e08107385c02fc2d91d8a3b1c21580f2809b0024047804d01c6048a026c69f0012048c0c48083009a0024091869f01b2023c0f585e1120e29ec3ef830105c212c42d282830d5e1ac44b3805f127a15bc54e80c91009017e0ec85050b560abc0a5800105210136047804d0012048c25880e1016a0c0402f40b5816a023a070ca7304fa0124070412395021b6458240f3834e1cf471581b313e61f0c3aa82d902da3b1c20a899102ba03965ed826a816b29cc13e80b5053e09e40c486a70b49030e74e8019003a15445ac82c480bf0a6c02f40b98fa629ea047ca7d0f76002448189c90fd61a8404780b90bc2223c06188770db228d449d856704ae27e40fb878f05f9030e05c80fb001229f43dd87eb12062724350841900962a0400485e10fd6272406b83910d5e0d642488a7b0f3a1ff446487f10ade2a7406485dc817300240478a7d0fd627243dd80b910ee28d449d8255024502e60048a7d0f761fac48189c90d421064025804d14e62a04258837306020b3c05a839114f60d641a684f310861e7408b80c3034a0a645628241079603941ec408f94fa1eec00487eb1206272435080b90bc2223c07988770db228d43f3893b0312159c58289f903ee28144ff808f150a1e3c1298a8c81e72a0405c84cf096203ec53e8009111e17843dd87eb1206272435080d709361abc0f2849114f61e3c0fb88e90ffa079c4648a2b0b1e15ba05cca7d0f76002420c804b009a29cc05c88770db228d43f380b5160a15444ba846d060e09f205cca73150229f40048373016a29ec15b80b8811f12c418084f7011e110a040c081137603ca136c789159a09e20cdce230335093e39b877f080a093a11ec1810479083610684148453069c37e8405116a08a20dac1b5068e1c0c0ae826d08290b6e4288c0085033a7471581b313e60a043e18ea50eaa23540b68e3907fa233c0ae8a5f12dd0ab60b682ac85b3069c715873d03660b5213bc85104ed0b563a189f316610b462eb88da82f31cd4411873d02f10ab615683fc85972434426851a844b1d5411242c59d62075459842ad8e060572140ce9d036a0d1c381815d07fa09b6261875503aa144c758426b91aa1c0c752834684a30ca41cd419b834e38ac39e819b049f1d0c4f981810f8608f620a8ecf041908b639e89f304531d0c3e1822583023b3c1fe820d8e0605ca105c76d1d9907e620d874c83c3106c75f41d592c61d320dac9631d7d06ce7188e46834f38bc39c419b9c5e391a0c9c66b0e490646335872283033c0c385417d9e061c420b9cf030c5d05b6782870a82bb3c143174155811618f2005c2cb07a6235c65a86550aa633bc1f18b65155620dc7178e4513e6258c75e8d051446370c6ec8b611c2e38ac72085311d4a3ae476885b91692002c39186e70d4614cc39a873d0eaa130c1f6850f1e5d01164e4804482a326cc53a414f8346066a0a6c5cd0959052e5f88272827b0b1453c413b86222a02047c3af011d04e636b83ce824f05b453c411d83f229d207bc3a5113d03c65fb8a7481db251c53a40e985e2)))) (q (q (ReplayFast.packedGroup 6 0x12413c878900aa071c175816b0f7a142a030c25714fa29cc13e804908ba11240a48383057e1de41738be900aa04840318683081d00ee12b81891ba236e40268c110c56339c05b833704ae30a453e8a7914f629c425981e301c61a9c65680cb19de1b8c5558cfd1a0a3b5c539804902b209f4003838303fe0b8442883110dce15a47588e9d0ce207bc5f9896907c2349c511869f19321ac43578655025a0b8c3d88b0f1c32018449d80e314e60e0c17083e101461a7c35387df135a166c01d40619c9a01842b5820f0bd614342be85b30efe297c04a89f3022602d4341871d0756295402b4061927612cc0f180e314e601240ac827d000e0e0c0ff82e107c2028c35886af0a061a7c1df86a71dae3ac474e8e0f00761bfc2cd844f089a06cc4d689f30fba2a94286857f14be02d471b8e3917ea0cc452b820702a1015e14b8bc08077056457d82e107c229cc1df827d009219c4180800d004e2b841ee8b8b0756030401d811704f2108c02b805b86e2037c0a8402794e60a6c14c878904f21a0c013849e80af122c1d8404d94f201340ee887b10fa0aba026c06714f21b840ac825714fa29cc02484b3000e0e0c026818904ad0136026806305061f140fe80610235013602d8a7d14e629e40038257070612cc3708159009229c402b82830d5606bc0d481b90f1202a40a7804c80af29c453d8a7900ae1b7c2b582ae80af339c614825714fa29cc024885114f229ec5388067000e03643538d270dc22fa464c8c110c5632b40658cef0caa1e1c096815900b60e0c1c9805716b2044c04a8dd11b7202dc4238b6515560b8c18886e70d4609ac57d8ed7127612cc51b8eb11d3a383c04b893b0dc228dc52789970d4e29f41c188eb0fbe21dc49f85a111c2241447e80b908d226b44db847304b62a6c4bb816b0f722a9c157878902aa01e205cca7d009212a41928789067a02aa04bca4f1c2e393430880971c4602e2096cdd11b72370c6ec8cad182219c409640979c6e38e45fa88130662025c2338150815702ac14d832080b729cc12b827d14f629e4538805b0dbe15ac157405b94e2095c5398a7914f6001c06c805b1c9a304453e86a7195a37446dc862b19ce02dc61480cb108e349c5b28aab10a22fa464c8cef0caa1e1c17183110dce1a8c1358ed700923ac474e8e0f03b2095c5398a7900ce29f41c1804902261a9c0cf822a83b30b1c0e781cb16b2204c1678e170efe27cc05a8e231c55016e0038a7d1276166c353838309661b8451b804911d61f7c43b893f0b42238435789ad062e1ac448288fd08d20b1c16f8325012e1e241a9833d01520c8402d80a505c903660718a7c80cf29e403381dd12761f6c43e82ae811b3a7439b873d1d62093c06c82a70c0d019e53980c1017e29ec53e8a79017a0e0c53880cf02b2095c02484b301c602340ec84b3018202f4370815905060a4c3e2898f03d2125400082af094a019a0ecc1ff03d20a645c5818914e60e0c0ec893b04e20c5c0f187dd055e17cc4ce89aa83b307f40308114811b095c0c48a73018202fc4f584b314f21b8453880bd132e2fa4067893b14f6056451b825714fa01240ec8b8b07be02b43c4808d035e127c3e2829311b214ec3b884a902d611a44bc89271312263446f84f483ff17cc4ce811480cf0a645b589f480c3019c03081fe83b329ec53c8a7103b21b7c2b582ae83b3095c539827d1c1e0c4c53d8a7d04ae07640718ed71c9a304453c80cf195a3744693862b19ce02dc05e8be905ba211c5b2885119de326432a8787117a0b8c1888db90cda1b3c1358a73009230a47588e9d1c460b1c0e781cb16b20b3c4098e1701710b1e49d86e102b20b240f187e30fba0abc3578b910a060b1a189ca7d04ae038c2598a79019e1b8405e893b14f629cc0248271033e0a4c46c86b10d5e0c5c28181e3154a16b40aa8205042d076653c86e1160a095c0c48a7b0fbe29c453c86e10982095c05e899714e624ec0ac8a37062616840ec834306aa030403788650e7e280c4fe847283b329cc538825714f229ec189893b0dc2130406080bf13d60d6c3ef85a111d629f405e838317d2033c0ac8a37009221dc4a288e1120a23f40ec80c1017e27ac3ef80cf12761b840ac8a3704e20a4c35886af062e2e2c27d829d05320a6c1b086830f12155c52e84a9124e0c8a0ecc32508d226b45a7859b03b101be0378085053214540f485f0864b29f40248afd15ee1e240e1852902d6305412d8972864705ac59043178b36067c60d89ac8627038c53e42c9859212a205cc77f01710836215820c85df38ac1774311816e0642185c1eb00e1020e6e28e9d1c1e1f343f78082860f3ac474e896d01050c1652f853f131e09c452441af84e21d8c0d7429189ee10f41ec829d05fa2f3c14842fd93ee1bac2868aa5097d0bc67078e9d03363b1c4c8842b17b61cdc39e80d99d3a1dfc37f89f311aa1f0c7528755068e03620f3cdc3104637644f98b6116ba079a177c44503cd0b8e6148a7319ce36e46e18dd9039a0d2439582cf16c230fc61e828f0cbe16da09fc77b16c20b3c09f872a80e33a744b68dc3104637644f980710f863a943aa88d502da38ac20a8e1702ba2d84381822117610b7e271848104e6164c32042cf9b72370c6ec812c858f16b40aa40c99c560a043bf80c8858b0a740458893063508b66088a7111aa) (q (ReplayFast.packedGroup 6 0x345ad80c113d620c414c83d906d20ae42268315174500fe6dc8a7b0022374412b8c110c56339c18880b714e2383c0708a790b1a39340ac88510ad2082c693866d003a00fc0088a711c1e095c00e8cfd182218ac67383111b72349c336856910a2056453d858d1c9a13044518dd114fa02dc15f81490b7e0adc613827719de211c5b28b67155614cc34f8c991566031c04c82ad1b86376406c8e171c4638ac0d989f3009a006201fc3371dae1a9c34f8b65195a326416e8b67155619546778533171200fa026c6a716f9007637086b10341006674e8eb10f86069c37e873d009a248c00c801d1d4a2d6407b40e19c1e29c40088a7b1b723ac46e88a7d04ae3a74608862b19ce0c4405b8e2314f2172c2b4858d1c9a056442880e305c2082c76b86a7195a0b6c67788470dce1a7c64c8655171201fc5b38aab0a66349c47b82ad1b86376406f8cfd0f62036470b8e2b036627cc3e1829f03f22c3c13e88950216135c0f740df85c201ec0ac8301098216040c48a510402092c10e8211042e20c43c28aa70572011c513846706a103666738b610fde007c0ed87b0806b36e453d8dd114fa339c3b08e371c72273c19688cf03b607b40a0803481ab29c447a82571d8a0c141dd8a110f5214ec12f40d39ba230443158ce7016e10044238b65155633bc0ac8a81096629f4538807b1596145c10583ab099213345ad803b15661b443c38b7e8197056454084b312d20824137851704161324266803a8193385c06440b99d3a1cf470b8281158501ee137844f06e229fa01fce0f1c463ac46e88e9d055a288c0d38dc3007e376470b8b61044204345ac812280cf3744349885301f100fe7118eb11c5606cc070403b83de277c12c82068073339c614806680572a0405f80c103d2246a008c03b150201ec57884f309de29f453983830966095c024802b02b2078c17083e1007e0d9c08b80df0022383c18a820301d20af452b40119ba236e42b4803b150201ec6938ce7185200e464c86db19de095c53e8a7300920e0c53c82e107c200fc00880a719fa34145118dc31bb2388c259815903c609f40ff8c110c5602dc4238b6515560c443368b670056393427b8ed71d623a745388533055a0c1c0d380f90e7a0c2c32c40a794e609f40898a8103c612cc42b821b093629441d586a713d62eb4115819d150500fe12b8a7d14e6012401d8a81096605641c181e304fa07fc17085691ba236e403d8d27182218ac67380b7185200e464c86db108e2d9455583110cda2d9c67788510056393427b8ed709e613bc53c8eb11d3a29c405f80c10d0627ac000849b1c461324053803f19fa3414511826b1b86376414c83d9089a237420b86590f6203e40e6805f1c322c3c5c1820713bd029e01d8a810966078c53980c1017e27ac24d84c900f6388c12b82e10d0629e453e804902b20e0c13e81ff182218ac67383111a4e36e433680b7185200e464c86db108e2d945b38cef10a200ac72684f71dae13cc2778eb11ba2383c14c853307b2113446e84170132029c3538cac814f36e47078965034e30a45398e9d182229c4041873d06161caa01fc6df055d00e634f8a78805729ec01d8a8100f613dc57884f309de29e453e8a73070612cc12b8a710bae23ac1ac835d0fbe056401f8185150600e429d81e3005619bc52c82190b6203a429782ed135a029c050859b07b900fe53c8a7b00762a0403d815906ba0d6453888eb0bae2bc427984ef14fa29cc1c184b304ae012413e81e3034a045c5e381130756126c14b84c9045e08643c48a51040a09c40458477007e0a8c595407b817200ec540825714fa049453e80b914e60e0c29c8a7104ae29cc0658185150614ec53e8a7b00f615ac05c8a79070619bc157809515e61d2c06940cb817200ec12b8a7d14e60e0c008854280f702e401d8a8114e6095c53e83830602035453e803b150202e4539838314f62d141808a79096601ec15d82c1067a07a42a689ef050e060414e86b10d5e052a03dca7114f2175c05c8a7d14f600ec540830100f6056453983830966095c06c8185150614ec0f18519019619ba06cca73001a00ec12b854281ab0d7c09240cb8432296205cc03b14e6095c06080bf0a8501fe673807e8153208c5ac82d4812f383c711830680ff2e2411e40678db633bc6828a23028101860f281e30bd9015674e8b59102602d2026ceb11d3a1f0c3aa89231d4a3ae41a380f302fa3b147638415132205cc5ed818d0b7100ee12b818904ae29f453c8851007630443158ce7016e013419b83111b721b9c53d8a7304fa15a467e8049185237440308ed70d4e32b433880cb19de341437186a315561a7c64c865516962e7c1358d27025a0b8c3d882611c32015470c86a700ce1dcc2b582ae80cf1f7c53e8a7307063b5c13e80491d623a7470784c1001a1bfc0d9807900ce0d64418811d1c46073c5ac822880ab393404b8a7d0d3e29cc1c186a71dae09f40248eb11d3a066c7628ec708520154538801700c609244ec89f50c0e02f437240558f12015408e83e080ab3b14763842914e609f453e80490d4e19c40338b5901461f7429582af00aa21cc1e4807e812f38647588e9d03360bc4762407994e6018c048808506aa0d0c5e2811480cf1304539827d14fa0124338893b02b2028c4d6859b00aa0a6c1eb80a701aa0bb202aca7d14e6) (ReplayFast.packedGroup 6 0x2a667e80391b8625940d3805f0e7a385c3f787b1082e07ac32988dd104600fc22689f3018500ae35882d0803b008454083011c1e30443158ce7062236e453982571a4e19b4428801114f602743ea89c91dae29e405b8a71015225041d589ad005626e464c840119de211c5b286a30a66031435786a70d6232b416886551c9a1e1c7118dc312ca007409284bc818b383c608862b19ce0c446dc8a7300422a0412b8d270cda02dc53d809d002227243ea8a79015225044d689b9193210044238b650d4614cc677830107560eb44288ed714e21abc35386b1195a0b4432a8e4d15221e1c7118dcf06de0c1a054c021072102760108a8109ee0e94129408f86fe0462010c021002229ec4e4825714e624ec53c86a70d5e06244ca8b7100c313040ac827d127628d41d98ad30a0605ac030820b00b22914036c1cf07e501660ac81cb04190086207825700221f9c0ac84c114e629e453d8a7100da0a140288291002f061c207806d0b060524006818f0efa1a0c13e8159098224ec4e48539077a10bc4778389039606745df8a4480272df470c4011802600443994013802e004c0108a788083060c04e402194e229ec2b580c68027095c008801714f6010453e846514e601240e7808f002600840c48a7d14e60e0c009804914f2119416b80a9050e1a9c15781c302b6089c3de805913d1010612b80110081023e0c1808e8083062453980130042027413e8a7d14e60e0c0248465178e09b457e83e080431a0c0c1809c80370a5c13c401784ae00840088a790d5a29f42328041002e006c3c486a70ae902a606784a8811f059406781c2804300443998a71004229e42e584c1002229f412b81ad011e02140ac8249041627d458885d90d4e199c1e6408f9c1e30443158ce7062236e4693866d016e095c010808f108e2d945b3853319de29e426080111d3a29c40ac894b1dae15a453581ef11a628544a080a919fa34145118e0f1ba236e453d85130b1a204c7268e2300c502a635886af0275018e4b681e68043095c539827d14fa29cc1c182570092004423280c900c6008413c8161015100862608a7d08ca0084150829b019a0ac407280c506061bba064ca73002629f402484650d060594054c0cf046102662de840904f1023e608862b08020b6c2bc8c9880e30bcc3d8403f9c463a7440980a8803b3a740d3873d1d620322008c01d1502078c0ac820b1ba236e42b4801d150200fc0388a710022349c12b8a7b09ee29e42e5808f19fa339c608862b14fa0c443368097195a0b6c6778d051446370c6ec80b7066e2d945b38aab04d621444728e4d1dae23d47588e9d1c46026434f8a788133326432a87b101b2073402f8e1903f22c3c01187a903d9023e2b58a790dbe0aba038c01d1502078c0ac820b04ae21447118c110c56339c1888db9007e349c3368a71002229e427b8ed71c1e29ec7588dd11d3a02dc34f808d011e326416e8e4d195a33bc423865516ca02645b38aab1b8609ac4b68dd9060e069c03840b59b8637647588e9d00e20c1a04bc6a714f101c65b0873d0442043445b8070811f1a9c53c408d94f2172c47587df120e238443a8879055d00760088a7b003a29e402aca710ad6031a00ecdb914f600447588dd104ae30443158ce7062202dc5388e0f10a229e43cb8c99080233bc42386e7012e3b5c3538cad0caa01fc5c48b67155614cc69388f7055a007401f81590982123c05c8e0f1b7229e453d80970d4e095c4288ce7182200fc3cb8c99080233bc6568655171223dc6e18dd11bb2349c0ac848f041629c453e801109de13cc04780d91c2e1ec431580b7108e01fc55582ad06221b9c5b385331dae3ac474e858d1c9a388c0d38e2b0e7a06cc4f987c30eaa01541108b0f0dfa248c75281771d720d1c3b0870317ea130c2aa866280ab056474e8b5900aa02d40e5824702be1a54212841f17ea301a00ec01d0f622d0470b80cb002e273c046858d1c99032e7078e171d3a1634726819b1d8a2d6420682f081730914103408f82b2082c49d85cb0b0206245288211049609143708a37042e293c55381d10f1208e4047829b0e4d025e01f8a7b14f20564260825709ee10f421885bf07b20a6c04b8a7914fa1a9c5bd4097812e13040ac85bf0b62080c03e8291050a0e9a04bc1e50bb20a140d0403f807e025c54081e2812f00fc0f28a791276078c030857110fa0aba01fcdb914f600447588dd114fa095c74e8c110c56339c18880b714e200fc54084b314f2172c0ac885101c63b5c04b85eb01c23934693866d01723264200884716ca2d9c55582e10196388c56580d301aa05e205cc69f14f1025e53e803f1502095c538801114f6038c76b885102b229e42598db91ba230443158ce7062202dc707851700f61a9c65682db19de211c37380f31932195403f8b670a66349c3c38dc31bb202e40838101029a393404b820b0992133407c40b99ba236e412b885119ce30443158a7b14f229f401f8a8114e2004407186a7195a0b6c67780f31932195469387871b86376405b884700fe2aac5c48e0f055a0c443738b670a6601ec28b8ed702b212cc10584c9099a388c01d81a716c202e472687df01ed03e601d8b6081ef241c5438879055d03ce34f8a7881c3173431d403f94f60044538803f14f215ac063c5cb0d620abc2868224809b0564180889500f6))) (q (q (ReplayFast.packedGroup 6 0x21446148a7319ce30440df8a6b070d004e0098e0f14e229e453d801100a239340058ed714e6001428983851b72095c74e8c110c56339c18880b719fa0cdc0b48a6b04fa062c3738e231a4e2d9435185330d3e326401c86a705ee373c0318813031201b2009ca790dc2024c002818a8017001453980ae800b29ec538800500322a0400e88f514f2172c00587a904e2078c528824d0b21002e6dc8c110c56339c18880b704ae29c400288a3002e309c13b88470dce00645408d2716ca1a8c6778a7b003a23d4008800b14f2214434f8c9915661e1c6e186cb0eb21ac40108e4d02b2172c2598ed71d623a740118cfd0f6215a40f1877b039a0c1471182d90d4e004a011ca7114f600740088a7913921ac42e340218d5e03f200ece0f1b7230443158ce7062202dc12b8a71000a228c00b8c2704ee211c3738cef002229ec005801914f21a7c64c8ab310a201fc35185330d623b5c7588e9d0d5e349c3c38dc312ca388c1688e4d00be385c3f781bf126632b200cc00b1276004453d87d51392005c0028a7114f2172c35889ad0d5e24343dd8a35085e095416585030f2212fc27583e910021d24524400b800a29ec008800b0032002c0028a7b00aa29e200cca8109ee29e448687bb09ce275c2d586b10d5e083a005c0d714e2001453c85cb1c1e36e4608862b19ce0c4405b82571146005c6138277108e1b9c6778eb1002229ec1c28e9d1c4624343dd8a3500a239342b489c912761ac434f850704aa2b4c00e8c9902d633f437188511566016438086a31a4e1e1c5ed8ac10a66370c4b288230ef627cc70b8e2b11aa3a9400580e300322f3c5be812f09d5002e6e78563195a002a00ec93b10361a04165401794f6004412b801d1502005c4e4893b14f21a9c35886af132a2a040c48060802f095c53c827d003a2a040028a7b002229c451a8051139224ec358850704aa05ac224801706ca10dc021867f0462140c41c401d8602004453d801d14f20014010874714e21ac43ea89c90f76243471185cb096600ac76b804d128226b44dc89b7136232640118d270d5e236c7268031041e16ac2c384b50e190136259802b1dae29c40028a7b00221ac40f187bb1c46172c24d8a430d5e1a7c46d8d271932393401884990df100c66dc8c110c56339c18880b7066e1b9c5b286a30ad233f42008cef1a0a288c6e186cb0eb2095c4288eb11d3a383c4b2805f1c2e1fbc04b8070805713dc1d284a0804300443dd8005121a29c453d801d14f2172c1a285af0062290418788af13921f543a3843b004225044d6897704aa26dc4d8825d03e6217c13d804f032a212a010cc110c56339c1888db904ae0044002801d14f629e43dd8345061e29c4408890d148216bc457843b1a4e19b442881591dae383c71185cb09663ac474e80b7094213cc277808d0d3e24cc7268c9905ba32b467788470caa2d943c386a31b862594299805f1c2e12f4024838304fa078c05c849b099208741328a51040a0624169827101160544152836d026e094200ec01104ae29e435881890fce1a9c3578060800b3ac46dc8a7b0022095c74e8c110c56339c18880b714e229cc6148021150229e404e8ed713921f544288d270cda00740158941135a26e464c840119de211c5b286a3000a1224353847f0d5e32b435886550f0e370c36587591c4617ac22c8c0d0e6a393467e87cf0f621cf42b4827d0ef607342d4805f007e38643298b7c800b00845408301003a17ac7118c110c56339c1888db914e6008454082571a4e19b405b8a7b013a00444e487d514f200ac4a089ad13723264200884716ca1a8c0548cfd0072370c36587590e6a078c13e8a7108b239343dd83ad10a23b5c2598c29093a2f8c1f287a5099a09540b58059000a105c3d8877b039a2b0c70c804d01dd02a6538801114f629e400e89c909c2171a04fc44d07b20f7c056841f04f100ae00e8db914e600845408d27002229e42598c2914e202a427984ef0d3e32640158a7b13921ac42e3402b99fa078c01c849b1b8613240158e9d14e202740088a73004229e400e84591c9a17ac7118c110c56339c1888db91a4e19b405b869f193210044238b650d4600e46e186cb0eb21cd439e85691dae30a4758809f1046017c4f98e190f861d540b6841502ba1c0c76785ff11ba1a9c5be40a980422a041808021150212cc250402b84ae09f4428815914f6339c6088a71097a1fbc02483830f62105c46e844d07b20f7c056841f178100767078c110c56339c1888db914e6008454082571a4e19b405b801114f629e404e801d0d3e3264200884716ca1a8c2998cef0d5e21440ac8ed71d623a74538802b1c9a02a424486a707560eb465686830caa1e1c6e189651c46069c02f800d041602d470b89eb1b9e1fbc0218383024a029c3d840a994e2095c0088a7b00422a045398a79013a0074357802b1c9a383c608862b19ce0c446dc8d270cda02dc34f8c990802211c5b286a30a6613bc279885102b23b5c2598c291d623a7471181e30936082c26480a900422a0471184b303c6126c2648159041629c412b801114f629cc53c809d003a1abc0158e4d1c1e30443158ce7062236e4693866d016e1a7c64c8401108e2d94351853319de13bc27988511dae30a47588e9d126632b432a87871b8625940d3805f016a385c6e787ef00921cac132845311b9) (ReplayFast.packedGroup 6 0x1fd448840239c46069a00aca7b002a001453c800314e2008c53c84f70fba13bc2798af1096e00ac2e58a3f018e1f8c3ee850d03621f5416186ad0d5e268c01788850a0616ac0aa8205001e03a42d8833514c100ae53980cf05ed008e3538a74802b1ccc53d8003136a001427b85ef14ea29e44d68b271102133c2458014803329c453985cb14f614dc325817102de216c348800f0e92287200ac16902b229ac1058098800b00140c5400f840a0c745578318800b29e40028241000629c453e87bb139229ec58d892909a6260c1d9825512f6003c28b865d099a132421a86a7004629cc1f481430096051a007ca7d0f76272453d87d5163626d4003810515ea0abc35786b110fa15fc47d87a108fa25443fc4005803236e4608862b19ce0c4405b800f066e1b9c2b48cfd000616747588a7914f629c425b8517099a1324711803110a2349c5b286a3005629cc00a8d051446370c3658759000a038c01840059dae2c6c6e886a7195a09fc00287b100ce07340d38bb91c9a056403d820b00762c3c70c8ac31c6e17ac7078080805700c400c865d0a2e12dc53c8a7b000629c413e800d0056145c26484cd09a6197425b82bf08ba010457b86a7004500ae01586a714f100ae012802b0fbe00d4024827d070624a438f869b04621ab40b1822f042a20c408a820500d6028a012c1671062009404482228087012413e838312521c7c021869a806329e43538a7480570c041c1800d0a720304058401994f2003c0018a7b006200640188a35000624a453c8a7b04fa01240238b1b0d4e00ac1d94047806228d453c800314f629c43538047146a12dc0a28041001a29ec026858d009209f41c189290e3e010c34d404d80920514006827d07060c0425b815900f60b8405c820b16b620c41d5829705722164545845303ae2bac173401994e6006417a86b10d5e0b2a00ccd270ad233f467380151a0a288c53d8a7114e6163472688a3184e21447118a35000636e40718ed70d4e1a7c6568c9903f200640238e0e8033000c2ce8eb11b72370c608862b19ce02dc19b8b650d96374401c83491c3238ac0d983110dce1a8c3ac81a713e6111c3a18cfd0dfa0062023cb3b0ad61bac157404380f208c435680a302c620c2020c04904fa0e0c15f818708ba02ec293877915ee03a4102808501462be40e4403194f21a9c53a400f8062003c1608517060212dc10e820500fa246a01ac5cb11d61abc35884908063000c53c8a7b0082003c28b8929136a1a9c01a8a7914f61f8c3ee86dd006229c40078a730a2e1dbc2e586ab04e208745284035935a11a41328a79006229c40078a73006a010c28b8301096e1dbc2e5804b008e0acc29c821d00ba246a021ca7914f629c40188a730b9623ac3ef86af0d621242020ca7901c600d63538a748063000c53c800f00621a9c0248517006a059c2348264806b003c180800314f200c401a83830a7202fc060891a806b29ec49486a700921c7c28b8264806329e43538a74801f29e453d8a71000e1a9c53a800f14e6163406f400f94f629e400186e1000e003c2c085af0d5e1ac42818a2f055e05545c8400f94e2000c53d8a79000e1b8401886a7132e00d453a8145001a012418084b702b201ec17080b916b60f8400783ab05721e1442c8b7304c900e66dc8dc31bb229ec6738c11027e29c201ac2ab11d61f7c34d88770842271c47088fd0a4100c606780e314e900ae0b5860a8047061c1db83b901760c0400681fb0d0609f42dd808f0086289c2578128804302fc0de401594e229cc4518c27182233bc13b8014803b03a417640199d6200d44918ea716be06d200bca230169001613f870080070014399800280270e7402084f70bb60c3403440118422087c4364003802229ec002800314f21ac43ea80130b362a2414e86af097e0b2a009c01114f6004c3ea8a84802729e400286b108922a2414e86af0b3e0bf453d400380060014399400b8ad60aba001c01114f2002c001869f1932005c12b80050026388c67e85eb14e229ec0288e4d10a23b5c2898e9d1822349c01c86a71b7218ac6738311016e0cdc373840119de1b8c3518dc30d961d645398cad05ee19546e7836f0f620b8c07788231c320bba00bc257000a29cc009827d02d229ec00880030fb229c453c84cf15b202545b88007055e14342d9401394f6004400187d914e229e436f82ae800729e453d8011001629cc002825704fa003400c8257000a29cc00b8e231b7230443158ce7062202dc19b86e704fa29ac0b4856919fa004c2608e0f14e229e453d801100a2393400588511dae30a428983851d3a25d424783871a4e1a7c1f78b651932000c3518417007214cc3d88dc312ca1dec0d38e170e7a38ac0d989f303aa1a9c65682f716fa373c37e8134803300641d087c10d4e2eb402183f6803313040ac87d5139224ec5b886af05fa0a745a7401794f21b840498a79002613047078a7114f600440288e4d0016095c42881591dae00142898db91d3a30443158ce7062202dc27784f3091e349c067869f0cda32b416e8c990caa33bc423807f0f0e1a8c6e189650a66005c3bd8e171c46069c715873d036627cc0ea801912ea0ed437084c102b229cc1c18465035a1a0c2f487890fce001c13a8189035e04f200cc0ef0dfa248c75281e10bf21d845fa87e7031201ca00bc4c104ae)) (q (ReplayFast.packedGroup 6 0x169400683bf07060c047078a7105c2388c1f0801f0f1a276427781ef16c2385c0158e2b13e6111c0058e371c722fd44098331039e04cc563815111b2084c134828a804b15a4608862b19fa064c6dc8a7b1a4e19b400683011c1e0bec65682db01f62d943a384e10d4614cc01289b5125200743578929136a29c42e5875d01a21aac31382a50e121c1c2c28aa504e610843ca895d1302245a012c2e11d3a29ec53885cb05f60bdc2708d27182218ac65682db01f62d94758827d00920e0c428875d1dae383c6dc86ad0d3e1abc2d28c99029a195472682b512ca008c39e801f0ca2189c3558a9d00021a0c16b811f012200fa00fc83114e20a942c282730002099c5718a8310b614ec0a9401d869e29c42e5875d0de21bd437b8a9d054a11543ca8378802b29c400e8a711482007c538827d051226d4357892900321ab45388793009209f407686af001a12dc144804307061b34180875d0a4a1d5c3b887190062009453885250e321dc436687570d5e0a241c1875d067e0d5c00a808501220c7403b89a6804b215c5e3849b004a0052018c27d077e012418084a1093a0094264823306d208e446c401f82b20b843c9804904fa03b42708a410512003436684b70eba1ab435785a5003e02f42e884d5008a2f1c552856f00021ee44d682d712ee166c522401f84fa1e4c2d2828905c20f840ac804901da00341c184b70602149438c801f001a0c04060891b13d60d5c27783bf00920e0c25b8301093617042648233046a1a0c46c89a7052a289c0958788803f011442b8bc70226126c297822b13d625e40e78a830346291200ec2ff14e5006605e85d1178e2a940084015925226d4538875d0022003c55289790b0a26044bf85a30549002e46a8b5f0eaa05b420a815d0e061674767400594f6000c00284f700162c6c53e400b800624a453d8005000626d427b8a79002a12dc3eb800b00221f7c72687e30fba0b0c3538a7514e609f41c18c290ad236e458d8dd11a4e30443158ce7016e32b416d884716ca2aac188866d0d4633bc428859d1d623b5c27784f30d5a1a7c35789a30b4a32640f7865512d21e1c17180390046006425b87d7000a29ec00189b509ee29e400a86a714ea002c539827d0d5a16940f78a7100221f7435784d50d3e326415787df1c9a1f8c1618049070632b458d8dd10b3a3ac427784f315e2303436e85ad1c1e00742818155040a092c12280e9042e05441768aa706da0c7c3c4401d982221446938db90c56339c05b82db108e2d945558cef0caa1e1c1718c290072385c01583110cda1a8c4b4802313e6111c3a18a73009209f4006838309ee3b5c53c8af114e205b420a815d0e063b3c5af802105c2029c58780c10d0606fc4f58056803333f43d882611c3200ac4f984470e8600642418a350a1a23ec4a98a9b12f605ac3de801d0475006667e8c2914e605b420a815d0e063b3c5af8e231c5608b2008c6a714ea29cc13e89ad02ae1ab40b183e1001f0e0c051400b982218ac67383111b720014693866d016e29ec00184f714f200543538a75195a0b6c4238b650d462c6c6e88aab0ad233bc0088cfd1a0a288c1358dc314e22ee472685cb10a216747588ed709de13cc25b86ad0d3e1abc3588c990caa1ec43f781cd0046002c16187dd003e268c5528b0f0b56386401589f3088e1d0c0078db91a4e339c608862b05b633bc67e8d051446370c42886550f621fbc5878e190042383c2f588d51c4638aa007cb5f1d9e1c0c261841502ba28d4281850d144a0554102824b01d2254c5c88a9b12f609c40b587bd0ae60bb40d58aa6801736e4001800509ee29e453d8015163637446938c110c56339c05b89b50d4e29d465682db108e2d94555856919de004467e8d051446370c428869f193219543d881cd0fde1ac435786ad14e22ee472687470b963ac427784f315e212dc4d68b270016006424585030b8228bc28682af050e16ac0aa8831040a003c07485b1066a0bb405080a506350066608862b19ce0c44693866d016e29d465682db108e2d943518dd1155615a46778d05144609ac01188510006167427b8ed71c1e385c01589f3088e1d0c0b6841502ba1c0c7678b5f003207e4010400b884229c42e5879f11ea1a1c005846b0b0e16ac4ed87c90e960ba43868a0f1141008637f8b3c803329d41708159041611a41c1802101450046538800514f2172c53d80030d4e29d42798af1096e16bc00886e1021216040c486af0d62140c51782af02aa081425d821704222a9c0e78239001d0046001800514f229ec3538a7514e2172c3b784ef09e62bc425b80190fba1f8c36e82af0d5a1f1436f85e302b22944008821d0496085c55384dd04721e240e083c50e4d00660028a7b000626d427b8a79002a1a9c53a8a710b9616bc3b7874709de13cc57884b7135a1abc21084690d5a1ac45938c0d0062193c0ac803514e21dbc2e585af0c9e1ac43568a410e8e29ec00189b50e261b743a587b30f2a1ee400c867d12e609ec2f385b512a60a940e9845502fe148a01acbfd0f8a30545288a1900220aa410b829b038a08e40e08726806311a453a8383001a09f4024823102c6085c4188205010a028a010ca7500920e0c0ac84ef09e62bc425b833b058220c4037802102ea0444254402b92ae06ca00ac0150e65007e25b8de51bce007c11087f701d2) (ReplayFast.packedGroup 6 0x40028a7480030004001815905f1000e0018000800b1a9c53c4003801229e2000c00103c629e400081e501250006001800114f22a0436c80928007000c0008a79000a1ac454081f70d5e140a002c00114f2000c5408a7b0d621ba42868503145d000600086a714f10006006800114fa004451a800f14e2001453c800d14ea00440038b1f146a000453e87bb006e002c3ae8a7b00260034000800b020a001453c86d91412244c43e82ae80270e9422489c90faa13a434e8143121623fc421883f08fa2f24539828d03be23440cc817b032e196c1a584b111621adc3d68b6917d605ac3c4803d00a60192008ca750026002e53a800514f200345388a7b000229f400584cf02d200541708017051e007423c848d12ea0064539827d0036024411f824300222dac03a89c905321a0c07a401d94f60014000800d14f229d4005839f099e1e0a00dca7504fa25d450a8789007a06242a3401994ea1b643ae8a7d05fe172c2b981890a3a24343558029055e00b423484fe802f29ec0028001001a29e453a8a7d0faa1b64538875d002d002e51a800a802b1b6417a8931002a1ac435782af09aa140c4058b1f012a08da005ca7d0faa29c43ae8037000e1eec00589c9127606da00bc007001627243558bc90065005650480fe802329c429a86df13d9003e49d8254801b29e4353800d09ee3b5c6938af114f229ec0008a7d070a373c0028db9182218ac5388a75195a0b6c33d81910cda1cc4358800f1c9a00440878131051e214400a8e0f0a6614fc5ba8eb1006e1eec58d89c902863a7434f8a731852326432a8b5107c62d941c080230e7a1d0c0b6841502ba1c0c76787c313e600ac70b836f0eea2734329803e802b29c453d800514f2003453a86b1000229f43ea8af10eba23d41bb80370f761abc4e4856b041e13a434e846b153a13542cb8139121623fc41f86750d561fec45381bb14262d0a008ca7114f600140008a7d14f2003427b8a750d62003c7268dcf070a349c6dc8c110c5632b416d867b032219b439887d51dae2bc400a8a7114f6001453c800d14ea1ac4578800100222dd200ace0f16ea14cc01b87bb163627240a1869d0d3e30a4420883b193218243a28851010e1dd407383e306de29a47118306802329f43ea80370d5e27242b5820f0d3a2a7426a857d08f9003e06d82d0801b0ce453c86a71c46000453e8a7b0faa3b5c538800514f20e146e78db9182218ac53a8cad05b619ec0c889c90d5e2c6c34f8c9910a219545a883e30dce1cc40068037160613845b6869d18523934420883b0e8a003c538875d041e2bcc3ff89ad10e1003e7078acb060214cc4a08be304aa1824184857b01ce0a3439a8d2714d2005a006c39f1595000653c8005001a14b4000400d94e229ec0028a79000214d43ae88f50b2a15ac54e800d14e60e0c0088af1001e040c14385d10272242433a84570d5602543568a7505060b8456383e100922a0c2d289d913d6006c06e401194e21d742b58535153a00345398595001e040c14385d11212115c53a84b303120b841f08a8308e22e32007c56b055d00362c482ae800300043c980e314e9002e3ea8a84800329e400086a714e90006002800b0db229c453d875d0d5e1ac428182e1001a29cc1f08383009209f40038001178e0e4c35586d90a0624ec51a89f913fe29c453983830ece1d741d4880b055e2a9425f85110b42004413185991006200435940018d4e1ab43388a7307060c04538875d017e030434189eb00020a5415785851016270c152400d8d621abc2818a710db21d742e5851d055e2a94538851d059a12c43b3830101a2049c25f890f0b420a744ff88df151a217c386861512020b143fd809a8017003c5388a7b1a4e36e42b48c110c56001400a8cfd032600346138a73114609dc37d86e710a23b5c707869f0d4e1abc3588c99195a05340fa81f11c9a1a8c6e189650a6602cc3f7801914f626d47078db90ad230443158005002a33f40c9800d184e29c453988a304ee1bec373869f193207d435185330d4e32b442881f112ca008c6e186b10d5e053472686ad0b961d7476b87ef1c2e00ac4f984470e8e16744948b1b003a374433385a50e663ac43a1816d082a05743818ecf16be008458782211026002a00cce171d3a1ccc7588e2300bd003e3538a748017388c715800a801b29ec5388005001e1ccc2708015004a0b841f08e23185215a4608862b19fa064c6dc8d270cda09f41df8049070621443ae8ed71c1e1ab434f86a70d5e169464c82dd195a195437d80eb056a1a8c4b285330046007c3998eb1001a0c04060891b13d6006200fc117178e007c013859b002224f426a87331d6205646148383096e0c0476b8a71128227bc297856f09de13242c282a513b2006408b8133013e2caa013c5a502b20b8425b830115f6009c3d583dd0156108c02d401f9dae36e453d87df0faa39346e880b480330e0c6088a710d060d7414a8e4d178202cc041400f94f626d40028015004a15a4608862b19fa064c6dc8a711a4e19b413e800d00920e0c42884b706021d7476b8e0f0d5a1a7c35386af0d62326416e8cad0caa1bec4948b1b008603ac15a80191ba21a8c6e189651bb214cc01182e100620f8400f86d713b2003c01740319c9a012413e80f11d62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880008000000000080000000000000000200860100004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880008000000000080000000000000000200860100004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880008000000000080000000000000000200860100004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 76, 85, 86, 91, 101, 171, 215, 231, 235, 250] 0x4000880008000000000080000000000000000200860100004a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

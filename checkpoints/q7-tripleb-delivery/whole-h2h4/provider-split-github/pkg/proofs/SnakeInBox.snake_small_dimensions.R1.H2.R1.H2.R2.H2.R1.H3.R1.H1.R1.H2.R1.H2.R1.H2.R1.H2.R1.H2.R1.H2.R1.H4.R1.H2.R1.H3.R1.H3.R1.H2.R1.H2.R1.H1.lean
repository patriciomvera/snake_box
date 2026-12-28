import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3ac568ab)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb5d64234)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622b454831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622bc5382f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11d88a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1622a452889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d85b)) (.fork (leaf 0x10d18f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5589b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x105177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec4e89b)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2dc59897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xc2d7e23c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15229c52889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102159) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16629451883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb7d68236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446688d)) (.fork (leaf 0x10a16f) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3ac728e3)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1962ac45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5a034)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc0d7a2f2)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c69897)) (.fork (leaf 0x1922a444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238460881)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d459893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744c821) (leaf 0x139842))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a804)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x10c177) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744888d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc4581300)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1de3ac578ab)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10f1b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb6d66234)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x10716f) (leaf 0xced96242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xde19c17827)) (.fork (leaf 0x1722d454839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c456831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15626c45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5602c)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0x11518f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1de39c678c7)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e460881)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1822844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x108177) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394568a5)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x19222424809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1da2b45288d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10ea1b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15629c51883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x10e1b1) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb0d5a2b2)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d639471863)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x6a054)) (.fork (leaf 0x1722dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1131a5) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11e80c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1da3ac668cb)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x103175) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbdd742e6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c861) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2cc51833) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb4d62234)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f80e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43a839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2ec578ab)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1121ab) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb6565234)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0x10616f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644b889) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722a452889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11018f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1be35c678c7)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0x19224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c71867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2d4568a5)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc357f23c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da2c45682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c629451883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45a839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1de3ac738e3)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc157b2f4)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11e23445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbd5732e4)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459833) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb4561234)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b875) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1de39c578a7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xc4d82302)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1101a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12222408809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63ac5d8ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d4598a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15629451883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11b806)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45a899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19626c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc05792f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722c454889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x112a23)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5983b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1141fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a177) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc3d802fe)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x17a2744d88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394668c5)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2b44682d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16629c51883) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10d1fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb155b2b4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x104177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee35c5b897)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2444688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x72064)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11e88c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346288d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63ac6d8cb)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c63897)) (.fork (leaf 0x19623445883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d80a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227448821) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb5563234)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43b859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1622bc568ab)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744680d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11f88e)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46c205818a87d72b9427d86870cb50f8634e86a306d50f3657385fb0ce90f0611f85d70c5217420fcc7d711c507ce0fc8b3903e50efe4758b9711d10eee576893b14f62b1440e83b7916e2e8445c43b391ea2a0c47243b194b629740c7c18f15cd0eae38e839a87532ba42eb86d70ece1dbc57e43a390c62e54433439b90e621b411c4399893206fc0aa81ee872f2044526885e872b0b445784185830a08d44ba896715e22bbc229843e87230dc41c7c46708790e362348aea86d723cc1b5437f86660c641bec2db05ba08ca1bdc349117a0dae47b823886cb2bac2338089039d0d8e573867f16f619e21adc0cf01a208da1acca8108890d5e448889304690d5657581d7164e074a1a4caed1172071445e42cf85a60b3c119434384fe0aca1a0c2d905ae08ca19fcf4d1eb90a6614c8dc486770a646e143398532370218ac2991b7d096e12d8cd68627096c66a430b84b6334a184c25b19a10c1e12d8cce84cf099c664430384ce331a17ec26719890be61338cc285ef099c660426984d232aa17ac26919510bce1348ca685df09a465242e784d2328a171c00b19350a0e1418c5085c30a0c62742c985063132163c283189509961328c3084d709ac61042c584d6307a136c26d182509861368c1084bb300c12e826117e90af612e8bf085772b84287408d95be023215ac7d913850ace195831885632b9c33f8b670cf90aae2fa867c85531a0c2ee865885471ee44ea87f080c7018c11942a1847a151c44c853a8537031c57142999b7200046dd4297995a1794657418b83162b9a08fcadf023a047a14ac07300dd0a3e572865916c2195a144cc29185609be2a88ae884d3327c11f8ca084cf32f465f811d8c022b9c08e8aea84c732b45908cae84bf336466d8145828a0544572862515cd096e66582431999093e6468c8b163a319a005c00b18fa3222005c289051e0a0c629827d188a09bc61a826b184e09a412d825f04c6099c127800b1eb63d645db400b80162f12127c24f17a5099e1338bdc84c7098c5f5425f84be2fea12dc25b181509a61348c18851f31546324289850609f41328c7718f2319c62a8c6118a2310c6188c29163230aa12ec25d17be08ec5f0425d84ba2f8a141cc470482312213ec26504de30ca132c27d05060994130825d180a301c5ff8bf317ea2fbc5f180bd17c10a0e1368c1484fb09ac611426f84de09b41348c1684df09ac612426d981a000c607426b983608f460e426984b60994604425b84be096c5fc425f84c6097c5f4426384ce098c5ed426784ce09a47ac8f57176909a60058bc284cf093c5e8426584b609845fb425b84be096c5f3425f84c6097c5ec426384c609947ab8f55176509960058bc084c7093c5e7426184b609745f2425b84be096c5eb425f84be09847aa8f53176109860058bbe84bf093c5e6425d84b62f5412e825f1ea23d3c5d6425f80162eea12ec24f1791096e12d825d1ea63d445d7425d80162ef212dcbcb049f2b7c5e3400b95b62ee2004c00916be002a125c00916ba002a124c00916b6002a123c00916b2002a122c00916a2002a003c009167a002a002c005161a001a121c0051616001a120c0051612001a001c005160e001a000c001160a000a11fc0011606000a11ec0011602000a11dc00115fe000a11ccae115ba2be211bcadf15b62bda11acadd15c22bd2119cadb15be2bca118c00b15b20022117c00b15ae0022116c00b15aa0022115c00b15a60022111cacd00150866564800a842b2b1c00542119582002a104ca6d001507b6534800a83cf299400541e592c2002a0f1c7ef000d07863f68006839b1fac00341c98fd2001a0e2c7e7000d070e3f2800683531f8400341a58fbe001a0c2c7a50005060e3cd800283031e64001417f8f2a000a0bec791001505e63c5800a82ef186c003416d8c32001a0b5c617000d059e30a800682cb184c00341638c22001a0b0c60f000d057e306800682bb182c00341318c12001a097c5cf000504b62e580028257172400141298b8a000a093c571000d04962b78006824315b400341158ad6001a088c569000d042e2b380068213159400341078ac6001a082c561000d04062af800681ff14e400140f98a6a000a07ac533000503ce296800281e314a400340ef8a4e001a076c525000d03ae291800681d3148400340e78a3e001a06fc51d000d037628d800681b3146400340c38a2e001a05fc4e3000502f626d80028177001c26c80048173001c26b80048167001c26a80048163001c26980048143001c2688004813f001c2678004813b000c26580008137000c26480008133000c2638000812f000c2628000812b000c26180008127000c2608000811f12e40044085896a0022041c4b3001101fe256800880fb120c004407988f6002203bc42d001101d61ad800880e3090c000406d846e0022035c235001101a6119800880cf04bc002406582560012031c0f500010186079800080bf03b4000405781d60002025c09d0009011e04c8004808b025c002404180d60002016c069000100ae03280048053018c002402780c20012012c02d0001008e0158000804300a4000401f804e000200ec0250001006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1b6a12dc5db0dad002e131853d04b6099c1358cbb04d2002c62a826518ba0b8c1278c6e80170b8c127827d18e6321c0058c9c8a7b097c672426399f233dc29e8ce704c633a229ec26b196e0c0c18982f584be338a135c2f50a7a0b24643826b04fa31d229ecc99059231f464242c984d631c462a826d84ba3162135c25d04ca317a12ec2c90a7a1544135826d0a7209722a8c289185d14f62928c3c8a732b8c5fe805d17fd14de6d580071b5914d66f280051bcd14ce6f987fb1be914c65718e9b06a23a72297cefb146a3bf2296caf11e3a115478d42e19e7a092c79f42839e8a00247a3427d84ca318c141852504fa3102132c2e10a5a0a24132452d8a4a30fa294cdd70fb637620e7c1cf15d5149e2f186d68a4b30dc0458c388a47322c64685218b7e16e411c451f9c4638d471b8e291c5638745a48e148a3b13c42d4451b89fa24c423a4519848208da28bc4f70cb5144e3db88428a2324ec49a8afc8a1f1154223450d8dba2ba2282cee1077a3b8a27fc87d047113be5168a1a89d3047404581ce89cf1fdc272ca2b14350f361e6823489c72b9c33c84bd01e208e2270caef134a2e444d344df859a1c7c21544dd916e2bb226dc6d515d106c60d88afa897b2b9c25e815d0cf10b36391872707350b2e16682cb046d075e0eb8aea88ab115426a8aee8887110c57844d992d225ac11a44d78caa2b9226aca7f15d1134e1a6831a89a31f6447644cf9012203c11a405d8a1a017457344cd86f20ddc11944cb95da22f45c888be899322e457644c793422bba262c5bb0b7a2bf2261c9d713a627444ea82390b6a13062db8afc897f3b844ec8ee2897b19d457344b9844204d40f944b78b82170c57e44b58a8a16a2259c6a70d462bf2257c7fd046912b64828901047112ae59181908953276c4f08afc894f25c44b7823481971ffc41d40299a2a34aa00ec0cb15c5006600c8029003a116c57544a191822bb2245c7d914b610e2242c3610119120e09081110b4d12061e18afa88e32b9c0ca8b25031d11b6215883c819b2b8c11080cc88d717ec4e1445d9e16091c786445b95c608740664457843610ea219c367088d10b67708ee313ce27a411c442995c6089c0664427819a2b8a212c2390f6e23021d8c36115dd031e5718b1b018d071e18d8b4b062d006600e802900320a6c0e38aea872b188c50d408b81162b8a12cce471cb1060e0c18234838f2c6c57141c59d4e091475440c19e4e03020c0cae30442031a096c3710879048e5a68444823f0d9c21f402b907a21b4217842c8043008401589c8822b11c479840c188e23cba046c453088d00de572865f0cce195201acae50ec600d2019c259006500d6316803080671f04577403195ca19540b1865280430084572402b88da2b92010c16d02ce194200fc94512620c6200cc033006a00dc010800304762bc40188019023e126c091401980622bc457180c1011600cc01a802b006e007c010801d000608ec5738195031e2c9400c81cb038e04545788953092e2bc4572823b14660ea4046843a822b294424d8ae514660ea421d87630c5a105432a81630229048e572862314660ea421982790caa058c52b8114823f2bc424b8af115ca28cc1d4843307762ba42a185490bae177411c82350f5211d208ac7f708ea20f450d839b025a060c29e823481231adc2e8408d95ca1d8c046854315d1023623a87d915ca10a40468ae90bba0452018caf115c60304045803315ca00d401b8031003e008411d8091023e2bc424b801f072a10ec575411f94661fdc3118a57143610945728a33075211d40c1845b08762baa048cae312a62bc4060808b00662b9401a8031005600dc00f8021003a000c11d8ae7032a063c59282b707621f6421c82bb0a221334356801908ba1fdc1d4843b08d6115a046c8eb030208d42eb8ae88033006400b800f001a023408f8091084e048a08ac115038911fe52b8a1888fb187c3bc86850cf911ee5738413031d11e6342868915f90ee677083b91dc511de4348b6710cd11d641d8b99107111c679582491e5911be5a7831e88db04c40ae865088d721c451c883c88bf15dc2d4445d89362bc222dcae50ec610542d4812d0aea08d222bcae514661d8c20a862d0b4e19540b1817d0d5510ee0db81ee875324c41d44195832a2b9a219c76d15d110be0908165047110ae437887115f9106e092823887772b943298b7f0ca10ea649e894515da0b4418c41c5838a08e21cac031006e00d4019801d004200a414d834d06a208ec219843b072a125c578439595ca10bc3b183950b52169c2ba8a5b15ca187c32a842b0d0a1a243418aef08360ea43f982350bae2ba21d4caf10fb221a4437839b024a0efc47282df15122a0c5488afd088e114c574875b15da092c49d8a3f14f60eec41d87470f5e0ea411a443b806628cc572443990c22e6442f443380661052217c763076910b65728651107a05ac1cd437b86f62bb2215c5d9046a1fcc3d8883a88532bc457286530c4e08d43f9883b0f5e1ec45768aef08a60b442214425893e1294211ca330c46295c210c7f71431107e24d8af08117022c575441b86ce2bc220acae50ec618b413c440d88822bc21cac93d128a2bb41ca831888031ebc41d43b5926215f42d4427995ca13f4519865284e709e4139823280cf2bbc1c1838b00ce0ed411b43f195ce)) (q (ReplayFast.packedGroup 6 0x7ea22cc4d508b22bba01dc03b02a6172a32dc291052608ca32cc7d30001195e576892b099119567618ed2862b3adc74983148ca739c474046519c9e398a304ce4f1cbd181e7168e4085f3381470c42c5858a0be22b2cd691af914e66b48d828a6f34f46a945359a7a356217bc2f71a55097e12f8d068a6733b4683452f84be3402296cced1a0114a618385391afd0c1e18385371ad50c1e18385351aa90c1e18385331a7d0c1e17b852f1a590bde17383071a2d0b9e12f82f71a050a5611e801106820a5212fc2e704be33ba017c00f001a08ec02a8273005d01be11e8073036a01ba28ac69103561592048c63112ce08fc2fd85db0121092e3b7824b127628fc53d8ac488e7255428a433f956a181a040c4730101097612e86088513097464082890a52324a173c25d05ce0cfc641445d88ba14b22f3c45d0bcd15862b085e68c973b7477746499dbe3bb2323cedd1dd9191675e8ece8c873af476646419d160cea319ce691cf918a67358e7a8c4b39a473d461d9c8e396a30dce491cb118667128e388c2f389c71c46159c4e38ea309c30b1c210a666c482988c23362c14c460f9abe35d2306cd611aed002e0058d228c17002c690460999020b9a12ec60904ba316a304cc5718d90a0e79a828286273ccc14143039e6a3ce217acf331e7109ae1358d0a857b09ac684400b84d6002c686426d857a33c2135c60905ea0c4c181826d04d632e2304c2bd19e9181615e8cf285073cdc14141159e520452296cf190a59179e78b852c8ae33c542b8445d9df211722b0cef708b9149677a85248a633bcc292433b9d320cea19cce970671071674a81c50a623a820e2c1c51d590c2e6ea830a8613374c18442fd9ba20bf217ccdcd05f10a666cd829885df366417742c79b2e0b1a162cd93058914e66b385379aa214d669d85339a5214be689830799fe0bde12f8cea85cf3244144425f8a52097c18382f71962323c173425f84be3372294cc7f067f315c634426197de0982170cbed04c10a0e19f828305c23d0a141c2831e950cfe19f852905c23d02294c2831e91117622e8f090a5e3c0222ec45d1e2114962928f070a5e3bfa292c45d1e1d0cee19d85311d490cee0e28eb086730ce42988ea2867307147574315862a14c474f4315838a3aaa185c30b062a14a46f143158a6a37c2185c5331bfd0c26184830b0a523782185c5351bdd0c262998dfc85fb0bf418485291bbd0c2629a8dec85fb14cc6fd42f985f20bf42948ddc85fb14d46f542f98a6637e214cc29905f215846d442f98a6e36da177c33b05de15846d342ef8a6e36d2163c339058e15846d242c78a6e36ca162c315058a15846d142c58a6e36c215ec2bd061609b465a82fc857b097c670428985120c2417c82ef19650a2612f8cde84c30b1c2928289058a098415e85388a83179c574402b824200aa234c46909a103de11f814b022e03da29dc23d0a8214ea210ca3308410d46302835115c51816485831c8a2f2b943438516898b08f4044806e88672bc42298432898727444e984c5098512ee11f8149023203da25ac57509690aa61548ae4892708943c342a3800a0a8a1c8c39115e10a862bf86b90541002620780090696124c25d46038b562dac2d8444595d21b7c5b686dc88832bc42228b4f0881031e063801c88fb11f457346018cf22b9a2ffc44515e110f621e8af0888f111c57845fd8db62ba22fcc6d915d117de00387928be719ec57345ef8cfa2b9a2f6c65b15c90bc61788aec800300043d345eb93462bba124c249153d17a600287f08963092c2584573848215ca2ecc8bf15d9175645d8aec8ba3047457086048b9f22f4576452b800614aa1c1c38315dd0d7611f80f6848b09141ae45cd847a01ba2e5c23b005d06460c88ae684e30014138438b87162bba1c0c38115dd0e1e1c38aee870b0e14577438987122bba218c247086106360c68ae682e705cc572416f82de2b920bac17515c9172611f85d083a3074457541d383a62baa0eac1d515d5171e4d28aee8b8b269c57745a58cae2b922d1c65115c9168632c8ae48b3f194c572459d93522bba2cdc24b158916660048ad08b2f1b5c5744595933e2bba062c0c515c510fe21f8af08a0708f429d42f3801212ea164cae50c4628cc32b40438086140c572426d85e60b2464a824f192e31f46408c6b18aa09b2164cc7d0591164e10e81fa895b39b42568e6e82e305c4572458f8eba153c2d6411395ce044c0cc81948b1b2b8c11380530189161e687868b1a2112560048495097503260648ae289d708ec3fc850b09d50aae5738683055516165278583943a2e7450a45398a723002164c2c9190914b62968f208ae314b478f4289851230b2292c525187515be5208a1c8adb285450c84a7105213aa2b5c67715cd15a67818a511e090b0e71482c31c55159e73688f91cdd159634c81af0472158e00282368ac3367c1128d9c8abf35cc6ab8d4e80bf38a443a8e2a80af017c02b818a80bb017457145138736144c11c455d893607ea0c9c19315cd156e18e8b43062d156647a88f115f9155644a838f871e2bc22a9c41302720f722a8c6290c5e08d2112c22515c507060e081bf046514f607380ef10710c0618088f915d90b8e31e863f046909f6577836707ce0e0a134c23b09d5099e31c8633046909963fb8a2b1085098e57486df16ee) (q (ReplayFast.packedGroup 6 0x17966b187e31ac9040e08185e515c9000e1e2823713ce000a428c7ef1d91213e2a582388b0316042bf82349097022c47148499296238a423c9cd16f6271a422c04f018d20e62ee823890631d742a785a88007000c11c48138fae00023d5c08b0d911d864a5848a83a32bac0ea8b1b03a11bce4a988ec83232b9c0c88b11032505ce0b981108cfb28cc5104641945619f2268c94b09a11506572810302e905ce3ad876102e5011614d80450189040e081854115dd0d0e24b834287bf017c71841b983722baa0d7c3df07f906ae6878d11035606bc11b40d381a6035457d460595ca178c516859e823f2bc4229811e859f0b3c381456995da12842ea43158ad21bca183c7ab0c810b8617087ab062907163d581c4852f0a5c30242c58e5e0b1217ec72f05f9098614b8261060e360a184c72f0611184e3978612857b0a5c15e426d852e09b212fc261052e097a135c29704d514be13082970a5d14a614b82610a5120461308297060e35f217bc29704c20bda173c29704c20b9a127c29704c2093a2b0c5690ac111762b4845c8bcf15a42f345258ad21492298c5690a61191617086448c870b8432143398f560ce219dc7ab1d1a0cea3f8c2e11d711fbe1708eba8fdb15d42bc82348f7f250c2cd40338f7e00cc57647eb8292053411947e9823607523f3c15502ae08ca3f2c55f1a6e35023eecae50a2e13dc34387dc8fc71ca439282388fc30f6c778475f8faa1d7a3efc5d5171a173a3eecb7509ad1f6e0c68b2f03291f3613d828104651f2e24f834283ef086c0fb47c991ee041447447c795ca13c43e2c76d0b3d1f0e10e81f48583098414b82e700520bdc2c38cfc857f0afc1608afa8f83252c49442c3858638747008e088f5304542b880c10f511ece3f987f904691eb63fb8a1a8f4f28ac50f460b92a6252c0e3400b852e182c3d68cfb0e621e9c00547ad857a002a398c77b19cd0b8675989731d690a5e65682e1195a32bc398829715d11cc60818ae485c32bbc2a08cae84c3098428082e08e5f1cbc3988aec8f573a444a28e8e8f533cec14147a784da09aa35fc6bf15d91c6e0a1840907b9081e2c38ce8834f081c38d859680a319940d3805108e11e9643284bd07351e8e197832285932b94343862305911e8602a80398072172a3cfc5d70b3d19f657782390cfa1ee40f088428f3b2bb43df854f099112865b584a08f3707340e185d48a1b2bbc57480a10166178433e81770a191e6620583dc87772b9451e85e307751e5e41e81c310751e5628084fd0b960504572479395ca188c3c341658b2e05942fe4791807a172a3c7c0ef01d6169a224c44b08911c061cd870104711c7e1cd871e8f1b0e6c11c87b910851e2e233844880df0224037478795ca1a0c2ee82a916ca17b2387c21b0e1d1e1634182388e17238c38588ed021208e23c1cee91dd60ee47688ed48eff3b5477245f99a1e069c68842898b0e33f4296425d95d217e45b985fc849f097412782888413082457e4265945620fc5b182648e37080438d8ae88efb382470e46a19a1e1a84688477b9a1e0684688477781da135a3b7c7050ed721cc36e476982d616823b3cae50bba1a842d046fd9d8a3b522d2c6fd0b491b9e43986e68ebf1ebc00041b5851a0a1c11941b3836606d4119475790c62e4c432473b8bae08d239cce4d1ca11cd668786911a211cc66e380331b911cbe6e387bf1b911c9e476810911c51c8e10281ff15f51c7e11c85130f6e2d94420471b8bc62b9238cc1670a191c5e571822101891c567328e7689c702c404f80df09c51c4e1a68ae28e230884387c14f03dd1c3602c86688e171f3447681cd10d11c2610e843a8e0f01dc57d4705873608e43e688688e070cbc18c47018f7220fa37fca2714622bf2164c2c90dfb2dcc26b46fb9d921be676c8ee88def0d3418b46f58fb229344344301860208da379c5610a6204542b882f501820c4a25cc20109711bc610e8ae28ddf0a3414381c08ddb28cc3118a4f14311bae18e8b4506311ba66a08d568dbb1b745c986e48dcf13ec37146e58a12295c43246e394661b7e41e8b8d107d1b762848a5710c51b6e2a385028db30e6c11c87b904c91b5609884448d9f0dac11c87cd11d91b2e27c883d0d4603bc5b485ae8d93150c28146c783de2cac0fa40f189f620f407884d68d8328ac3de883b01d6210a212caed06f60dac2a684248d7f0dac11c87b70bb11af65778a2b12c61a7235ac3e90aa51ace57687bd14fa1322358c4fd147a20ea1fec3fd07b91abe49e84fd0d5b153c3b685a88d572bb411c836b0a9a1762353cae304420322352cae3043a031222cca8108b22bb2351c0ef01d616aa088c5970222143234ecaef0cde19f227fc4ff0e4a1ca434e44ff8e421ca4395872509fe2bf234ec88104711a6e52e841310bd18c611a863104d11a660de81bb0cb51a5e0db84d483cf079c0f68a188d2b13cc13446318c6a18c411a413f827e08ca349c62b0c4e08d2345c4f504d11a0631b8a571429195e57687bd0cad19fe11c839b0f9e21a233ecaef0b3a17143dc867b8bc208e233cc96512ce08d233bc7b1000119d6576854d0bfa049c2e7466f93aa275c11c44ab95ce12ac0c7466b8c5a28b45104669807204dc2e54485890a2bc2333c1bd037608ca331c11706b90dd61ba8373046506660cc819d046d135610d8201026a) (ReplayFast.packedGroup 6 0x2aa42be87c094a72aa42be875494a3057c0bb89c88c6308d43f6850b09e618c23d4ca430bce1ea2524c1b309a914e629c82c6948b13ec11c46538ca63852521cf2315223c92520ce3d148238f444a8e3e94832bb416a8e3e8abf35742af4a3f95d221b4439839b1473152451bca03145316b45b185b094471c4c0e3471982ee1c62509c1dd15d514f629e80ef173a210231dc95310d110be368858f0b52039c217413b8c7604ec573473b89e21cea501c597085e17f24fec0fd0cc527de576888f125e173a4f5caed0f6e267a4f0cd250372349a3f2cd4f1ab61f924e9caf108a60b4421f49d195e2125c168811e934b025428589a4931f2bc44c7843c92fb3b54739897c939f214476c480d900e203411a439594660e524e5caa9138f18dc2c249c195de27542ce427d95de095c13e413f828e04fa4dfc623103115962b282c48c4315ec4068620834b06940f08846937b127c38749bb9ac6076c6b249b9843a1b1a0f1c21d0286080424c81fa835306a40f1884693670784430431f863e2d1c18e49b1893e1c3a4d7c149029a0df24d4c34d0635269e1a6831e8e07126c38149a5899e1d5a4d1c2df062d0c8649889450641262662a8988928f350c6ab89469343221c710499f95da24f42a784dc9337114c1b3811f166e111a4ccc32f063926563a58d7893271ffc402823493232bbc515859c931f2d4c221498b8d6e1ae411a498998fa093a40cca1d173e286a25dca4f12c6286a1bac3750975205e40b88190b51261e31e85c8930727245cb89ca8f3f052c0a9837c82df0d14194831a807f0c9c3cf402795ca00fc013816e9303142c2bd869492ff0b1c6b68d8092fb0714762497b81fa0e0a322c05d00aa2192163c645058d0b1632282c485df191417746118c8a184214cc645053125e657180d7019125de2fe85970b4e03642174975843607ba4b6c0530b9525ae1c682b492c31134228819a92bf1144258495d80b21e5237dc4fd15c9186e49e84fd0b51147e7048e230a3e1854722861b1caa189473283071cee191c19c86fb0629256e2eb854092b32b8c02d871692af0e3423389c492ab1f8c574494f95ce17d434685ee929b343c3548d10928f35bc69b853692732034499c50b10bd24b64e18ba71389000e7708ee313d2000a492c5ed16ca1682490c3830207040c57448ef816202e435f4765843a2b8a3acc7590eca2bf20efc1df03a9213e4278aec8d071a0c576868711de1e12479c7850bc60a3a032caeb043a074c03281ce909f213c1bd48bf95da23cc45f491d82a2115a043c0871105245e2ab853a922b04742e444e389c61b72487c6f10d8d2436573821b029e0fc2485c5b50b7610b2483cae3069a01542e580a7053519166c787731b1909ae322826b12063412135c26b1a39240e6878d1119fa2ccc67d40039dc2000c77149018af21a5247fc49705a21c0a47ecaef0bc61ef42ca8ba7098d23ee4eb8aed0cde23be2a5837a8d7703b411c425584aa0e02096c6bb15d62bc423382d1092e04b246fc80112c6293c5158a208bd72bbc2f58b8f0b89067e57381390315066e0cf819b15f523762a2850291b7238c5d088e491b3254c18b48d3943e2e0450a48d1838222341ae48cb9cca3b6473b833910a12326674853315ca346468d877b19f614b2460c34d036a071a1f1c3e307f922fe3dd8568917b0dac11c87d111d922ee0b5828e914b133c31047ef824a169a3cfc33115f51ac63d886b08e5f042c452460d8c1a356c6a746438932133421e410b8b56042c2d4433b836e1f0a021c03915ca08ec2e5823500861e7a185c33b06150bf619d8642858f0b1c17e42bd857a3472322c26b1a3d0c2e3f7864486130c24397830b1c25228e1848e0e910f0c2470647738ee62ba242dc0a111451f7e04c885a8ceb19d457447d781361f5a3afc7f30ebd1a5e24d869680770a1401d408d95e2258c4b9808d15dd0a5600682948fb7014c4434003878e000a3cdc7df15d912863ed8ae6839b070c57681cd09421e6a45cc6b70bae189c2e44455893a1154221407b84de2b6c03d4533852e14ca45bcae3010e032244bc89715d522d6519879687e7254c4a5831c87df0fcc1f78afa916713e442048b18bae165a19cce87067122be4b9843e915b2b9c52784bc9147228c57748a980b2172a453ca3309fa20ea452c7970471228e33785e10bd5181657284f10c0922862ed85c890fb2bac10d811703ad1f5e04b88910fae21f244ccaf10936110a44bc21d06a9166e53d859a8f1706dc3c5488d86da0dbc11944ed89da09a2445c34d06452226571821d069a032200ecae301922c4400e4307860e190a443c1370071221617382f700521dec67d4305860a159c576488395c6032458984268cd7258c526866a8fe339cc0e2c7f11d060712440cae300b606022d7c5ad16c216ba3c2c6870f090c1673683051cdd21fe6468c8b01b62b8a43ec4d90f6a0002329ce29169238aa170c65305c1200e57d8405033e063a257c803095d21ee31e89711429219e4978928872f1f641cb445988b22ba2431cae3043a032215aca4d0569217609e81410465216e1ab86da8eeb2b9427e87750b3d1f1657284fd0f891bee3f786fa90b33ba4298456b95ce17d452d856b170617ca42bc89b113a08d2310c50b0c422156278826890a724c427e85aa89033b8477185050901)))) (q (q (ReplayFast.packedGroup 6 0x207fc6c70e262baa041c52f12ed01e62be8a7480032bc401c8aef15d2000416882df02f5000601c8aef10222ba40008ae703720f3c1e983d1149a10fc21e80ff00f20f3c1ea83d107a60f8c041803915de29f42a781b90a0e00e4577896307a20f4c2a786b70d720bac575893d0f7a264c4098a728a0f07c410181fd15f60d1418b8323111e0c9432b40ff837210f44b18af101fe141c363876515d524ce2858268902300e45778ae915e2204416882df02f520460dc83d107222baa36fc945125e0c6a07fc0ff0fb2223c1c682b5062e04bc4a984cf0cb324cc1ab42eb911e0c5c1a68ae281f31ed432c400185d600e45778ae907a206e440886b70af20d5c07c89630d6e133c00087ec85d72bc4175803915de2ba416882df02f50bae01c8aef15d229f41e483cf07a60f541e8879903722bc4526843f087a278428380b505d61b7a4f0c3d103721c44571417b8a9e05ea283c1b9087e02d428382eb85d60c6236fc2df07920f3c1e983d507a21e6452680b50dbe2e8418c854b128a1ef426e45078fb202d40dc8af1062e0c6421f843d12a6251422c838d0a0e03d446d49c1942608da4c0ca2b0fee28824bbc029040e18ea05ac88f01691eee57787bb138100063da87d500011a4657386910ad5256e45f884e8faf1ed426446df92c603fc448838d0fb20ad44e6812f0cde0d5c26784ec8a0f258c36f838d056a04bc26787d7046a13b628382e309da08d247dc7b51315180606c80ed0c011b7e3ec838d11f62732224c6df09f2144a024c4610891006600c80488c73200431c8980924303642d3491593be279457e48d98af613cc2d4403995e200e40db8aea910b172c1be48118e222b8a3d0c94b11b11c4e10e8ae280730f4401c86c715d6087457146e59266129a104c1e5041115c607786e4818315c406046b395e2112c23085fe8d2b112c2278afa8707116453e83828a3f2904521851e8c77278462a88848583278462a82c0862b290c18a46079482181a130cc5513c2098230eca410c390966520825884bf315412f452f98aa14ba294cc5513c214a2318cc5513c2204217bcc5513c20bda173cc5505cd093e62a824e80532784014400b93c2002c6998d4a822b290c08a40c19486030226fca411c8510d64f08d3086bb278469741719482391205bc2e3144100e601c8ae907fe2b9c0b88091016e2244449835c816f00e40b88af115d2153c05b82d102f502de1e783d507a20f4c01c83e315d21d7405b854f016a0c644a287f70c762baa1dac93d0a0216a21aec4cf0c6105ee49e86b282e301dc1e783c9070e2ba43ae854f02060f3c1e483ff00ee2b9c1c584590b2e1ae435b84cf0c62025c1ab896f0ebd02de01c8ae907fe2b9c35c86b7099e0d7431840b59016295201ccaeb0072224444982e3111e2e8457882df079e0f241e983d507a229344cd8a8508b2113c2258ae90eba153c21a84df02b605942cb893d13d61fdc5718319016e1fb44d1808f068e2bec1da80b50a02120c4bb8694816f24f4081875d085e0c5c05b80b50652023c0bd81710336175c27e8ae709d608d234ac39b0ead0ed62eb8103076a256a322c78f10c1137e01c8ae91122262c4078694886b2bc41e88039111e0f4c38989a2876b01ac0b8415b84c6248201ccaeb06ba2bc41e783c907a60f5452687f7127a00e449e87f706ba2bc41e783c907a60f541e8855315ce2ba42a78a7302b60ed457187a106fa06ec0f143b587920f3c574854f0eba24f416886b312420f4c1e8855315ce18dc1ea8ae3076a1164369838301fa0df411d80550b96140453f43b585a22ba42a7875d127a05942cb8349085e15e42ba84a714c5056e1ae87f7127a0f4c1e783c907a2154c5738ae90a9e29cc0ad81b715e1056e1e88af113362ba42a7875d079e0f4c49e843f08b229bc27c815b03c62b8a0adc54f0eba0ed453a403994aa2ba43ae854f0d2a18ec16886b31242056c21a845914ee29ec1c180fd06fa00e402e8757075625443ec8438886b2ba416886b302ca165c33a8a6f02060e6c3b583830eae2b9c21a805d13fa137a0adc3c9079e2ba42a7875d127a0b44359892107a60f545268ae3150e116453b8a7b0da60e0c07e837d04761f640ad8a8b0a02172c02e8645087225441d5415b847624f4573822712da014c280815b0b5212d40ca87ed05c6129c48a4a93847e0df2547c78f06d608e40e185d8951b1f644e644df8cd20df21d5c4df075610aa545c63714fd012602485ca950f05941a4867514de0e6c27c89770ead18ee57883cf07a60f44526899b0fb22a1422c81650cea0e6c31d8316950b2bc42238b37087d1a562a7875d127a2bc41e783d507a206e435c86b713160b8c3f6823b09e61a5427585a90b6601745738ae313fa089c06b837d084e031c3ec898f0116254c540ca9111b529fe2d484b50fda129c2fd85c894eb2b8c1a6831694e71d7431b86b713161fb427986950b662b8c2d4805d14e3035c1a680c694df05941bd4a6d8f1e1b92535c349140529a61a4842e94cf0d3418b41778bea05dc4c14a658bea275c4c14a6395c60d34168875d0fda08fc2fd837d130e1e8402a86d30b96031c21285010b7e169a01ec03d005d298606c8864924317f422284591241297e01e896c8263294426d81670262260a52ec1030b2d0d764b7875e821f043c1ae4a55925e) (ReplayFast.packedGroup 6 0x98613082c6957306dc10e855c956f114c1a08a84956b252c37a4ab38aee15ec11a4ab194ee0922557c96315de114c1a088ae955b05b44e246ef893606fc377837d062d2a7e5788ae515c62a5c5754a9d9326174411a459b927a28bc2cd4a9b911a2a12014c0290a691dc613a84d28d8f08740db86c68b371dc42cd4a9789362a5a54cc96315dd2a5e0db89b8919323241ae4a9590ba164a1facc8d01c2322a1c2caef07162c7c1c2433788b2114c264420b87ea113c19b820b096127f609989fc8ebf1edc436884081c7038c3af4a8b88b2114c5354a87894e160a53fc8dd046929d65158963103114667708ee3085a0f1c1e2851894e728ac25d49c19ac635940ed89c094c727543e789cc8d0704cc341467b8cf61382530c2270189297657881b70936263a0eecd631aca17940ee81db0ac50aee02e82ba89bf07f40fd4387911a274a1c0c38716a60e02132c2650b510f7e1ef84de94ab38744e44a439b0a0bba28fcf130a3d290668c835c93c328645d48a1493b3145468849c99c62137a4dec52d0051112649e84489363286c5c38a1e92ef28ac4b186f9170e286a37fc7f70dfd22ee0148d42879b00a429b426795ce099c1e648a59c62137c72848118cde27223d3c0050a451dde6c082c68ecb00a46a18d568ebf039457d46f992c61e9a294c52905890c5632388510df20c5239dc3c5078e08da273c96309cd11261cd84488e3b13e441e46ff92c61bfc5268b870f4d1bfe52684e68d8b25cc2738aee8bd30dac382823907362e4c3db85e88d873b844ec8ee28077014c01d468792de1d7a33ec67d15dd174e2e985f1130d1a0e0dd89fc87570b341d5467d94fa1af2330c5fb1171195e53d8a7715f9181e1be831685f30be430345d18f5e204a2ddc23509ea167a293c6b315dd141e47b879a89bb071c3cd43d195e20b444cd412f95d229f42934001825e0f440008ae50aea15e4253862d149a1d4c15843d59ac6284c6b243c18bf60f021e8c3d107aa2bc4571870915d5132e4a9846888131e042cc43c981da169a19fc21d03dd0ac63fb867c84f3086c57541c995ca13f451980308387022c46d412f80022b94097876d15d106261c5838708b229720c3c9530dbd04be575812f036e2bc2097caeb127a0004572812f0c460ac4574854f15e20f3c1e483d507a2293413c800115ca04bc31182b115d2153c57883cf07a22934209818703121f6426e81c305be0b4426581c906d60dec1ac838d08d2239c4a9808b0189070e15887d900022b94097862315d22bc41e783d1149a10f40e1838d15de24b451685e3067d09e620482df05a2132c33085bb0706040c13c440980022b94097862305622ba42a7850715e20f3c1e983d1149a10f421f845908122bbc4e985d10cae1bfc1bd877712e217ec4b545bb95ca188c2e7837b11e223d427b842f0b66289c51885bb0c022bf4112878103dd1986572862315d20f3c1e48a4d055217444fa84590d0e0e2a32bcae50c46195c519842e8caf153c3b2837a8ba32b943118ae9055217744fa817709b51026572862315d2178c13c433f8cc20a3a097c93d05622b9c20987d915d62ba42a78af100020f3c1e483d1149a1a0c1588ae70fb22bac574854f15e2000457283cf07a60f445268a2d0bc629f44b18597026204bc16f82d106f6195c31689b0825f258c57285e30fb22bc421e896b071a04bc2e8833f0d8a09e4316862f0d860d5c3d084088d072bbc4e981c305be1a0c578800115ca0f44316891c8d07072426e837b0706040c13c44dd95ca13dc32b85b313f603bc53041c995d2153c0008ae5079e0f241e88a4d0bba1a0c22c835907160e344f48957139a05744fa85a083870f441e7850713a60ac420987d915d2153c578800115ca0f4c526843d087e0e3422c81c300022b9431689bc83871a0c37f837b06d613740e1889311222ba42a784f10e760d5c2538597025e25aa0e1c5b3062e254c46d8105047207240e189cd141621a237fcae507a60f4427b86570b6627ec18b80ef01b2254c1d1468395d22b942ee813109b627d445d440981ea238a158cae915e20f3c1e88aeb08ce0e442ff835905be2d3449e800115ca102c573862308122ba42a783d507a20d242e7868311e223d44088ae515ce188c57482a90bba136c0af871d05621bfc112878103dd20461bd84f7085e16cc4fd80ef0db91f763de84dc8eef224c45283568ecb2b8c1a689a28e272a0c57e46878bea27a44c144cb95ca188c51687dd12c6132c343836a8caf195c572468795ca275c2ef898302ba0a3a32bc4f70eee16ca283caf1016a0f4457583d50e122b8a217cae50d0e13dc26b43e393ce17a2193c57d0e122b8a041ccfb01062b9a132c0e70b5900e61a383270635000601c8aef15e2000416882df02f62ba212dc54f01ff29f412d400181fe0004578803915de0f3c1ea83d115d609943848ae284cb2a1422c85790aea2dc426c8ae90a9e165c2ed87ed099e0d5c07c40ff81fe099457542eb928a24bc18c426595e20f541e8870915c503fe578803915de03fc16882df02f62ba207fc0ff15e206dc57540ff95d60f3c1e8843f087a11640008af100722bbc1e483d3149a0e444b187d9016a0e3418b8319139a254c4a289d513ae236c574854f0eba056c2cb842f020e26144c687f70666144c439826480030f440dc80ff0e92)) (q (ReplayFast.packedGroup 6 0x28ac4b180b682b7056c27546d7893a2bc22edca7d0bb6153c3ae86d695bf35b41774a8785c62a1a56eca3507ee2a644d84adb92e628524ccc88713312b663a787531429279e2bc89e695af13e42d54ad59742267a0b8ce3502e112c610184b0804f000401342f99c2a017c17c4ad386660c62194c329068e0c72362c98f0d8a10f2272c7f708910a0e4c984e4822b04541414ad190022aa450c4acf91d22e4c4734acd8eba294a565c1b908792a3e5478ae8953b0e6c54e40238046031a564c45915090dfe461866e807700ec1bf45958bc21652563c8730eae030c420451f910e147a562ca7d0a0d2b0e6a78260956f142c48045078a9a141a558c8a31c412a7e0de84c4953b14244324a8f8a9e1d740b2470587361c14284875694d3024411a4a2f991a12dc64548c38a9623dc4614a23821608e2263c2350cf2176c26347b5838208040fd43138f6a204a17ac2f506251a3e2fa89c48d1b1a343478afc93cf24f4279883093cb0e941cf843c93b32d5421f49a592e6274a4b4c2751115096e57486b70eba096a07cc96901f1138e2718ae69337093c29649999c4225f671a843492d73974304495b85a20cac18c490786fa0e3a47cc0890b9923be53e895a83ef04d40fb48e183821572468ce671ced06b668781ad1a210d960de836490b70d1c57d482596da176240ec05d05350d96575822706c91f7e059809f109d1e964ec8d0e8f3325f4772476f86fa156a366c23906d615ca30ecaed0d9a29a2276c579012613b219ac92f0669184614689068023005400888d086eb06fc00883748ba725c435b85d286131844184429985320c22309c6110c250c0e14c8612822b045418142f5822a0bd20b8c1710c391a1e0b88e56886b05c472a42bd857a10d2135c26b08690bbe6c382ee86bb346c1ae4683951e2bb21c3c38715e1190e3218af081f3224407c45c98afa288a0f1c1b703c515b604989a48a7b266c5784521817623ba275c46712d50bb6059885a859b024c3ef42b786be04e41f48798841b1dcc10642af86de1a0a105c487041505ee0bd8aec81cf039c29e415b81320254253403d828200f2013ca9f004e15e454f80270ea62a7c0138a4d0aea129c1768582811f129c54e402795d22a7c0ad8ae5149a0abc15b8aa915462e1c55384a5004e023c575869715e109064468ab6811f024c57887d90fee2b9c3b589a50a1613ac43688710872209440f895305721aac36a856b085615640b5816d15062ac2013c15b15e22b945758697149a1a1c54f898b15d6056c15782b715462a9c5718ae515e21bfc57784a504162e1c3fb8ae70ed6009c5738687153e262c52682af056e2a8c5538b870fb21fdc4f2808f12a61bd43b788710ad9023e5268a9f0fee0abc15b8aa3170e2a9c343898b13ca1f7c047805d01161a94575408f95ce1f643d2875708721de41cd842b11c2233c53b82cd0a41009e25382351362174c2fd8a350b92260c15a810315060e0403b83c713ce0f141e1823906b6090439d808f15ca040c1008026811f031c4a9808f068e1bd457d800708550e061c08aee85730b444cc42b7855e2a7c578815b15ca293457586970fee21ec573863714320adc049823b0a160ae215bca25145e2b9c31b87f70fb21a1c11a898b0a8e27943ef808b056e017435289530dea1dbc204856d8daa15642158a8311d90ade57387a50eae10e43bc87811046207446782b708550ae62b68756856f29dc46142af953e2bc40ad8ae5055e0adc15c8aeb11f22aa4252831705ba0b6c57189a9018e02ac42248f995d60ae415b82af15e21fdc0ad8ae50f2a23e424d8af091f30c5c16e82db15c626a406380ab108b06dc54a479592561f02122c8f90489034657180d110891b565738779129d14864f1824887c70b4419786ea85db18f431f8a9c82b72a7c526815b0aea15e42538a9d0c7a1d4c2c1415b953e1a1c0ad898715d10ab625b80c6831323040de82d111821bac04482ed0b99057e2d388ef0a41056e5728a9f15d61bfc57787d9127a2b0c0ad897315e22ba42a788310b1e13e42798a8b094e0e144f2818915e21f6452689e902be255c0db844083130dac1cd82390f6e0f8a0afc15f0da9056e52687f7153e26c45128a2f146a2b0c57586ff016a1a1c3ec893d15e22ba42a788310b1e13e4279882f10520ab449e8ae9106213e42a78aef11ba27940458ae302b61e5410e8ac082b706240ad8a5106d62b12156c2e3046a160c24d85f1154e0ab41b587570dea230c02e895314ee12dc0634ac587c608e2561ca9f0eba2ba248ac9151dc5261e49e883109e6262a027c04f01c20a6a156c93d0a9e20c42c784f9105e0dac2ec88c314ee12dc571834d018e0ab40e34795927a08f425a836f036a1e522f8c5f11306059c4c3479595c6223402a879495831d5c37a805d12a6031255fc1d514bf0a0452f40ff81fe2ba20ddc1bb037a1f3255ec36b08d118c64c189cd152213a2162c0bd10bd04ce09b81330465075e31882c483a7074c0eb811d12d5297e09b8a5e9577178436b446f9552202c50a41d585ba2aea023c1cf008e0752204ca8908110cd619a846f0dbd2aee1be888d0d0527962ab86da93bf35b429c44c19dc23b8c4f28ee3085a242c4ef84c0928f353c4a344cb8ab6132c4c746dd9cba39822b8c5710dba03ac2d842c784860daa159c2d10565) (q (ReplayFast.packedGroup 6 0x6ac3d8867905be298408882ed0b2e0e6c2c4858b1081216e5788aeb0aea15e43a78753094e216c15780b715dd216e578849915d2216c03c8ac716122bba42dc5790aea129c3a7875310b602dc5774ac785be0b440bd485b95e2126457581b70af215d42538ae302860c9c10d81fb03fa080c574874907d20d9c15b8a4d07ba0ffc208885b06fa0b7c16880530f222bb449e80010fee00cc56383550be2023a42dc3170092216a58dc37906f92c665548680962f0b4424b8a60891b2bc4229836109190aae5738a4f05552a6651a88e914420f9c54c4b13949a2852588c275072d0e861d0818a92d707144b58e7484f32b9c08e827903152c3e285848a8d1718ac34540f9901203e24eccaf113b2110a454c62311512b764858794953b2b94349859e920301743c848c380122b92287caed0afa24bc3ae854f0a1e163a421c543145118ee48088428107262404142c1858218ec572482589fa1d8c2d94127824e19ba378c05d0de20312369c7730eba07c215ec2bd1a1e09ac1368ce919ce2cc468845db8d6e176a259c4b315c91876369861c84ab09545774355904a2bb2130c2f704c1074e1aa81d28daf0d344a987d908710bde17b88c28297052c36b499385ee264a2d0c5a115c903c60788ae49433028454e44ed812e13b204ec09d143120160498804958b0d9c4b98a4f07290fc61f88ae6835725940d549bf94ae26fa55bc96514450a8644782a0821b003c08646358c6a2ada144c27705112a061f68adc8a0f141c5764a59958a2bb2204ca5908111f7e05c87de8ba322442e84011801e0042091caf1024610f2464c2d915011aee11286ba8e1b0a343864375801e0dd21a8c94506a10c061808e6c819f033c464401b892e09fc4ad40178036005c0d14a138c4613ba0edc1db1426158a05bca4d130101c652680b680c72974577402580e20094031450f84ca29aa1c6c38d0a1d2c360dc838d087926f612184ac8107020c4de4b0b8ee61d8c0fa42b194ae0ac2584c3670d6900d65728a3309fa00d250ccae50aa228cc50c46a98d52135a583c32d064a066a39dc8290736208c08542558e76095411b43019cde0c141804b0395ca28662eb87c485e3127c1458a6680e72bb4197807305e11b661cd87f70e3a1b62480cb63107d201640282e3120123a64748a18831b2ca40c64b0192e60d9c52687ac841f1d742d585ad09f21524337420d823a062a040c20d0102083a540c073153d298622c8a84937b33ec5738ae519ce161c4de446b92e2293c23548a992c622a2511c7b11025285e52d892c80cf2bbc11b825300cd264e46187769097212c213441b84ca106a4bdc97b15dd25663bc87810ab1245610d8b0291fb044438c8238891b123457848e99756285a454ca4f103109ce11982730fd622a2470c94b10161f6442f404180820c5a461c989052e341452089468f0f2b9430f8786916713f451e865c90771ae428147d595c60d344ac47b7811623a22cacaef15d21c642ca4109927a230a080c10102121e6a3d4c8731165075e6a781d68f2b2454770471b95c6022453046f7869e0d1c0cd46d78466196c4b646cd927a12d233bc95301162b8c06b801c8a77041429d42f99c020be22a5c54b07c90b1e16385d88bf3179c3d480c10dae0bd20d5c7d50ced068e6878d1103562b942c38ae70bf2068a35dc08b0189186e3ec8a808b930a2c2e445bb87da1c6a2a2c13f07da0f72004c28b001112565808aee891b119c206400980122bc21f2c93d09fa169a150c7f50f2904ae2a2861a8087251418c400980121d8c02188fd06ce104c24b862d0d6a053c1ee8a3507ce13f449e81c9082a12d4095883b13261ebc3db80f10fda288a004c043037223f4209814f15c6016c575822715c60d9c24b834d035e0f7435980c707ca0024069408f86ae023a054caeb091a1194565404391fa02a402187630afa053c316892f06ce104c24c86b507ba28d41f388010d75010e571805b015223f41b38413092e18b41a686b515d21d6c44080d7029e0f7451a83e71256200407885a10e2e022c150849505be0b44212882516da1ebc3db80430d9a0df4369823f0b75125647e8367092e1ad420983dd07ce18b451a892b0eb620040788ae3069a1e8c495888f084a2b2457540a991fa0d9c24b862d0d6a238424b814f15c6016c37b89a9069a0b6c44080a90156172c24a48e18ec613f449e81c915c60d3447082df05a22ba42a7815f110123861a68316892b0884470434b8696119424a446d8fee11b2582c37d15c123f65748aef14fa23f2270caef145a258c270485384b218923cbc5450b5d177e11482f289c32bbc2ef89d709c10c4e4b283128d77186c27e88530a9600c426b87970d7512ce47a84b2801311940044b0381161fa2580ca7d11f9168657485dd0b4205ac22248fd95de28f447e4475927a13f423a4aff829e127c1ee41a3834608da259c8f106d613ec259483b927a20ea086c0fb021a004257cc953077d0fc611383f091631adc4584825884a0dac412414b82a6052a34fc69f0ab12bde57582270fd112ce25984d695e72aa457946f785161bda57aca7d0f392bce405866a898f29f426347e995d6119c08d81ce8aa72bac23387e885130fb42a940cf8a662904144835c810f2b8c067808695c30d3418b414b829608ca41dc4fd1466264c41d40b78fee) (ReplayFast.packedGroup 6 0x3512480c26b1a8d14d6135800a85830b0429a4537858214da347c2c11a8514ce4c48532852f262414b424f849e14ca32eca3d13551876059865c85ef0bdc34741b38da21872006c00d0365128e24d84a2900b0a04480450f8a1e2ba23fcc2f715851f764b78b248fa31f74576447b88f62b9a04dc09b0fa109e62fa8278816f258c05b44ed813e2862206c09509d90a16449891680330a140ab801887f31034578433d867a0fe22e8c7ff0ba1027604b88048133026404e431391220c4a086c149021918d63fc8634906b0284581483389f620d441983549357178c33787bd14fa26aa55bc7fd11362ada3e0c7f50f812cb64d28aee963b0d64212403b84fe125c01d465d8f0a177432e43f195ca1d6c1f84299963a35e45968d470532290c3f24b31850225b22b1c24f052d0f561ea8017129a158a597ca9106b12cb60058d470c192cae52686f8965314a417c4b2795ca1d6401a88b5047124964928ae4944f2b8c1a68a26959f23dc0828ace948f10ac57e8a4710d12c9640488129243030c4904b23855e06d2461c3e9027e0f72155c2ab06d5212e02a80c684571de4115470b866609fc18d46b58d6a230a1a9c9070e150bce14d8953109508a6114835305e52c8624d83e2944f2b8c02d871a8adf289c2b74487890e0cb418e4913928a244c18e485b820e19ba043cae3043a021a3eeca7d0fb9150642d8af082e72ba42a08172920f241c42f40e789f2039c2d3475989fa042a084c357021117de5538aa3075508c6573819b02720642117c57d03dd08b64b184ee845708c4117822d04561a143ac85f6963f1ec411a42ff87360e8c52d85090cfd0bee17f82fb03352c761358989052d2c6613f849707b911ee02d847a962b1dcc3ad81f4960b2a4409144a3869a0b44191411585ea128c08a4b03817625520d9c1b311f12bfe5728a2d051d2b1e16f843e953b24f445a418d831a062a53cc36b0ad1216e1b8885a94c72bb40008033099126a61998275135129565738cfb0b0e25d2065ca2b0f62032a237c9450dd510362218b570819101e04b809308dd085e10b84de87f70fec2038afa944304742fd819e8107020c29b49bd821619ba4afc637149e288249cc6371552237a180c9bd060121263ec8a5b127112263ec884887f3080c24483f912bd294e19783188c2f2bc421f897306ce2c4a30ac6150c2e194c7104607869a181a296c9890a5928ee51d85d8948b098c5774a3b80660e0a3b7ca5f0edd181e0da870d0c0d1bbe1a686ee8f1b0e6c38e878c93ab0b4424247b995de1ee44ea859c907b1ea443984f9107927a63d8859c9377130c10749818cb60c5a433c88f10cd25d66828a408b3b16745774797925e15dc3cb489995e20b4444c421f89322c120fbc1b703ed084e109821f15f522d627e88b481e320045728a3301e1251e0ac819691fb385402f8a548e5f2bc40db885a81e324c427e81c901e21cba3e8c09315d21d744c585430bc2165a1d0c54f0b650e7e1cf83a0835304a447e41a58fa206a40d282a28f7f1d743df40278066009a458c76311610f061e08ae4920f037c43448b18c5a294a42dcaf108ce048a219c90715e1107611a84af08650bce20e82f288df0b8c23745c790162c622cec59d16ee171a347cd37158508364508091041911be526846e8ac726ec2b185e487171a3c2fa8a170715205631b8a4f1429100649e84008f8b1ebc4c547bf8a9228a23d3ca3d0bc61f12370c0f104711a8651987be834721fc35087a70345189e5728627160514e61f3800107b90f0627e859e84c31adc4b883c0819f0b0469b85371312033c4a38ae90a7209841ea85e5000a068a34fc8b115d1043e1f0869e81f703ec087416b902a09a20b1c16302d61b82394c2350f6618d228acd111a1e358c6b283d50e521452320c64115dd20f65c7883c87e3178c54e415395ce054c02983f0828f051c1428790881f2a444c743bb95ca13f41dd434b843e103c1a5484195ca291403e468f93d21a3a2e8c96f0ba11efe40087be8ec3017402a80530ec22b9a3edcaf1152217fc0db8aea83272b9c0c98b1503291efe3168aa911d11cce2a884a710311246578846515e212440db85fe8e0b18b4311814512ea2b9a2d2ca4d099e286a2c4c1b715d5111e0dc838e80ff2934531407d95ca188c3c285a480d301a403e807f15f510ce42b8ab6874b111c1d282910526127c57882d103820e4457543a582861d4c24f84470aea15e43a784a715e20b442c48af106e20fa421983a507b9162605b8aee888f162414982910aea15e43a78753088e2bbc33c80b68b13127c2e487d903562b9c52d85750af21d243998753094e182c2048aeb07a22bbc5748a6501221ecc4348705093e0f445778ae90a921362218ca570861111e24f8af105a2111a26ccae904c60eac53c8a3b0f7d111e57881c1023d10c626c898088230a4c3ed43ff84fe2bfa1dec459088d0c7e674852883fb2e3c42041ab8e921ccc0a18af109322bac10d81b703f6080c0fe83270af215d4571885b0ff60a4c13f828b0356196c1be8089063e0ef42ba85790e9e1d4c33c80b6877b2bbc1f4836700920d1c526898f15221194233819b15f61f6456088750862129c1de89cc868f0ffc2088afa863f2b8c1a3831f00ea218a176c347064a0c7a0d5c5750af22ba411f837901ee0abc3f6810315de))))) (q (q (q (ReplayFast.packedGroup 6 0x5e6111871280571cdc01540c5944e08ca015caf109361cf45788aeb018a2bb40bd8aef00560abc49e817902720d9c3fb854f0eba01742e8818f05ba0b6c16f81d50cb6230c2d9800114961fb401985d30f520d520c7caed02f62bbc157836707d204e4339822500ba2a14564844b089e073400083dd031e196c571805d0dee1c6a0e6caed127a00cc56a879c82f30314576817b15de05e4578836103990aee1ac8a6e839b2bac112802b00ba19cc0bc811b031a29340628aed02f62bbc157893d0a9e1d742e88393084e2a340e682dd05b60b7c1be813314de08ec2d98459061a0e1401983550ba62374045858c82f31fdc526817912e61d0c50a4179818a2bb449e8a4d0ba2109c5468af102f62bbc2a7802b0ce61d7457582af039a0b7416d82df06fa04cc11d85b3061a2bac576893d0ba2109c546854f00ba1aec15d82cd11ba11cc54384a70be21e24553836b0d7e124c2de81790ae5186e41b88308b67017433483b512da2b8a0e6caf1149a2bb40bd8aef127a153c56481cd1742224c4cf89eb140616cc05e882f094e1eb2213c5790aea1cfc54343bd8242098a062c0c50e8602da062c0c515de0f4457540c58dfe03144b98a4d0e86160a1d0cae316462b82062caf115de114c1688a8515d500b6571834d005a06d2061c2d108a61e2a015cae50c5a2b943ae802b1466030a015c0c5005600d404c8b1e805703145768ae509fa089402e86af07422b8c06b842701160b3401a836b1466089402e8ae301ae0a6c4a9842701160314576817b15de1ad45788367127a153c57284fd0eba189c3d98ae50c360efc44788950eee0ef40154b1f8af22bb449e87ed04bb0d5c3d78354805700ac12e40c5963e2bc2016c02d01892c7e16886b5164a2bbc29e8aea8d6b2b94519862d0fee1d0c47444c795de1ef426345ab85161ad2107c96314561ee43ae897b0b561efc421820f017a08e42ce85d3163d010602083a9062e071c18d89a305b62bb405686c90266279c5994b23944e2c8a46ec08f06ae237254dcaf108a62a6a599caed0a9e1d74047823f0ba60df40af850112d92a4e5698a92837718b43fd81bb06212c666a78d5716320bba2efc463069e177a161cab105850f564bf83d508792be66a78af915d5020670480809527010c2d441cd95922a142298a6e834722ec0d1868e81bb0dac11c846906b20732061c0dd0186135a525c7ed028e2a4a395c8910fb9147645d8a4a824f1cac09340d981b214722d1c0dd0186168a592cae50bc6105226cc75d04c617dc26c48879546166a040c88701012be669b86e915f10e8649e83a0963334dc1e64af9887a0f544bf43c187822b9256bc8570f810f062f183c095a3293443d4a8d81b2030c1d04a698b721efa459c5e3116525ee06c8ad692cf0dbc4bd451d818616c21d7c96711410e9e1d383af0319033e63e824f1a6e35046ab8ae915c6033c4ef83f503b901960db8064812b025404b851c8b8f33ec57380d10a5e171a408c36706e22044577496985a20cac4b4490b892e0f422dec5b9020a2be40634435921610b42de8794858725f416184349497355c21e44fb89f60b22524c88f084923264648ae291c3293447048438eba210a370cae5153a1b824d5cae5146610ba1d0c75d074113764d184dc9207114c542459994962a242cc41df95d611840ef4877893613ba3c3c5b90a92169a15bc65b056d199e572875b0f0d003e007866701ed1f0649887c090b714dc1e6887f0f491e1622c89d88eef09fc569468187da2c62329c35d14aa33a2068ccfb135502064be843500f7194c70e406d95c60d34068404b809601b4040807a8a5708e43c284f70f1e16fc29544af895e100411a45c79176081c347453389320d9c1ee427d8206178c577845304f90f065728a3d07810d762998a4106ba240c29644ef844207ba0c6c18d15cd10f669b87771a9e0f32188c98f087a2bbc4b984ee80e71f34140837d04ea06ec199831110b62b9c13f807315de258c3e6823d05020df413a87fb06661a042e384a5063a254c1cb8ae30a1623245768ae901f229a2188c49b0621216e24d827f00e62bbc52681bb04f60a043fd83b714922b92413c4590885049e5488763024e2392395c85b0ec513163f187210e5621dc57e43b78e0a08b2039c07309361f34140837d04ea06ec199831187e60e5c571805d0f86131404480a308b501ce3e6828106fa01cc13a827f149a08f43fd833316661f34140837d00e609d413f8a4d03761fec199863f151a254c18886c50c36022c37a85cd052a20ac410882704de2c0456483b6951b09fc31f8275149a1fec568882b0fb22a32568c8e915a22c92599c4a7136220ac59987fb12a61bd2599c5d10dea2a1c4a58b25894a0c72546c86500ba142c38d8ae684af252c1a9407395da095c22980728ec72a4423389cc8d532934252898f1522119c54642fb89f61aa2138caed14fa1752128c25105f609c21f8cae5147a0fc228ec7ed0ec61472581c9010fc92b0e3b683ba87e313d41f84a1985b61f9c384424f849e29041ae8903133526ae2b18d0506ba2954674899a93132bb40bdc7bd14fa2b540bd420d92ce083212fc56304bd10d671b84348d0f38dc34348a39c6a1a1a443c8a31c451856443861485df35bc17747779ade1dda15ec2bd1a89245e15e8d4680170af4005426b84d6) (ReplayFast.packedGroup 6 0x236038801f011a06e435b86b915d624f42e8808f151a0b8c11d80c715de1ef44b18a7d02f626442a089b50505031e49e84670a9e0d844e9898f03aa15541ac803506f5030e39285dd09b502365758071127a2a342a7801f0eba119c0db802b02f62bbc1b08555057501c65758aed0056007c57682d1088e25cc09686b90d6e2934267849280570b4400f846700e21214577857d00560ef43fb8a4d12ee0dc400d85c90a821a6413c4071803e119c168875d036e0234038821b003e046c015805d11622b34572866d13ca0632038c03b15de1e14038821b08ce0b4415983430ab629340dd8ae5026a0cf40614071964a28ac34b850d00e21bac06f40c382360b4402e89d913ca11340cb86f715c500ee1b080c2803f2bc424d8af1003e00ec06385750af22bbc51585d1098d031e575805d0076007c2ba8579127a153c3ae808f0132031c34b8920818f15e42ba808f0ba602645718227018e04e41b3890b07d2035c019800107ba2884149869902b6011206bc36b127a035c16882df06a9035e564899e818f29342bc8575094e1fdc56c404583aa263a020cae3044e0d3414d857d144e2b8c1a685750af224f4047823f0132062430381b500f2268c16d8133166500ee5758045093e2bc4020801f00ba06dc02284d515c602d43ec8887127a153c3ae8ae5082a125427e8a330c5a2094081836709ae035c07b817d018e10a401d89530116236c1d98a8908d9010600f8045127a2a34015805d0d5e2b94020875d0ba2261c3578ae5029e1f640db87f70a9e2b8c0ac818f047e18f44b885d304b60df43aa836b15de103c1b3811f0d520ad456489eb0351063e2e8898713ce023c0d0828507a219f2022caf1093606dc0cf84d5031e007c3ae802b0dfe24f4546805d008a1d743ec893d1062163c44387f7149a06844b885d315a226c41b58aa7144a1cec4178869133e254c53b82ac83431d742e88987127a163c4f388870a9e0d5c46e8a6b011629dc352845b12a6170c2e08a47154e16620cfc18f003e29343fb875d110e24f42a7805d15ca1abc27e8a330c5a209421084d7154e05f43ec8ae301ae031c214895301161bd41d9842a831f06dc0cf84d5031d067e00f86af15ca0106015801f00ba17444c389e715e22b8c3ea8a27069a022c0c088dd047e088c0da8040831f007c49e854f15ca1abc412805d031d06565388ae2831f2b8c1a680d703010476014843c817f051409c83c0803f2bc424d8af1003e047405f8aec82b30a4c208896d0a020ea42d440bf85a21bfc35c802b017e1f2c575875d0aea1ae43fb8a4d12c628ac59287d90a861a5c42180d904c6294409086d916c61c0208ecaf115d62bbc00f857515da1d7408e804512162bb2022caef08a60b440228a4d0fee06dc57288af146626c208ecae30d7200ac57882d10eba15d42a1834d0fee05642ba86b9047a04720accae51162063c35084fd057211bc2d4411d855e230444e87ab0fa9007e00f8af0815326144c6863a80e32514197897b04a9007e57682d10fb2017c0ac86ff00e239fc726805d164a28ac4b18a4d0fee1dec09c811d03722bac78989d11d7e1ee41d08e15071a148c571801b1c0202a41e783d714a606843058319003e071c6338907064a0cb42e2834f095a110c67484ab06ba142c336843118fa26540e2411d82b21bfc5928aed00e2047416886ff06ce114c5428aea823b0e9410740a995d6089c168805d159602a423084eb023a19c40ca819f160e0f4c18c438d949a258c51587d9014202cc2c685e1071a109c40843a187421bfa0e2ced1097e39742b1853512021834181861904b21894183864705ce1a3c2af8a43134225f47328e770672214476c8ee90bf214947728ed51d8a07147398e611ca2272470e8e090a390ef64b18a2b0ba6275c4f487ec84f31fdc51582d1003e182c3c686f50a922bac37f875d162e17f426c85f70b31083e20389630dfe2c9409c87f7149a0b443ec875d00ba113c1e783d714a61e8400f8907041e09e433f85490779113e37f82d10eba0d0c2038a2b12c62c941c68ae3089e037c37f8b1715d509e605982791021113e110813905a21c0c20882910f69037e3fb8a3f04aa1bd41a880de871b16341c685bc880f0b4437f82f115c50e861458ae3069a071a12ac7b9146e152434e419d8e961d14474419580ba047433884a082bb0574556415995e22bb4577815905a2114c1b38a8515d5063e14585c9031e11cc1f183a912f62c9a0accaf115d62bbc1d087f7149a2bb4203875d008a15e42538ad8808b2bbc22982d10fee29343ec805d036e04d410d8697081e22bc22789c30b1a26c44e6811d0ce228d439d819502261bd40ce815912a6011412a43a195e22bb4038840705a20e82203caeb15e2114c1688ae50c5a28cc5808a8480e3101c55489630c4e01c2203caed0be22bc435b8aeb037215f4577890b13a625cc554840715ad189e3fe889b144517c601580bf8afa2aa41118acd017e2b5a06fc0df0e3917163ae86b10d2622ca0d0c05d0cca068425545bd814202cc34e451d9a9e1472274c3bf08d213a22d9c9510b3116363ec8a4d139a058415a45738e1a0752249c7450e962852221c96103361184221447384ea126c159444f843607ea213ca91136e209c2e2438592de262a112c8bb1631088e35b863d1599063e14584971611)) (q (ReplayFast.packedGroup 6 0x22da095c57702550af67688e6d060a159c39c8410840f33ec5738ae519d214b410340039d822bbc5768e4b057a39442038e61060e103419c8443139e1fc43258e6d1cde0c141ef890900060bd214ccaf107220cfc16e82db0fcd081e1e6820705310bf64a884088343068472841d787ea075a179c7bd147a11d2153c49b12b50a6663383cd0e6a14dc42d80b90a450a5607785b0849f142c17142438fb2296c28484ed09161fec30541ff8b8612a20f9c2970ca507be48b87e4805700ac57840c38186225a0e1c57b10cd06fe19c89cf0c521fc41838ec50c963b54775843482e328b4454414d88b60d7209ccef10a61043e4058b1281ab3ba429240cd829e054447440a7913e1232025c5250095028e36183010f3102163fb86e680970f74227402d894e1632015c49b0056012c5718221005a00ac57184b915ca11b40258085111e200411084951466053c0a88149029a23a45508aa515d606dc19d8b15021e028c1be840e814705340a48ae3014602ac1a6837d050e0c8a016c1f3005a07ba051cae30442220444189530f6d02165718221010a07cc05181ee805b06fc571805b04420d34308837d005a2204055888a81472b8c30886ee810b05340a48ae304421bbc1a6837d03ea0c7405588808097126c0158ae30442012c0a7843b15d5012e0158ae304420214236802b15c612e45728495029a05241be804a810b10ec575404b805605340a48151149a3bc423685671cba31f457184b919ce093c14c8d790ac6240411087e5148610a470a8ae50fee08b4760858903ea2c544c7840f040a07fc09c802b15c608840fa898f097211b4066802b15c608840fa81ff081e12e43fb8149149a1f6423684530896012c4708ab5111e095c02e848904860bcc045835b01aa028c05380ab0e2e094c43a85cd010a1fac1f7827b054d033620787f7029a052452687d913b210fc457888d0b1a070c06641399c02017c5198421134205c450d8625155e392c141871505fa04e44478aa1154a043c26841399d8239fc194833915d6119c2328ed1090204e20e1c88f04ad03363ec855b0096254c0e18294809708143ec855b15a6254c1cb87cd11b6017404585cd00960332239c05f02e111b6236802b15c6088424c814f08762baa03eca3300f911b6015849b08da2bbc52684e7123a2baa236c02b15c612e45728a3315da126c5758315123a2c02221cec10885117626288790fc50e8641c844480570e8405a802a811b174404643a187422b94578869715d50bee3b382fa88b71cc44ba44119d822bbc730840d067210444e78ec50c961fc41ef8e6f05ea2414001c0c10006216221ac3df0869113e06082f4888f15f456b43a180562bb41d08aef0d420b4c57544439d8a104221ec259050605663128715060e056221ac43505e9043e57284b30bba043c49244358a620302208cec115de10443c1853101820bd422e84158c9610541dc8ed088633b1420844299c2a017c30c42fb85f608e2213c6551dcd105642886488823214476d440d9cce39e2203ce650c650ffe29a860e87e314d4306400b801618321efcf130ac10f7678985e681833c4c06043d3928a1294488831c87a3200c573438d871a2bb2106c6b7041902ee05d861c830b0b540c2428d8d720a321b2c80706c90f3e4ea8af08347093c0d140c381862ba21dec48f0bbd0d7e57c8ae880cb019457542b18c460ac217dc2fb15c9024e04983f08097028c02542e38af20b8a169c90b15e10b0615d82c08587203c20642bd8586065a15dc35d0d1d00ae0158af080df0b4c03742b986be102c15e429b9a6e0f320caca4d0f5902b64a88aa70f021662015cae305720e845778aeb044e1744015834d00b60a6c0ca854f127a02b415d8b230ae6269a15dcae501320aea015caeb0d2e1f6452687f705721744572849b0132153c49e802b0fda209404e885f0cee262c46e42b985722c8457642b995da126c168832f057200ac1cb831884bf097c52043b3949e18dc50e43a584b218a209bc13712d90ae64a9894b057109e67008278814b029406443a195e20e8434b8aea87432b943ad862d07810e3647b854d14b21f4444a846e86cb252c3e9886a86832bac08d836481c30d04530404d95c6013407080cc859b259c577428d8aea0b32143c287051a0312022c04515e10de6247822988ca08a21a1cadd0b6e10d218acaf105a2240a0e2c1c5019d051e029814685c718ac42a42bd87ce0ffa15dc7ed10490a8e3e7886d05450ab6005860d1a6e0af2007c379001d0a0e7008e1500be266213cce0911f9095628085a684472bbc53e87bb0cde19ea107c3f5038a07720e8c36f04e501ee451807b0d0d071664685bf191506ee31b8a5713c106a631b847e832f3854558819682c321944e689c302c21cea01dc49b007506867058e1d07bd067e6b288351ac5031e576836b018d065e02f897c831f155c29f883a82f70f3443f852e82b30ce409ccf13062904b61b584e881bf2bdc3184071881601c206bc417031901c61b88070818f151c449879a811b2aa42c082a080e304e43404041880601a2015c08d0af215d45718071003e1d7402e8aeb110e1744047898b0132174c0158a4d00821f640db87f702f62bbc1b08aeb08ce24f408d854f03a2263c1ac8555157e29bc2e785070bfa139448388f111ea1c84512895115f9) (q (ReplayFast.packedGroup 6 0x15f415040f78fb2007c4e88aed13ce24f41b3875d149a221c2e887570872262c5718aeb10de21c41cd89510756153c22285fd02062b2432b80f705ba0b6c2da82550295033603a807d013a033401440e788ce15542208359066e1f1454740cd95ce03341b38aeb07220b7401a89fd056d03363fb89d115da24f4574854f06ce1d7457584670aaa0d643ef837b0736112449089ef0ead00a603e8aef019a00a205bca5b0fb229942fa8973160a285a051ca5b0fb213b4048863505fe08e405182a312ca19e446788c513161fb436440a394b61f6427682ff0cde08e442388cd054500a6633829715ce33f40a6890107e22ba45778ebf013a01f403a805f1c2a38043fb8a2b164a1dec0738e4d149a12fc05b89630cd618fc31e87b919d2111c2968e7f1176157c309861904b200a45738aef13120b441b8840b13b2048c226845108c60eb457182ed046100a6768801f0eae2b8c63e88730bca34dc0148adf0506101c18386471a9e0f3472e89df04f239442068e610672273c774804b086a028c76283f51652110a073caef14fa039a04ecae900fa1d7403a87f70212027431a8a570c6e06a456d89d315da0af45718aeb0d9a0a34414808b043a2b0204ec10900ea1fdc574807d0eba2b9c3ec8a4d15a204ac00f809d0eae10e4125875d0a9e24f404783570d9a0a3440f8829119e26c44d285d884972bb422989d305a2185c4b9840f143e1d3c0b0412b86c2274c57689e7011e0a3448a8aea821301f437f8aee81cf2bbc51587f70eba24f407c89e70f7a1b0412d81091316165428940cd8c6e02da03ec7f7093603340958ae515d2039c4e88aed15c61c44573807506b6296c3ec84ed127a13f43af8ed11c2a017c6bc8e0118ce0a5c673835d12020fc418186191c9609642b38cfb0a5a161c45d855f14860a0c3148c7d13123b043b6854f07ca092c158879305e601f42918e7f020a264c18382791ca2234419c89cf0c96397473087f11d8a1e0c76a804b1dca3b8c26089ad08110d6e24d80cd15c60a6457540cd82562b942118ae714661fdc24d8ae3019a13ba179cae50eda13f4498813b0a9e2364227412b95d62a5c57140039c2a000a073c12b15de2b941798aed0766039a095caeb152e2b8a073c7f7165501d603a8ae90256279c3ae893d01ce2b9427e84b502bf2b9427e809914660d6c11a414588ce0d841e7835913ce1d7449e854f0aaa13243d7898b0bfa2a3c2cb8a6f036613e43f6815f15c608fc1a6884b0865039e0a2812b00ea2ba44f3875d15d624f42a7849b0ba20dfc23a83e906ce050c145834b13a20ff4359845f0a4200cc57180e70d56164c2e982030fda023c1e0858f051a0394045888888eb0dfc24d89e70eba24f423f845305a2274c457836d06de271c5738475050e03144ae84b488ff279c2e8898b0b361d7449e854f0a422b8c1a684750aea0a342c7826501161a9444487d508fe14ec11c805d149a170c5738a770c6e17d43aa85f30f021a3223fc2650a4228da23ac5d1149a2a1a1bfc49b05be0dfc1b3828b13a22b240e6845e86ff279c2e88893149a2a1a0a2c07515d204ac4f3875d15de1ef453e893d0a9e28ac2e880e712c61674263889306fd04ae03a8ae908ea2b94571849b15d61c2427e876d127a153c04c8a33028a0c0409588d9095d051623a8ae515c6126c5758709028a28cc3fb88e888eb2bac54b8ae28677126c571833b08db051443b445f82860fa4000853288b7195c2e7444f95ca026427e8a33095d0cee1a6822106762202225cc6703e6171c45d8c8d191621fc2dc87a480fb2b9427e88b500f90836572855101e101d603a8aed15d2125c575820d15c6113c03a8aed08b60834571807505162bb416884970895116e4e88aee889f26e41dd89d115dd112e49c8a668827113423083f88783084c26f8afa841b01d45738aeb15da0b4424b8ae9072227445778ae30e22007c5738ae3044e1d7405f849705160b4402d8413013a2b84223863d041907f627c86cb0d4607f21ddcac315c90ece4e88aef15d22b943b683bb15ce125c592871115c5032e57284fd0eda0f0406585508277150c22f4075893604ec1d9807509362bac3828ae50d8e2b8a1d9caed15de274c4b98a4d0b050de63d38ae482771fdc52686f880eb2bb416883b308962bb416886ff15de114c2278aeb15c6089c1bc805b069a1bfc57782af050e2bb4168813b0c6e126c4408a5d042e128c2308074889f29342c1849b115d112e5728a330c5a1fdc47443b395ce112c51583b288972bbc22989c7093622ba1d9c9630765110e328896a881b1b7420644079cba101a21aced1097e1dfa180c28b0601104616d82dd0fd621da204c95111b51006519819486d3254c1a68352800f12040038794849b09341b4853887c30f842ac43d1892e0d9c542400384f2000a0dfce5d04f206fc73f891f04ad011e575811b0436119c023439789fa1b8a19dcae5127a1fdc585833b0391016609a827500b21e420dfcec1080e0c1c7688e51037d0d6e3ff840083932b9451981c90dc10cee2dc854a865b04141df4075865a01d41e8432989de26bc533432384d60fc20ffcc8d1916148c2e081fe857b129c2c241bf9cc20af446881be809f036c027823680f73b44760807b080e056418382bc838f0d340e3430585ba2862180c15502ae087a06dcae301b6) (ReplayFast.packedGroup 6 0xc145807915c60d3419080c915de2ba40018aeb000e00a424e898905a20e44011809107760a2c571834d064201e43ae897306ee2b8444589231232247c55b81fd006208e40d28a9107f20ba447c84cd027e08ec3b085cb00f608d2064c029093a2ba45308003004202c405c86bc80432bbc3ae8aa3154e27e45078a09137600842ce81fd09e61ec4320898b0a92280c3df407b8a0204ea018c7bf024a0cb2011cae300062bbc574898905a200a424e8007051601e457584130eba2b9c05f82270452008c23d8a2b069a0c84570888b12462c1c37d802080472bbc5158a090f71001e57480030eba00a424e8e0118ce0a5c7788aa9170e2a8c5538e7f15d6032c16880cd13a6263c2468e5d12e62a4423280070196000c0148aeb05a203342468ed1093a274c1b789731cba2aa473f8aa715462e1c7788ae90eba3804633829701ce2b8c63e834d038e06243fb88c107a60c741438e4d1a6e23e45738cfb03e609ac1918d410fca09bc1728a4f14e60e543098265145239b46a78ec119d2081c1a18d5705de033c28f40079c2a017c3fb86ff0802065452686a909d633a40ff835d12020fc463e82e70576157c3098619000e2b8c3ec875d003e089c43284390dae20a4411839b0c161e1c01180c901120e1a003cae719f61d4c018873b0cbe1bd468889531292089417b831d090e2684704827908e60c94003807a81cf000c3a98028819b000c37f8aee8197000c0148ae90eba1274576854f127a279c2e8898b019625c425389730fda0a1413280368197033457580030052032c5748aed13ce24f42a78b870eba039c00187530051039e418826502122a8c5538aed127a163c41889e715522e1c3ae849d01e22b8c576854f0eba0ed404e8aa9093a0abc14380e681e32b9c5278ae3069a2bb42a7893d04ca03c4576854f127a09943fd881713460d52078ca1b105e042c078835482172b8c1a68aed06d624f4512882f06aa267c4d18a77036a12dc044888882131fdc0ca8a4d0fb21cec417886910ca0d5446b801f06ae11ac57340f1847e0d5a073c05b026a221453340cd95d6000c014849d01962bb449e8ae90a9e1d740a2807d013e24843c787f709ca27b43ab40cb95d22624577409d95ca13f43ae893d13ce12d40af409995da156422d403795da0dac49e854f0d7e08e40a58ac680630d843fb8b01149a1f640b0402182161b2c11c400380521274574803101322bac0018037013a047c2a082d905ae1f9c1938020813b000c04c8ae905e62bb201bcae9000624c404c8ae509fa1db409d80cb15dd000e5758d791c02319c14b809919ce0d7448083f106062b9427e8ae90eda00c4014849d1cfe02744e88e4b1cba26245718c7d0e1e1c2414c830515ce33ec1808ed10b0e14b470a8a5b081e34dc0d1805f0c321f9408e82591486000c3f089f914120ad401b8316813b0264018802915d22bbc5088378806f00dc36b409995c62a5c575403195d2033457280990eda13f45198ae3006224c428d813b01ce2ba44988ae509fa1db409d80cb15de0bcc5768029093a088404e80210af608bc25381510801039e5738639030626fa018cae31af238046338297019a339c1ae890107e20c0c5728a3309fa2ba43b687f71de200a424e8e7f01ce2bbc76080f11da229343ec810901e21f645268ae9019a2b8c0738aef1af23804633829719ce0d7448083f106062b9451984fd0eda1fdc7788029093a21dc2088d3702a2103c3f280311602290c4e9861515da392c54e80850676096463e85230bca0a0c160897f037d04265738cfb0592188c1ca85870f262b1429684ad13a622ec5768e4b0abe153c49e83e5072e2a740e48a4318fa041429186151326096472e8081000605644268ee3135a236a078cae9019a2b8c0738aef15ca1db4014849d06c2274c576893d010a03c457480cd15c6039c5778029093a0d84208838f15d503c6573879300fa2baa073c3bb06f211b457340cd95c62a5c575409d88a60b444ec40839c022bb472589890ace02047608158804324c4572876d09fa04ec5cf88b5114e28cc07887590d960834503802080fb2bb41b084670aaa2c72010c9ff02fe008411c407588b22a3a014c49b0fee033403a807d013a00a44e88ae901ce020c5758a5b15c60bf457689e70c6e221c2e985d102560d5c39487ed1316007c54786db0daa29dc045821d08562b02041c07501ce1f640668a5b09da01f417e809d0052274457681091cfe2ba44c48e4b06ce2bac72e808315d201f404e802900ea039c07b408384aa02e429185e50097319c14b81f312020fc467d8c7d1da23b042b3854f0eba017c70a8e01110e353c0f78d370c26350430c8d5704b21894183808315be277c14182790e2a394419c8e61139e1fc43258ec50f063b5402584271dca0b841a185190c120f9400b831f05f10956576836b127a153c35f823905be2b244f5424b95da1adc12e898a81cf01f4574809d0052274457689e7127a153c1b3824b01ce2baa125c0cd013a00a403a8aeb04632744576893d15d2153c1b384670aaa0d64290884f10e6142452b8756829711644f540cd8fee2ba4573807d019a007c03a809d005227440958ae915ce01f40668075013a03dc014412b8fb22bb44f3893d0a9e1d7452685d30ba21d5c21c8357011e262c3f684b50db6207c46785d88213)))) (q (q (ReplayFast.packedGroup 6 0x3a006c0130019033e1848428819b2bbc01e83f7059a08ca065c88f134501ee5768a7d0fad01e6405807b00f2215a025c371009503263b685170a121e3c13285d706ca2aca062c03d06fa299a05fc03f096102ee07483c88173050c34040b386ae1fb453f40b195da153c264809511f5010e3ae8aed0a9e17f42cb850f008606ca054cae515da28b453e808e81472bb434f83570f35027e001893d0c3502766878d11035a06c2047caed0a9e0aa4217837a8107353c57589c1046e05ec2b2407b925e252c4058ab3125101e64a581c2808b2b943b6804480eb13c4356404b84ee16ea022c62f0c09000e5758003036e2bc201bc719138900d653e8a8e806329343fb839b158100a627e876d1466188c05d40278e861d4437884bc8047319c1ae8d411aae2b7c177820f0a6d00861a28212803b31f46a78c670a5a34dc1e68aeb038a1fe200bcc7d15c6005c0eb400380062bc2003c151026a0de2001c02900062aa400e800715d2000c01480230042009c575875d093a282450089d315da153c49e89e7006205dc2fa85d11306262c0b384448063274c0188aec804f000c5748007005200740108aeb0eba12744e98aed0a9e24f44f3803100062ba4014849d003a00844e98aed0046001c72e8e4b1de21cd43338e7f014202cc216819f1c023b4401385d30ba233ec0f987ed18fa353c15681ef0d5e184c674852d089608946ab861504b2020c4ef8d37040d00c6233855508820d6419b87c502c9008600380230e6a39fc05080b3003a10b40cf8003005212745748e0118ce0a5c4b9836706c20db41b78ef11da22e1c5518aa70bea293c53289831d8227744f18e5d145e00c452785f5130605b457585d3170e199c24e803500422bb41688ae3050e2b8201ac7430bdd00c6200858d18fa353c674840f04be0ffc17382d1160608945768e4b0c2618542b3843c804700740038ae9000600a45738023004f1d7424e80350ba6274c576854f13ce17440478aeb13161fb4571823d051a0abc01383b501160b6c1be8af70266008400f896d0ff604aa013c075087d008e574800315ce00740038029093a25cc1b0801f00460074014849d00062ba40038ae712e60d841b6836f15d6174c01a802115da0b44207858c804716343fb840f05a204aa010c75d0a9e17443f68ae3018a0a1c1da8136803b2bbc574898905a2001c014849d00422bbc574898905a2001c2f0802912e600741b889d70bd61154548858c804302cc050843f08b21af200ecaef0dfe000a003cae90052000c003801d06ce1d7424e89d115da153c49e89e715d600840188027003a00a424e8e5d000e2744576893d15d2153c725800300460d9c3ae857d0e7e1d3473f8037000600a45748007003a00c4022403780f600dc05c85230bca2a9c025402184ca28a4125803700420b7c2128b2f159d00c6013803115d600a4003801d093a283c118402795d6000c574801d000e274457689e7127a153c01483670eba12741458145004e00a424e8003000e00741b389d115da16ac57480310c6e0a2c49e854f0eba1cfc03c82df05ba0b6c03d8aed127a0d54019800111860272013c6af04ca2b94125803700420b7c16e82db06aa009c46140219592008203dc4f91242169c076836280632bac0018ae9003a001c4e88aed127a153c014875d093a2b9c03d8ae7005212740018007003a27445768aeb127a2ba43ae87470e9a2b8c018804480f7099403e8045893a0d9c4e88aed0b56283c07b403195ce2744576836708ce0e4403e85550236054c205804506b21e7c33a80b103222b9451982fa8047001c00e8ae913a22622010c09f017228e200ecaef15d226241688aeb000e00a424e8023006200740518aef00462bac0038029093a2ba44c482d10722007400180310fb225cc12183d70c160ea403d80b90f7e049408288e51522115401040a394c2048c5828a0f005212741c88a57000618d43ec8ae913121d7405184ed017215243df8125020a28dc47288e70d7225440c287631546130a03dc6350122028c11c87f30f660694151898b0a86231c46a8502803b2ba4014849d0006001c5758aef13120b441c8802300622b8c3ec8ae7003e01ec09180bf15d2000c3ae80310046001c5758029093a2bbc4c482d107222b9c00f807b160a298457187d9052202a42a487bf14d20484092810509b623940818953001e196c044801c817f293421c86d712a20c845518a0913761d8a054c7fb073629343ab407b95de2ba44c48029093a000c0038aeb05a20e44011807b15ce007c3ec860b140210e203dc3d7000d00c65758007005212745778ae913120b441c880230fb2000c3ae87470aea15e433c80310122295c3d980a30a9201ec014800315de127457489890aea02443d987470fb21d741eb860b08ee17dc131407b94c2048c2fe85970ec617dc054403195de2ba44c4800705a2000c2be8ae305da00a43a6837900462bac24e839108261d7457380bf003e00c4014800315ce2bac5718ae9000e1274577898905a20e4400f857d00f60f5c003407b862e280436b403194c22a14091845108ca066c0188aef15c61d1c3ae87fb00f6250c489858b06a21b5c13183a3042a0eaa03dc7fb15de20f435e875d0a92044413185e3090614041e5817280630c5c52686d680472bac0038029093a2bbc574898905a2) (q (ReplayFast.packedGroup 6 0x2bac571821d015a1f6431b8a4f0006027c3a187370ef206a4568881515322b6c4b784a701660a140458ac103da057c49b8941066a05e44ac86f282bf1cdc3ec81b715da153c24d875d0b1e057c5458683042217fc3ed879d08ce0e2a04fcaed0fee027c4b787af1025027e0038aeb15c605c4577875d15da153c3fb8173043a1f6431b8a4f1316027c4b98971094e02cc142808b158224f40db8aed0a9e126c3ae858f0d062a2c2fa84410fb617bc233815c813f001c57687f7149e027c4d8412594ba103c42f84670a160492064c37d111a217407e81750d2203220bdc6370eba262c3aa8aa3015a2bb42a78a4f0b1e05ec4a986f503da079404c894f0b6a1a0a0bdc98b15c60874576854f149e126c3ae80030ab6009c14680b304ce08fc330837d15ca050440240278116041456080270d0505ce3ec857082e3001c3ec87f715da153c31b8a4f09361d740018963012229f40dd84bb0626124c3a184e302da24cc05e885f115a254c1b5855b05be09c44cb859682db2bb453e854f0eba0d5c11a88bf050a2aec11c4167836e297422082dd05b622343f58b30826f2bb4577813714fa1f7a062c49b000608fc33080c515c90586163804e8137126c1a689a315da04cc2a7809114fa01ec11a809b06f5018e44a835712e217ec1d784eb00c5057e0db849b0d661de43ec8aed0a9e1d742c78a8b08821f6c248815312a61b3c23485f512b227744ab415395da153c001831b10c60cc42e180e3048e02620a6caed14fa29941bd414b8fb22bac10e81b715da153c24d875d00060d8409086b3151e29bc2fe859706d60cd4081856912a60d3c019899d11d6022c0e981cf03b20e741f7838081d31424300836301d216c20a4c54f0eba000c4188a8b0a02074422041398fb211ac267411988320dd408c8946826b252c42440a78af601d200bcaef1456258c498880100062ad4410882d10e626f42ce400795e2005c0538aeb036e0b4424d800708a622bc09a8aeb152e2b8a09acae5123a1002003caeb036e029c577800710ee2b8a02bc21b0292045c02b801082272bac10d81350226000c19e81b70236011c1d38471031a0b2c0cc839304a1043e2c687270d9d029e00b8aeb02962bc4573813902e22bbc05389730299029e5738139029605c45778003021e2e7c00b8af115d606dc555862112961f640538ae301261f645758aef08a606dc527815906c2054c5488898814f0b540538857081e11aa0acc7d90e5e2c140a9c58d06a5043e00b8ae70272052c0b88aef15e22bac08789730299043e57381390296188c087414d89360c520a5cae702722bac00b80030656107c0a68af102960c543fd8ac482a30c54577414d802e000c5738a4f15de258c50987fb054e2bc20a5caf105a2126c18c413995d62b945788a9715c50446140831880f3022c0fc4017802e01e42bd8577094e0444526880b124e234a041c5c1041101e6575801715e206dc576892f0222223c2a7876d04ca052c2d78ae300f22b9c526880b0936252c3ec89290d8e24740418311081e119c09c858d02ba17744f8828e82972bb457784e111dd04de577896304450446578849b15e22b9457186c715d5005e578849b0006005c13a807915ce2bac0db832915c5020e0db8410802f2bc45718e5d00f22b9c67e814d19ce126c0a58aed0ace39fc7258d7915d606dc48e841102a229742338ed10802319c14b811112020fc45818a43019e214c63e852d12c63b0469b835f060e065c38a83390216273c3f8864b1cc203c409b82f5002e030407b8ee11dc614641e383c5129a020a0a8c49515d905365788ae3152e2baa0a5cae515d62bc454b8ae2828b04dc730407995e2126c03c41398f9222f2064c14b15d901e65788079036e2baa03cc139028a05445758aed111e24bc578876d0c46293c2a7894b019205344b9897112de01e44f8808f0552054a0a6caed111e24bc0a64153957a0d620a8cae315e21b1c575414595e205120a6c76d0c46293c001802913560d5440d839482970dec1b58a3a828b126c57180030272293c576814505be224c2ad8953069a1f640a68971029505363118400828b2bb449e8ae302722bac54b849b043a06dc0fa800315da1db431180a915de05343b88145146600a43ba89ab053e0d54152881b158a040c1c1414d829a2b8c5758a9702721db43118a4f15da153c3ec81510fb205345718aeb152e087424d81390eda188c5278aed0a9e054c4b98a0513e229b404782a908b20dac3ed88e70116155c3418ac082a704e4311840082a305442538a0513e213c42b6850b011e169c26b81e510be29ec53b895108f1054609c86230801053609c8623149e10820a5c4cf0dc905163b686231466023a09fc76d0bba19343f78238827724bc2bb841b0f2d04e65788ae515c62a5c57541379c2a0682085caef1d82042a099c003125e24fc24d8770821710c420a80f105ea030407b810b07723b4437e412b8182020446580f6817f0fdc7708ee30a0a12041e180be824b11ac1ab412194fa0ec41ac40bf8d2a02fa08fcaeb036e086c3f4411d95ca28b431188f282230a5c0a681f282173bac09c41099dd20f7207bcee9027103c677883de809f013c57140ed84822bc2025c499009500d601a8ae881cf15f4487409787a22bc2049c49b12d1005620b83bc8027025c049400f802a) (ReplayFast.packedGroup 6 0x2b8c526805300c6057c24d8003007206dc576854f0eba1f6403d804d0fb2001c031815f15da153c3ae80030626027c19a895301fe02f40b6404d95de2afc572804d066a254c05e885f003e047c233808b0296048434f896f016501365758aed0a9e1d74001858f10620994545850102ce2a442338acf003e1d5c341804d12de163203dc7d9000e009c5738aeb149a014c031815f036e2bb42a7849b0eba0bac04c8aed0a9e126c00382eb00f6027c12d87ec81331e842c7826515de217c54589d9003d014e52687fb004e2b9c575821b036e001c576854f09361d74571880f00a622545d088911126032c1ab82eb14ce262c25389530fb2096c577840f131e239423384eb0ec6022c00f812903a621843c781e112aa1112029c007004e2b8c575805315c62bb42a7802715ce001c3ae80c50aea1d2407f84ce80a72bbc0668575094e001c3a087530aea1d3c00187fb004e2b9c10d81b715da126c3ae84cf0b66014c175859112820cd455f895315ca15bc45c85d709d20f842f64053800e174c50e802715ce126c06e80070ba608fc10d81b715da153c3ae800305ba0b6c55f837d0fd62b9402985cb0ade28c445c85d70a0217b42d380bb02fa0dac04c894909d1037653387d9036e2bb42a7849b0eba103c4c787a10e4e119c341801f10c1033657387fb15d62bb424d8003101201341758941066a2afc4a9813301932b943ec8aeb043606dc576854f0eba02f406489710ba604b445c40c98eba2bb42a787d9017a2b94316880913162bac10d81b7099e02cc142808b15ee007c43080cd12e627cc2d080c8819b022c3ec8aeb021e18c40e98a8903c213fc1d040c981ba2bb2026c98b15d606dc2a7849b0eba000c2c7883104ca2a2c28081671522119c06482dd05b610dc3f5896d06fa08fc33180b302061114045804d10fa076c4aa40c98fb21e84457810e818b2bac10d89630ff62bac0db8aed0a9e1d7400187d91012027c4c58133066a254c05e816d0ba618f409688a0817b036443080eb0529027e576854f00f6262c3ae82650bb605b202cc05903a9009e003849b0c6e009c00182b30ff60b4419586eb15d6044413d81c10ab6254c3ec86f5013e001c24d802700060acc3fd8a4f12ed027e577848d08a62a6c207846b115e08f441585a48107278456d815080c70e14249402795da126c001802704ea018c44a8a6715c5018e001802704ea001c52787f702be2bac0db8aed0a9e126c3ae80630476020c10d8ae30266299c02d8265012a0b7416d837d15ca1fac54a82af0232026c577408380c608ec001802704ea001c52787f702be2bac576854f0c6e126c3ae8ae3069a04cc533858f1062099404a82dd05b60df405e8ae5010629bc1bd87371159026e4b1814c8107217410e81b708b229f40668aef04a60dbc07d804e80c71fdc576806312de1ebc409406380c6009c0038aed15c6020c04587d480c7001c5768a4f0fee057c0138aeb00c6000c0138275000e293c3fb815f15da153c31b875d03761d0c074809b15c5018e577806312de1ebc40940638eba2bb42a78063015a262c57180830266022c2c78a8b0936000c13a8ae314ce0b741a681b715da222435285c100aa22343598491110e054a041c98b000609d414680b3094e0312031c26502662b8a013c007149e1fdc0af8aeb15da018c01380070eba2bb42a787f702e61f645758ae30c6e293c24d80030106093c49980bd15ca217c4a9855b157e2bbc4b18a7d0976124c0b2859706d6265c1384083804e001c3ae8aed0a9e1fdc0b9809f15de020c4b787af1025020e3ae8aed0a9e05cc5758ae3043a02b4527800301060a040648941024a08fc2fd837d02b62972092c00304f60a044c58aeb036e1d7411a80b3047a022c3e6888d0fd62b04331887d02060492064c00313161d74576854f02e62b8c527858f10622a2c280816708ce007c41687568107262c3ae8aed0a9e05cc57581b715c6087405687d9149e126c001808312820cd44a986f510be007c1b084670aa60d64064408393161d74576854f02e602b43ec8ae3149e126c001858f10622a2c28081671522119c567801f08d6217c3ab80b312a61a0c04588cf09ba17d43538a7714f6020c4ab415f8af215d42538ad880c71f6431b8a4f0936000c44a88910ab6254c42f850b1316018a092c45d0889032622e85fc813f2bb4527800712c60244189849302d9009e3ec87f715d606dc5768a4f0936000c0b88aef013e2d0c013889507e60492013caed127a000c04f827b16860a040b88aef000e1d74576854f0fee05cc527849b106214040138aed0fee25bc3d78812804f009c12780bd15ca2c4454083f305ba0322013caed000e163c04f817115de1d742a787f702e62bac0db8ae3043a02b431b8a4f0936262c54580270e861de45688617046a02cc186828501161bc456081e503ce1a0c32b815e804f2bb4003858f0eba153c3fb817302e22bbc4c58a8b013e2bac0db8ae3043a18dc527849b0eaa058c4b888af01660c3401341638fee2bac527800702f626c20afc1630ad5027e0b88aef0fb21fdc57581b715da293c24d809f112a1e84092409f82e22bbc003875d15da153c3fb81730fb218dc527849b0006027c11d824f126602f4572850110be2a044a987a10dbe0b7416d80c8813f05c457780070eba2bb42a787f702e6))) (q (ReplayFast.packedGroup 6 0x1c22011c0070002053c24c8ae300462bb405a870880472bb4574854f000e12640008ae50086000c13f8ae3149a053c38481ab002a08840db855d040601c400f82170072051c3ec801900460bac36f8abf12a62bbc42f880f0189008e0038499000609fc52687d900460d9c58d81370f4227ec42f402395ca06dc003849915da153c00180b914c60d1c23083588033001c24c800304fe29343ec8ba1112a224c3d0885f1416014426740158fb209940c380bc80032bac574801500022b943b68ae70c462bb45718133000e12640018277069a032c0548aef00320d9c527854f043a06dc011815702aa0df42078ac913ee0d243ef808f13ea00b41b5813f09b605dc1c88006805b2b9401d876d0a9e028428b8265006a04ec2eb891b111201e411a4023800e0d9c576800304ee032c29c83270066094c13281610b5900660038ae50eda2b9c3118aed026612640018277069a032c0548aef06ce153c18084d3008214e414e8033005e176410f81c115d6000c003836704ee126429c8253069a2b9c3118133043a1c2407d804f0b5a169c3a084f70555000600a8ae315ce2ba45758aed000e12640018277069a032c02581430266153c0db834b0d8e164c10b86d3040600042be82650b1e0064577836708be1acc0d78033057e00fc1e080e3048a1762000caed000e12640a181b7042e0d2c0018277069a032c01e83ed02660bc426982dd05b62c6c2a283fd000200fc57a85268033293c576854f0135005600a8aed15ce001c24c800304fe006444a87a115d62bb444988950fb2293c003849915c606dc1c8802315da22545d08ae915ca1db42a7800714fa01140978357014600b2011caef081e11ac09c865880332bac0038ae309322b9c00a801915de0d9c0db8aed15d22b94001827f0fb2293c01182dd05b61f9c384853900661cac026845906b21f6c233846b0fda1aba026c1cd15d100b6235801d1619008e001800704fe2ba4572876d15da2b8c3ec854f05d61e84564840f005a236c1bd808b0186013200ccae915da153c53e88bf023a23dc3cd401595d6001c24c8ae3000609fc57686c7016a397401c8e7f036e050c2c9820315ce02b4574821707da00544c48ae8802b2bbc1b385330d6614e400a8169039a116424887070711005667480070286126457181b7042e000c1f6827f15de14cc2c9820306ce1acc1fd8ed115da14e41298ec118fa319c14b8d3704d607cc3f28cfb0ace392c1918ae91a9e00540118197019e0e9438a83070672273c325805308b22b2453d8a77092202fc57d809d0212091c03b8115145e0e2406080fd01aa0df477280190dfa27043f885290289014e001800715da0d9c0a1827f093214e40e68ae880a306dc5268003000e09fc24c814f15d2115c17587d90ba6153c3ae858f04ca176c577840f131e23942338763020a007c4d98238809b2ba457285dd0eda001c09884db141a27d43b4404795da11a41ac85d480871dcc3ae81f68083001c1268002807724bc053401d87b21c2200acd4f1a6e31f410381f30dd233a45728cfb15ce2ba44ef85150039002e48b800a800f2ba400a8007007618f431f8857155215f43e0403b95d62bc424d8007002a2aa4526880b016a020c5764015802a2bc201ac0a1124214aa016c9210c89009e3ae8aed0a9e29343ec804115d6000c01685d30d6e0dac01381bd099500b63ec8a4d15d600ec0dc86b9131e103c2678467005a00d201dca4d15d6009c11e84cf0075009e15780030f9a009a020c0d904ca24fc18c87fb10ca03ac077860280771f645758aed0a9e1d7400182af157e1dbc4a9890710be007c1b0834115921f341758a6e806b000c55f840f06d2156a013c00314be2afc4468ac90085005600380030936009c573801506560b4415981110dd6156c3fd827b0382254c52687d910be1bd402e801f15ce126c575821b0076046c57783b715ca035c089401595da009c573849b000e000c57581b70436014c00a88950ab6254c571834d149a1f6442f805d003e15541a083730fd60e7a00ac053004e2b9c575821b036e001c576854f09361d740018ae300820a0413d8a4d02be013431f82c3006a2bbc02382dd061a0df455f87eb111a045c008810d15ca07ec08184f105c61f1c2d885ed00ba007c51a80db00a2015c0c080150aa6019c20180e500d10136003805300060104526815f0fb22b8c575802715da2b9c026800700c62bac10d81b70a9e1d744b18a7d062626c407f85970166261404580de809b2bbc0238abf0d5e2b92023c0031686126c1f98a5d1622119c00f404195c6014c5758aed0a9e009c573849b000e1d740018a4d02be0134020813300b2299a020c007009a18fc11d8053004e2b9c5758ae3149a057c24d80030072086c0db8aed0a9e1d74161803515de016c16e82db06fa2afc3f5888d022e00440868ae503f6040c03a84f105c61f1c2f6833500ba007c51a8051069e015c02385530082019a02cc265012a00d4572805915dd016e3ec800315261e84162403595da153c003875d12c629f44d884930b2e00d44cb8a78809b001c029802715ce2bac5718a4d02be126c0018039043606dc576854f0eba018c02687710266299c02d82290662163c418826505ba0b6c28087eb04e607ec08b8193031601ac2028afb08c2077c0a48a44809b001c0138ae715d6) (q (ReplayFast.packedGroup 6 0x28cc00384ad0022002473f83e315da392c00984951d822b8c63e806d1352266c00181dd0a32380411286130c2a214c183800505be11bc03e8ed10c8e34dc07883cd05ea277c095400580562b9c5728a33000e00345788aeb002200241f18ae31352339c1368a5519f631f40db821d162a2bb424a806d0a3207746a78003010e004c7608e7f000a003c0158aeb00220024572800d15ce28cc0038af107c606dc3fb8ae515da12545788ac5003a0952007c7f71c022b94519800715da0dac24a8e4b095a2bc45278e5d0c46161c1ca86ed158a086400780c7084a141c3cd84a7171a24ec49a884109ea20fc2cf84d703c21b441248478800b2b9c5728a33000e2bb45758ae3069a0dac57883bf01161a9402a801715d608745728aed092a28cc0db8a91081e01940e7837d046e0184002801d1081005e3ec88ec801f07bc005861319ce266c112861510a60c1c5788d4f15d60d642338ed10c8e03c417a80c101ee273c19c871501020a6c4ef400995ce2b94519800715e206dc527862314ea007c40c8aef1222249c48c891f12e6274c576800f06d62db456483bf0d7e0c3c04585570d4a002402e84f502d500465758af1036e0034572828b069600441f1816f15da12541b386b315c60c042c981af0e45004e5768963071a1972008caeb001a2bc41a5828b00562b9c5728a33000e06dc4008011001a0a2c578832f09462b8a008caed001e223c24a85d1125611645b68ac5012e1afc35982dd05b60c3c3f38ae3067e164c0d7821d04c22aa44af8581031e081406984a7103a1a2a006caf1001a06dc575400d8fee00ac5728ce704da295467d81ef15d6004c57685671c9639745738a571c2a002c311858718fa266c11283090852214c00c894b1cfe003400c894b12a225244a98ae515d600ac5738ae3043a2c54578801315da1f6452b86230666009c2ad831b045a0b7c0398aef06de008c519800710660dac26b88e70d121a140458657020200c2006ce01050628cc02f85d10e2a0ce4185800d045a1004211810b12e21fc473088a50efa006c6bc89950ea613941428728801b004c5768ae5092a00ac5738af1158a28cc042894b12a2254c571821d162a1f6452b8623001a2bb424a8ae7158a2b8c541840f003a0b7416d85e904721c7c3f389b713b6144423e8708801b005c16f855513460fcc4c7846b07b60d5c2c984f5015602bc2cf8863001a040c0e580111301005e576836b092a00ac5738ac512a225244a98ae3043a1f6452b801711ce0b7416d808b0fce2b044bc80310e1221c428381070456195a011cae715ca188c52b8aed15220d6451980070802141c4d685e880332bac5728af100262bb43ec802b15ce295c42f850b05fe12545628019003b2bb4548840f06b20b7c283401986a60b7c1ab898f0bf6056a009caf10fee00ac5738a5715ca188c575802d15c62bac10e82d1072214f40098aef0876007400c8022805b0edc5968400804f254c4a5870a802f2b241a88424802b17d401b401380562b9c52d8ae50eb6187c57581b7093e0cbc00b82d305a22bbc2f1892500260a4c3ec83f309162b8c32f806f004e24b2009cae50bc600ac573861f0eb60fac009866701220b4452d849f11fe1e8c3fa89530cfe00542bf841c80332c1400c40279522190a011c15502ae127c167806f0cb500560098014803f2004376400f9466001c007401b9a9e2bac67d8ae519ce000c4cd83d4801f003c576401980562b9c52d87d9129604d40db8499016e285c2fd885704ae238c40680f301ea2b8c10e87c30e120e640d3815701c1005e57881b70a81005642b818f0839003e4958a48801328cc2e88a4f0e65001e27d8ae48007034467d8ae715ca339c2c3899b0ec90006003849f15e22bac0db80030002274400340038002000c004809315c500265758007001e0f6400a800915de2b8c5798708802b2b940038143036e00240738ae9002e1dcc3ae81f0801f001c00c8a4d002a2bbc516800f00022ba4001827d0eda06dc582800912961f644b188e1101601742d1890d0b1a01fc11c854902460564093889f14c2136a00cc00f00022ba40018007002a09f40db8b0500122bbc003896311c2188c57f85410cbe0ad200acae5001f06dc00480e715de2ba40078ae70086005a007c80b12c6001c5268001160a252c3ec81350a820564235885680130004003801b000500065788aeb15c60004003849915da06dc0078009000e000c24c81470512289c266400995ca0024388400f800e00040a78ae3036e1264384800304fe003c57480230eda1f64576854f149a00644a082eb0dbe22544a9801515de0f9c1b382b90a7214cc00f80330d36011c3ee880f019222ac34f87ec8033001c24c8ae3004606dc3828001029e1c240078ae90eda2bb42a78095003222541ab825b0d3e2bbc1b38ac880332ba4576854f012a000c003827f0eda00040a7849900322ba43b68aed0a9e29f4058812e80332bbc1b382b90a72007c01985d9066e1f743ed898b003229343ec800709ee02ec3c784d713f6219200cc36b0b1a27d42d0401595d21db42a78045025e03e44c5400f800e00040a7849915c600b457480230eda2bb40038001029e126457187090a9e000c13f81ab028e08840db855d02d2003c1be8a930c9e0bac04a8a4d00e2007c00a8019004e04da016caed016a) (ReplayFast.packedGroup 4 0x2ba4000800309362bc2001caeb00062bc400282db05ba08044228ae2800b2bac002800715e2000c375820115c60d3455c821d14ce04f4004400795d600ac0058aed000e2b8c5738aa91002293c578800303c621ec046400b95d62bc40db8007000a0f8c554802b15ce18dc001820111be2bbc1058453115e272c145814306ce06bc3d181fb00920082004c00f0369001e5758af100061b1c571400595d6000c578800505b60b7442e8201001900163fb802b15ce001457880030402001c5758ae31572078c0048aef15ce2bac31b8a5714ba2a44233858d12e617d43ec80110c6e295c031819d0e92002c2b64011959205740088014800f2bc40018201000e003457540118e5a17ba006cab915c5001e00281eb03d2000c0a1800715da1fdc0158ae70c6e2bc452b8aeb0ed60dac57186c51522119c3ec85d108d600344a983f30f42003c57380251592031c394400f953e0224052400d88d22c3c1ab400b8a1620a4134400982861fdc52b8976800f2bc40018201000e2b8c55c8aea800f2bc43fb802b15ce00140018143027a05045758a5712ee2bbc46480ec800b2bac57880030d8e2b8a001c00300562b9c0148ae480073974006802b19f62b94673826d14aa002c573858715d6353c0f78af1036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800080a000004000006000000000000000084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800080a000004000006000000000000000084000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800080a000004000006000000000000000084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 157, 158, 182, 205, 207, 215, 231, 235, 242] 0x408800080a000004000006000000000000000084000000810000004000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

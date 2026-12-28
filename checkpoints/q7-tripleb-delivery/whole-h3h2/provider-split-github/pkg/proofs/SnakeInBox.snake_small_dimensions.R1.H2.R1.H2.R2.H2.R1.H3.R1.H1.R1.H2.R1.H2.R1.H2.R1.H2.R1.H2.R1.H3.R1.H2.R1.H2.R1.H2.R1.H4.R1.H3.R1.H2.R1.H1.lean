import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x10ea1b)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe25bd24e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfcdf23e2)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6565234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x132834)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12e8ac)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb255d2b8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xffdf825e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf25dd256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd95ab248)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1298a2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10d1ef)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x122894)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043f841) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5b036)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf05d9256)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x124898)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10960b414)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023f460881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106605262)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x130830)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da394718a5)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf45e1258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe37a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc758730c)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11b806)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b826)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd65a5348)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x10216d) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619430))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc5588f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1005f925e)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xda1ac32863)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da39452865)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf95eb25a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102175) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x112a23)) (.fork (leaf 0x1422744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x109e0c416)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb5563234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x85)) (.fork (leaf 0x17e2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x107607262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x101dfc260)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ce12266)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436831) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45282d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1922a444809) (leaf 0x126645488))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1b235c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10f1fb)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1ac1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x13583a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1328b4)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xfadee25c)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb2d5e2ba)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105603262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xffdf83ee)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12c828)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264)) (leaf 0x10f1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12681c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239452865)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe95cb252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd0d9a244)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec568ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x120810)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x116a2b)) (.fork (leaf 0x2022043e841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf0dda256)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb4d62234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba16c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x106e06262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x104169) (leaf 0x1308b0)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2b45588d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x129822)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122814)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x1101a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019812) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b8a6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124818)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10960b264)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 9, 57, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c4578ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde13c1780f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e42c839) (leaf 0x138840))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f478881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0)) (leaf 0x1de37c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xea1cc32863)) (.fork (leaf 0x1131ab) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x133836)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca31452865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12e82c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea5cd252)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4778e9)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202384688a1)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf1ddc256)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd8daa248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc658523e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a86d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb5d64234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7)) (.fork (leaf 0x1be2844f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10760740c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3345686d)) (.fork (leaf 0x14224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15226444809) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf5de4258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10ce12422)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb261e1897082bb37440ae8dd2858f27340ee42bb9a560bb469642b982861d6c40642b591fa28e448142b3861a279c18442b199fe344a0adcd6702b635a2152cdf305490abe1448308855b0d4420742ab93d21052153c6b912d1036606c8dfc854b03646fd4297852e25b2151c70d0a3a1542076c0ed12c50a7607480e50c0d035e06b89628537146426a40ed81da039c303429990be0c2a14bc2bb13aa0af214acda10752368a0afc7a714821e9206ccdf702be37e206bc0d701b2181a149c6870d0a04ba148c56d143615ba142c9eb061505ae0b5896485071c544b3427f819a03940a1427b8f9a1f3c4bf42718a9e286c2a6426f92c6181c3d480e9049909a63b089111125040e081896c84c70e6c4ec839c84bf057c22c4259828609343b487c680cb0194276896c84af259407a83f302c109564b489290d5d094e07a839484a30bac173813e82cb05944b2424f8d8e09363e887cb0285092e24f87d10f5509261a28418848b20c4122424785260a54093410382062024122c835028509063ee87e1025d08f62078291051e049a081c96d100a040c404423b84fe09ec09341b184b606c211bce191c5106b60d68c70846b06b46374233835a31b2118c1ad18d508be0d68c6882b305645bf422b82b22df2114c15916f508960ac8b78844705645bb418983122dc2110c18916dd087e0c48b6c843b06245b5421783122da20c5c18b16a5084e0c58b508417062c5a7420383162d32100c18b169507ee0058b4283eb069457841f3834a2bba0e9c1a515d907360d28aea8393061c567418d831a2afa0e3c18d1579063e0c78ab0834f063c55741819542069c0c08a928383069c54741b992c21dc20dbc9610b8901064af8040836b2454274869a83630c6418541af8516049a0d6cc650002319a0b0c16112c906ae5638ac9032313ac4b340778a0201dc4b4418b968e054c5a4418996ca2d9c07bc96501ee25ba0c2cb55136e2d5a0bfcb81170605ee095896482b32dcc0ac8b7482db2cd459989b1161502e605c8b1e8017002c5978b1f02f2002c0c981a5165e05b45708af11606002c0d28187165e05b45988b1716322c2c57f8aef03562b7a0bccaf5135e2bda0b6cb1f15ae268456c400b835a05ec0d28af303262b940c88ad5031a2b140c5817902fe06140c4816d0016389c7128a548017002c531416d82da29c20c4c18914f506160c28a8882ff05fc54c417982f22aa20c5c18b156d05ee0d28193030e06340c78b0716122bdc5788ae115c62b645688abf156206bc0c0817b15222a4c5468a81012a29fa0d7caa10ace2a720d6c1a50326061c58d8b1d161606a45818af115c606ae5678ac713362b220d4cb0b15ea26a457b41a7834e29f40a38a7e834f05ec54041a595ce055c5744193830e06445694187832606940c3818102f62a8c5528a9d15222a4c5468a81011229fa0d2c18f1565064e0c68ac0832306440c7818b156906460c68ac2831f2aac0018aac831b2ae40a88aba831705e40c38aa682f305fc0bc8a9682ff06140bf8a86830b06240c28a78831306240c58e251c46294a0c5c00b14c106260b68a6e830f05e40c08a9482f305fc0bc8a8482ff06140bf8a76830b06140c38e231c4229420c3c00b14bd06160b68a6c830305e40bd8a8282f305fc0bc8a7482ff05fc0c08e211c3e293a0c0c00b14b905fe0b68a6a82f705e4539817b02fe387470d8a4a82ff002c52c417b82da299a0bcc17902f6387c70e8a4c82f7002c52d417994d205b64af8a648017256c52b40098012280c005416380122804005415f801227fc005415d801227f4005415b801227c400540078012274c0054005800a263c0034159800a26340034157800a262c0034003800a262400340018002261c00141538002261400141518002260c001414780022604001414392c225744bd413f92be256c4bc412f92ba25844bb412792b6257c4ba41218016255c004411f929a002a08ec9490015045e499800a8217233c00541098f12001a083c785000d04163c1800682071e0400341018efe001a07fc77d000d03f63a3800281f71d1400140f98bbe001a076c5dd000d03a62ed800681cf176400340e58bae001a071c5d5000d037e2e9800681bb174400340d98b9e001a06bc5cd000d03562cf800281a7166c00140d18b32000a067c513000d033628880068197143c00340c98a1a001a063c50b000d031628380068187141400340c18a06001a05fc4c9000d02f626380068177131400340b78986001a059c4c1000d02c625f8006815f12f400340ad8976001a055c48d000502a62448002812b121c0014089890a000a043c00709060012042c00709020012041c00708fe0012040c00708fa001203fc00708f6001203ec00708f2001203dc00308ea000203cc00308e20002037c00308de0002031c00308da0002030c4630011016e22f800880af1154004405588a60022029c451001101462018008809f0924002404d844a0002025c223000101261108008808f04240024045820e001201fc0ff000900e606c800080530354000402780fa0012012c0570001008e029800080430114002401f8052000200ec0250001006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5fc111821716b22cdc100417f82fe2e121ddcb21074f2be458641a7951a069a11bca8b034d07d611b81f5074e383a0fac1f51c2d08de11b83bb074e38321ddc1f51c2905760ae8dcf077637120aec15d1bb10f9e1f38dcd0776370a1f3c15d1bad0e3e1c78dcb077637021c7c15d1ba908d611a83c11ac908d60ad8d70846708cc1e08d628467056c6b7423184620f046af423182b635aa114c22904620e9464a423187b6328a114c3c9196108961128229074a324a114c3db194108961e48cae843f087c11283a5192108961ed8c9e843f0f24656421d843a087c1d28c8e843f0f6c64e421d879232aa0d6c1ad043a100c62a421d800e318a101c2350406100c6294203800e31820e6c233039a100c62841cd800e317a0e3c231038e100c62741c7800e31720e0c1c10452023c5ae821e838305fc5c441ab8356089410e820316b506ae0bf8b86834f07341c781ab038e069c0e083e6891b16dc4b3435786ae25ba245cdc707d23722244c8730b5a19dc22c423d92e610fc11e40db82a6049407780da890f046c0d2448582a2136c26a448390d20c3a240c1530692038406d42d182a60b4223fc15100e60162091c15100be09e402c40fd82a6048c07880da81f703f407d41fb83f625c223ec2dd13b20b7a23dc2e1133e0b6a23cc5511422155a23bc1dd138a078220bc41712e5105620a8972881f103c4b94475882e25ca1cac39512dd11ce359896888e31a544b3446f8d26259a236c6b512d111ae3088962856f0adc4b6446580021d320b1c16308c911a60ab851688cf201c4b641b781ee06da113c001044d118e404896c88c3000c265445f82a6036a15fc2bf12d90af615e896c88bb054402c402b828e00aa0b3c16712c90e5e1cb896e873f0e7c4b7439d873a25ba1cdc39b12dd05560aa8962829f053c4b1414b8296258a1e5c3cb12e10f161e28970878f0f1c4b8445982a6168a0ddc1bb12d10f361e6897088af181c4b144558c1e258a229c60912c511460b1894a889f23f44b94437920225ca208c8f912e50ebe3488966875723fc4b9420b91f625ca0e9c41112e5063e0a884d480130024233417987560ebc4be4035806a12944b1408f8416023c59e8b330b062cd2047c43703a62c7c0bc81d3163e10dc047818f16222be40e6838f0356071c0d383e703822a2c4c98a8c82f32c2c5878179031d023e57a808f15ed0c1e69583071a5905360a68962888b028404e812685471284151434f869e049a221c00908cd10f61e5897087cf0f9c54f41d383a62c9a1dcc3b91bd910ee1dc8dea886f074c59441ab83562b2a1c7c38f15b510b64b48075042a06ca215c96d0ec22164402442592ce139c20fc9670d821a52209cc0d0d8a303a206cd2b106e34b2205c4a30f59101e002813e8807312c0d48c488803306c60e8c0d181e30044e88bf887ff336c3e98cdc87ef1abc4b443f58612269c18843e987ea25ba1e1c0f507390e161f981fa85fb0e744ec839a85d3139c42c82e5849a0e140a1416982d2259212ac273061d083618789db061107ee1e589dd078507ce22581b2839325a427f82548353083439c8968834b07ac0ee419383460684093418b89fe15b20c4c2fd106e25b2026c147091d00764b883cb078e0074026418792ce1a645128694830b259c48981598b5a1a42026c039009a049a05cc2e905ca25f2005c18507d205640c4818d16c6062c0f981c90016061c0c981a516862ccc5a28af5035202e457b8b350a5a2b2205ccacf15c602e457b8b350ab62b6205ccaf115be2bbc5828b1701722caa0e4c1c915fe07ec0b68b1283e707ec0b681f3162e2cb40058b4487d305fc5c6418597422e7c1f48b8f030a2e421f4c18d16be0884115821382fe2e2a0c6c21307d2074c596818d03e62c621f4cb4103a62c9c58f8b3f166a26cc59941d3831a2c5458981a9031f060457d418d83020724580418183a60fa41fb818d031e0f9c0c043f783562b321f4c38f15b90f9e54d84b71539001e62b800718b10f6e64b800519310f266528791194d0f066ad88691ab90eee6df88b91b790ee66f483451bcd0e9e70481631c1507d670880091c2507ce0e48b0503ea0e3c0c98ae0839307cc1d381ab03910e9e1c78ade874b322c4b78243191106ce0d989688733259c48985b50d210e4e075816f02d10e464b28173006e05921c7cad700ee2b621c6ccd519d233ac66d8cdd199e278c663438b92e6244c3358900870b1d6c3d74383868a235c20b43818d821afc12640ff8f921f0c07f84ab02850de64b385b512ce244c38b869686eb138c34d43738d2e259a1b7c5b50d2d0dae28c851b025d0da64b389150d250d9e6d083ad1b4502fe4b380bf0286038c074869286c30a1c364827a86b7200c4b643598d1e259a143c6cd0da209320d7c287035d06f60de89688697104c4b94345923a259a1a0c57101860cf62be8142866f03cc0d9432d86be0d74093432787a60f744be40c38ae2030c2b64325900a25b2191c849109e050a190c39f13760e62189cdef089a37c2183c83f1076050a07dc7b101f61eaa181c9b902cd0bfe12687a885f32efc5ea42f789e61ad2179ca0b0aed0bc64b8835107e20b22177c80d12d90bb64b8835105b30fcc16442d792ca05ac4dd8164853b0fcc4b840d792d2258c06b829d0d6d0b462d585a2859725c41e189f5078d)) (q (ReplayFast.packedGroup 6 0x81c2dc40c5818a03342b742c385860b04190459f9a4613c469b859e8183031c060856e83072ee40c18bba8beb259c36084e7035510a621481628be7342c17bcd1f1a6506ae4b3846f144211c20c0c969049a0e0417b416d830205b40d545f192ce000c0a18715019117260f585c912cd17be11b8035034d17b665d8cce8bcf2ee432d8bba8bcb259c35f85af0e2a0dca2f1cda1115a368a2eccbb902ee2eea17dcd2b05f634b22d2cd831b290eee5f18bea8647138428841c99a560c8c69640dd88da03741fb40cb85de032c192410392d2173c04c892912e20724081896683930c3c43482d3059e07242e884ff12ce03dc23686c10b4a0fa41ca4103863a25b448a85d9020509861338261024d0e9e0ca8197024d0bf60ff81de80a725bc17e8053072906de43f83ae824321943e884ab0f8503564b8896912520fa42b0826b04da064c1d5844f023e25c41f4807f039203540db83a70776250c465893f0242231a2f0c49f117e164a2efc5a9025d17760f5810f03bd176e25581c90f8e03dc3b783948bb317444b445c592ce1afc2e245d798e61d9463a43a39a9e0ca46a843a187460e82081c31d0652040a2eac7611139174e0f781e912f9174649484ff0392037423645cf92e6173c4b981a3034225c4289896f0b1e25922e7c40f087e25ba276c4ed097613c42cfcd470a0208cc2cf45c18d7a17022e6c14305ca1d6c2e5ca090f5917262da89628b8f138409745c592ce07c40f583730b5e258a22cc459025d170e073837287fb08441fe80088b831b0c4bf45bf9a4634da216c97104ca10b22dec20f0b7304a40ed45b787e20f3201ec03d0a5d169612681430ed21f222d1c31d061516863ae87aa8167114c05984548b3f14146bd859b1b0e16766cc8da88313062409f459b87ce0f0406c84bd04260a9411043a1874225f22ccc6c10285055624681548b2f0c3c4ef830a8b2b2fac60045938f5228ec3d5459189c2063a2c7c97107e615822c6c6c108d9162e36084f708d9162626e818e8b0f026418e830e83c3076c4e081e085731d8405bc7a7016e1eba081c96d0206091427382b88b0b12742be85548ad715ec27a85728ad325b43b0891b064910b621689708acf128445b87a68acb215c250856389d21c542a7456192e204a4164455f83d207f40ef442d82520fec164419f92d2112c07a842c81930ebc0648372812f024c04b8126833b067c0ce85128abb16cc456889085b3044c16c455b892e01322a5c07700ea15b2232c7530ece11922a1c2ed12c915062f585e9025d14f624c804c8a6f03c422f453589ca15ec2a94533913622643ae85b30285041644c81051125145e1c0824d09df16cc23744858132145a1a7c19501b50c0e2778484837b25a40dd89a3037905964b2830302c90d361a6834e8a5f00b404b81110055089e11682268a5b05bc0b982508a4b03bc22f414b829626fc0a6451982de05cc09f4517840e07ac08781e486430c844b745158a4e063a194c32910b225b2289c26b04da049a288c87110e604ba287c66b12cd1436438876d08c912ee69b8d390576347c6808d0a897325bc1d18435073d12d66c08d92846335dc6a98230896734bc6a044af9a0e3482256cd071a3512a66708cf6879332dc665422f845e0f22252cc131851126e6098c2e891f085c5fe445b97ce2ff2201cbe7180505fe0bf8bd480bf017c5d743db972a2eba1d2c05f175108765ca8ba8838f071c25d8d30838f001c25c8d1c800f001c25a8d08800f001c2598cf8800f001c2018ce2800f001c1ed8ccc800f0e940e3821d000e31ea1d2c3a51971071e22d81c7095e310222dc3e5095a30aa1f2c22309523052111c217094a2ffa10bc21709362fa210bc17f091e2f5a0bfc09104462f02048c05f042e2eaa02fc20102fe2e5a02cc1510122017c0cb805885371fb426e81510cf213ec14d43bb925a17221dcc9450ee50e9e4a285c68457116c1f241f988b607e20c0c181045506ae0c08b2303560eec59d4201830208041d38b2482bb05741dc44bf82ba12fa1f3c3e7097d142e6cf8dae8a1336746d745079b3e36b2282cd9d1b59140e6be8d8c8a0335f46c544f19a9608d2276cd291a7913ae6938d3c89b734a469d44d99a4e34ea26bccff1a29135666b8cec89a7336467644d199b233ba267c229198506b661a81ac899b30dc0d644cb9816307a264cc09183d131e6058c20898b2f745f9400b80162f32261c00b179508ae5918200830308ac0c08afc84572be458841f59c0207d2110cdff03e9084e6ff8e04811f023c5d941c1811e2ec2005c08f00162eda0c6c1c11731023e261821304560884047818d16c1130e0e08b9c898307045cd41f59c0607d206ccdf501b10ee66f283b8897f378c1dc443b9bc210ea25ecddf087505766dd815c87cf36e40ae43c19b6e0f9a1c7cdb5071d08d66ac82348467355c119415b9aaa056c1e08d6082b7056c6b644bb9a3212e668284b599ea12ce66f840399920f6e1d28cb48453321411442259902089210fcc7d043d0f2663c821c874b001c1e483db18ee0e9464643db87b6326a1e4c3c9195106b662381ac8407311410141cd98860732117cc3f038d001e257822f000e30f42018c4c800f001c62d44af984e12b660884a997f612965f2849b97a6123e5de8223974e085e0bf8b9284032ce40d5417f8776) (ReplayFast.packedGroup 6 0xe341948230871f08dc1c7415b8652056a260c369098108be2eb822e843f175c10f42258bae0892267c5d7099d06361b4818c80bf069c1b4805e811f0da40474007834e175c1b480071a35123e1b481a7091d088e1b481a704450e960d3836907490f960d3836907ca30a20bfc369034e05fa048c369034e0242100c369034e08020b6c369034e05b210bc369034e085c60143e7846e0f9a0aec23702b912fe11b84be878308dc1e04503871a140a280c38d0a0108ce1948232846b0ca46a682348b3f0e346bc458d871a35ea2c5c5210a4604ba224c85d08a1086622483ef06760864004458581e6117a2c1c0f5037504ce4b6812f0a8a1d541924131826204cc093456f88022f845f5456d8da61b3c0a1454992ce199c2a3c6c1030d090e121896e88c7119c51d84628a8b1f943f3812e89df0fcc078816089db25cc33f89290821095618e8254852f25b418e8296898b2cd42c18b3289872bd428f8af6897325b468182bb0be5122e094820703c5121e6d58d911b2911ee38a845288db36841898da28863069c1b4817f1749106e1ef811b078b0f144fc83c687d3259410383d381ea05a21e8c0d9097a0a940fa43b990d2120c18880930a250ec63c6878f025d0e8e336896686471b042798472863f0edc4b7430d84b60c7c142c28506190706382896680170da426181c117460e84191800a8383070400543a18bb22e3a1c6c9711ae60d5c6ba436996aa12345ab4237891625c20d3c1a7094608da194cd5110be353a0face0703e90c8e0c6808e8117022c10785dc83e307c42e483ae864302642d14313915a22ac0a142e784720b9c23d43018eae224a057c58b12d1025605780bb0add022604a80890ad902b62b980ad0ad90b360c884e905790a9e2be849d0b0a283c2a8429192d213cc2c642718afe16044bf425f94220bba0dcc19109d20a5a0d5c0fb141e04020bcc14309560d020aac57b09e615ca0a6c96700fe020c2d9853301f20dca090c3f3079d047e3d687af094622e40a641038e2a1284138410192ce1afc27740fb92ce1afc2d9837281cb1ea408087a6818b1c6c38a81df021e258a032c3af01ca11c201fc4ff0521008e4b88023007e02642dc8964807f173c01f891312cd00fe2ff80230b9e00fc4b7897104b6047c032812912c901964b88099090e258c24f87d103ba10f40f888bf0f5215141cc403f92e200fc0948964807f25c42ff825b12d20264011848712c6077401f896f004602640ee896912e2121c4b185ff0b9e01944b8825b023e17144b881f1084a0934199832b03d207bc21e88bf0b26126407d83a107a2174c21a80c480cb040c1808333065617144b8843d117e01944b281f104b61724064814301aa1d7408284991122144445581510a2603c41cd82cd07390476218811c807f17140f880990b0e0c3c4b68329084a00fa032c96d12ce07a40f783a107a2174c05c8435084e0a5c12f80650d8a06aa08fc3f312c9047620d841881f7259c0f885c907320c8c134402392e2026401189cd032a065c289830b01f604a44b240fb816a077a011c5cf0046244c4b3405783d6046c0ef405392e2046c1ec83c48053099419883f4804725bc01489710bfe096c029849f0fa2048401489710bfe014c13287d10b9e21a425587c30f8e0fa402b8155048625c41f4825b093e1f44001808104da09ac0c988bf0bc21ea407d896d0372008c1dc844d12860eac08f811d127d055621e812912c904862c3896d116e164a029c96f12e2014c0948964818b259c1bc837b0d8a097c16084b880a725c42ff802900a6026418780c50bca25a2062c103066a21a44b883cb117e259c4b485b50242055c04286c109e603142f8846d054e113407b80468243096c12681430eba12843d5410387e6259206ac24d0b42050a023c395073a08e4023813e818b259c4b480c50d8213cc25b82a701ee059a029c9710bfe00a44b3825b12d20c74194896d0bea00fc2d786bf0e2a0dca01fc24d0b9900a6029896480470e541cf8029007e144c128802280af21a416985da80ab33ec6888d2309d9014e04c8103061e0ccc195886912c607ac4b8811b03be17fc13281fd01aa01543e884ab12de1f1c1f9824307960f741e9897d086a014c190802900ae008c289405592de035468b896303d602644b8811b03be07f42ec8103061e0cd458f8333065630e45c885ff04b60e8c135826d17c2259c0c98ddb04ca0ffc6598cc70b9e0c4c2458db30bde2bd46b98d3f19e630941f983cb07b20f741e98d7f12fa22e421a81210576175c05c805512d2104c5fb8bd10bc616cc6c88b57031a130c0b6808f098a0f6c5e384c917862f6c0d68bd917de133c5f58c0509aa300460d8c17186230b410181cd044a087c65f8cbb071a333c67e8ce509ae33ec26c8d110b3d015602a825b12d2215c3b087a705ca151c212405586d2258c4b481570d8213cc15380f7073a05e402a83b30762146415f813f0eca00c40aa889086d309340a1842b0eba15243d5412192ce096c4b6812112da25a44b386bf0b6613a41b4412190ae25b409085688047008c16d442b849a050c3ae87ae8243139c1724103863a25b44b384e9085503564b885ff04ca173c08180d502410c4e189896e8bff25942c7896e8b97172c3d745e18fa217822fec4410831031606080c5035517de1e8897c8b73))) (q (q (ReplayFast.packedGroup 6 0x13a40c2415989d2246c0ac418f89fa063a344c869066a05e22b4c4e90ad11a1e42b87610f4d05e60aa817885eb02040bc41c99a5634b417d82f50391198e3b083248aef0214041833d0aee282c0aa4659942e15da318c593093a0b920abc157028518be13981b08baf215c099455b8f8a282c3e441fd83ce07f40f144c38962156a25ec1e703fa077a17ec1e705f9069e25981a706d30aec6804231897a0a920e3c45f06b1069e31784c30cb218c411885d7034e0da40e38d4083eb198c0fa40558c5e198c02a44318cb2130c218459b8cc6166a254c62f0951135e31784d6856318bc158405f8986017a003c62f098619643188006891f130c32c848e8447130c32c8222874b130c1d243e5898619641f2417f898619640bf4091898602420b6c4c302d90be632c82f8842f19642618216801719640058bdd17e9036633180d8854b198c15246858c5e33ea341c65917b519ee32c8bd88cf318bc67e467790ae128c2a7456990ae15a21b0c729067a09ee1798572849f0d84127827a8ceb25cc23a89cf03a519c628e833d0ab1166635f8598805f00bc015466d8a3a21942b5817887a3198c25f83d0863f0e9c2424313863e055c189466598322f8c22d4635889618d224dc5ad0a2d10d621a844702e10df624d81cc86f70dec1be82b68b131624663466392de37bc2268df08cc3301c200465d92ce1f2c3e8824d0bbf138c13f85c38aa6281c2ab407781f2170a035c07700d615da0e2c6c5038a25a224ac4950bbd09fe1d7827f08e1038607085248cb32f3c0cd8bd08adf25a45fc8c050add192642b8648894b17746cc4279894a08ba02cc07304f20162170c4ad09650b7e16f89a305c1070e60681c3181d078610480a303c1195e45c83c68cab217c188465389862c7c26280908403130c10045af97da30042d746518b3e334a327c96d10ae13a41ad464d811a0c3a325c66f0ce204ba100c4c50401192624b87ac8c8f0f7c1e34035824a04b41234033806a00cc3d64481839a305c6164045808a04fa173c4b90c090b7612882e705ba01ac09f40f381e612020e6c631039908be318822e840718c410144cd8c6213320d6c63103591916225806d05b518464b384e90c21190e10381da8057028401d802a8c83137c08280f9028518fe4b989150fbe113a31ec26507f60b2a1ddcc1b0802104c1dd463b849a0b9424f8592863f174c18f813e86af0d5c4b84639891626942dc45b79772197c5dd45af98322f8422d446b863e16ba178c9710b6e270c178445588d6282422a45af8ba616ba31bc5ef0352078a311c96d1062188a31ac96f01ea176a319c965040e04a412b4631987617bc61c408f811e2e945d6462f99e60a3467844598a2211622d1c27d0b4502b627f80ac8c5b199c339867512d225cc220827d0559094e4b7844104a516de1a885b689bf225451e889882eb149c294812e82e305d40b8897c831f137c0c7462b8f220c2a314c12903c918464b389150e2a19dc3084627813207ac163c2c703bd1896394851d0ae510366998d35081a345c25646238ebe08da2b3c7570acd163604c830c8aab13942bd855489970d4c1aa8358807f219401f44c78996131c6068c0f180a2fe44e88bf68a2f244c449450392ce244c06440c78aa2031c2a745018a2e259a11ac2350a05087e11a8500839b073410f408f811e2f22281c58d0a0508a62c68d8882b7056c6978d44844b08942eb8229198918561128cc08b3f089465f415b82b6167a119cd4904650d6605283588bdf1c6c4b34047808e25ba2e8c8570c290c8e19189688837106c4b844ef824a13ba0d5c1ab12cd150e2e88968818b1c1c062453782f6150a16cc2d912e114363f5850c8a2b19c42708514868f0d1c11f8226878725bc22083c286cf36846d183670bdd11fe1aa853688c7118c4b6428b832e0294145847e87b713041ed462181460c3a30fc9150755187649483aa8c370d4c1aa81268c3319cc105461589d2185230bc49d0f5918563b0891b101d18462d483ae8c1f259c274860d8e2a0e62305cd4704650d660538126813f259c38b85b506b207c204dc09b013e049a304c7610acd13c627885008c0f34cc302c59f1a86056a301c8a31b45180639487008bff0fcc4b745f78cfa19ec09741f59afe360c6cd850b07ce03640fa82a5097a121e24383c08b13336c4f18cdc896712cc118441592e6074c4f68414823319a427e8588822b045408c812686b328bc1ac45f392d22fdc2098c01182d11ee4b184a108f50e6e4b783f3073627641ce45f1814a144a1c9c39312c90f561ea85f6880330742008bf7180117be1d9897c866f25a422583368adb30342b68c0e8bd7258c0f5814e8bcb01c422e45e19a6e36a46a38d99046617762c68d868bb725bc1f98394873b25bc1f9839c8ba70ed44b74537824a14da2e7c72907ed173638389668b931c1c274854e8b5f0c4c001813e85eb000c17a813e8b4324541d7416792ca059c4ca81688b2f03241894301825e1444180453d92ce19cc1cc43a387fe3392083c31d0502165a05bc7af016e041c0a1419b8746066c4b440578132015a233c85710be25b41398310867b15ec19e438d8ae228542ba412380e6048a194c23b0b45097e29485eb096214f211bc96d04be119a02ac23706520e346758cfd19ca01522cdc2370b3513c619484f08463) (ReplayFast.packedGroup 6 0x3fc204896708e21704451810b021a0e7a07fc96901ce12344b384710b82042c4b780ff08fe0ee205bc7610f2225c412d80e710ae02da06dc97112c6259408982e912dd032e135819d01b6032a177c859063a02da174c97107e60d4421e42e592c6259417282d912dd0b9651c86cb01a2033c3b0896312ca25c4089893d12760d5c4b783f30c2e0d5432383c70a1e025c45c82851126226c42c80e70b220a1442c876105de0a1442c87610fce259c2d685450762124c3d782e905c90bbe19280b70f1e1e344b385ad0b8d0b961278470819f147436580d10a6a28e42e480cf12c625944b8825b0ec2215c3c884e5022625bc1f986d105ca22e421e83550a260544177824d02861924232868b025d033e2e480cf0d9628e44b289630da61b2c068896512c625c408985350b921d8446e86d510ae25c4089849d0b220f1c1f9896e8dab1b544b283f312dd1b561e388b91126226c0738143021217444b346d3889e0d5c36742e59126226c07382e48da325c44b783f30ec2215c3c8825b09ca044c1ab843d11720bbc17246cf85b225ba2e4ca390b92125c34585448b93215c2e4896680ab331c30a80548c2f25c41a982d88a6b215c28e85348aa709ac22240cf90ae1d8436588ef0aa61474067455391da0344365896312ca25c4089896f0ec225c417683f306a21e4412d843d1172224c44d80e70c6113963e88616819f1394067855281a3258c4b2897102260f64363896e810309cc326402d81021274338400f92c625940898b91031a023c2ec8ba5175a1a545f8896717c22fac6038401040603442f98685063e05b4006800f005a00ac58f46cd92ce2f84068856d06fa116c18f8bf682232fe408846cb922a259a015c1270a2600aa364c5130b1d1b1e4b8834307e60f2a361ccb30791176e1a8897083070d442ed417d97722eec4b2818302f9143e04b831d04e60c2a214c19b0c86143c4b443e187c210a2237c967122611ba0facd9103ea25ba33dc8b70cf5153642b84a10a991ace09483c683e725a407a81f2843706a435940098436002235ec5e70b6e050a304c8570c111aee45c83cc8d73215c250815e8b5722dc2d5887304d118764b9867f0c391ade4b780f507390ece09483ce82fb05f409f43ad87660eb44be461f92e619cc30f46b5842a095a331c12d0cc51ace07b81608d6336cc1e046038c0636822d8c5b10679191e08986468d5f25a422080f50365160e4b484410b05062e394818a8d5b05ec1644663824a049a068cbe117d6198c4b340ab815603442a245bb982e080a25ac59f0969015666980548b4f16ec2d384588a4701fc2d9822080ab345c02a450b8a46142a044c729011105e63948178862f0c5c195830e8d5719bc2a246a99486193a0d2c26d03491a9e67484d68d231a340d346838a3e10ea0d3c2790826259a003c007034d123e4b3848f082609e202accb307fe32ec67484d700a919ee3b087a68793331c1ff83c88cdf215c24b815e88e70e0423941a584d60692177c66f12cd06960c981a482471c1c0c340cb812e048c28940b7819602dc17745e584d6179428946278236189a33cc61519a519be274870700c910561a289110829198e201855a8443199c2cc869a81b3036411046598be60732044c4ff10ca0224143450b90ae125c2e441d393f6074a0acc9670cde1c1c0ac44cd82da087225accd3071f33a431e42a585120e3a0aecd851b2a36ac1e0815d01b20a94110438f887e103a152c2a5071e36946d382951afe12d2235cd251a6d063e290818e87a336842358da283eb08a40fa8d99052a36a428583d0855f0cc415744c38f1e146c2614225899a08920d6c1ad0449133e26684ce842706b426740d981b2084a26bc67909ad191633c8d108c7b19e4687408f811e1a0a101cc33040518d65e2867a889b11344b745cf8cc625b22d7c63512dd16461ef88b90ec2057a2b4c63d12e107de2f781f689df15a44b6426384c625ba12fc78f04bd0d1e277896484eb09d41a34041896e01021b4c369097113f6061824c84bb25a427f85ce805f097401743e589fa1642117c7290cd904461f2822e805f044401741bb8366009c0dd459d982e0df22adc55b0b5d0d0619e865906810be6282859c85ef0be4201423385ee08ca2adc691182d14561758644821b090c2ad40e1821a038227cc4f90a291a963ad87cb0f591a7e13885c28d23104c5fc464d866a19322a7c2291b31079e0f381e4871b12ac1c640b18162153a342cb9112c625945d285d90d210e8e1d18684834b02640d24699999e1a4a02accc707fe015234bcc3104050bce0bc833d05e51a565e1867a83930edc0e486068d2733943424691843a0be2318c8570c61033e067880e841b0cd4222820c8bcb11142f2459b8a0a348c2cd457785f22fb2279c2f908b510ee2798576854b10ec152466599ca1a1468546639222198a02acccf00a917865f686648b3717842cd466597ee17cc60086648d1f36546858d831a3e181a0e6cc2d03991a365858b1f098a123a1e8c3c107a116762ce859a8c63093431844fb893a1ea2206cda10626368a1b4cd0d1a3e10341b48d32850f05d409784b10099093e143824e895313ec28a43c9879212a230cc973122a18620e2cc0d038a303a33ec86509fe15ca104c2090146076a2dec0a30b79063e33e818e816302c42a9468b92ce)) (q (ReplayFast.packedGroup 6 0xfcc2b483cb117202942898585091a173409b857192c6128422b456d92ce19cc1b9456982ee196c4b1454d8eba050a28cc58110c215ca203c5b50c2506f64b884cb12dd011602281bc803f007c09341c38386101c2b6450189c6170a27ac9630a8211ee45b85b508f511be25b834682fb108c0be412187ae0482233c33108cd107e4b185e9083d0c2e2508452855b22dc44841f58c16181411a81f481c7038c074869a84c705ec1644031827e146401885ea849328f43d440bd818615c405e814280db0d0c21e404792ca25bc07a83f3019601b4331804680772594096803b09e905ae4b2852d02d5052e432818a8067258c01987af1172052a0bec43f049104c621f82ac81f325c40948568801b00344b8401181e2098a006c00d0b1a0b42006c17d05a200340cd866b12d218e44b2400d8ec222dc04c800d002209ac142885f02be12644b2812901f100360be8761116e16d4006813112ca03e40a384990f1e0d2c0af859312d21fe41c0846e85a3159438a84e91436153207cc96f07e615140a985ab0a260b2a006c17d0ec222dc48980f909321e3c0af85930ff22594006834b05a214044b440f9851a05f404c8761116e25bc3f389130a8a14442d5834301f2168442c830b0f22092c4b282d1094203522d0c96f0a8a16ac1a185a10b1e25922d0c91312de05f42a287e70a2216ac1a180f9116e1e4431d896505a300341a585f512d103e63b088b70b6a227400680df01f22594168834b0b1e25a41b981010f2217ec3fc867a82fb19cc307416b92ca05a44cb816a82af179c0ab817c8adf19fc3004307832610620b1c1ef02c5000e1838003002d11c64b3891509d211c2075c04501d604fa033c06712e50aae2268929055506de43e81b680cf1444489820a80bb0174033845c8767096c1d9455d8f220bb22adc8b905d1155e45b80e6894f129c4b94551947a1eb21fcc3d90d8d0fae1f583f912f90cbe1978315061d15264b384e30a910abe13282ae894f0d44135826d03260a92172c27d05c90bc64b8826505e10136253804c807f076c32181a9007e25a229ec605057634ca1a5c3a70c71074e4b981d306950fde07b80f507ed14d64b1854108a5114642b8917116a1c44228452392e20fcc1a883ca8a2f25c41aa82c887cb096c1f2442589ba170a1e9c96507e60f4a200c4010f5d0f8e4b985450c3108360898120835f06bc10641dd8bde1c1c0ee430391720f8a08fc5cb023d05fe34084248057198c01540cf82fe033a016c07f0059021e04385228383070418140b787b202da27ac6b512c9060e0c1896e89531acc4b843e58c8e25c215ac7e107c90a961528972855725cc155840e841725cc21b8a470415099e15a8972807b099c01e418f8fc2063a241c7e10951062642f8482802f06246954013802e004c0be44ed803600640be446192de176c1e143cd92e20b244e183cc8297052c4b14383889a0e0a022c169077a011217dc7d108c1062669682fb0311124e19e814309ea15d223cc673122610da232c967122606aa1e3c3c712cd10964b38913091216b434e8372883f258c2d4847a827b25940898127005600ec09e82d688130a9c0a14401940e1eaa1e3c4e3083d0ef60b4802102c10ee61dc8972877716d448981048773187452484ec873b0af40c8860d12cd0e5e339837d9226113a192c9670ce6259c2da87050a050c0e0c8853c85df16d4489889885cb0d144898674856f11e42ab85510322217c15b423f889a24a4207404784ae05a40108046819f033c0e642178b42259a06dc0db12cd06fe4b28519027e03ac0b3410d81ea08540df40e78b6a145a06dc6730e0a0e6203bc0c900ee050a068cbeb0ade301c1dd406f80de169a067c20109822eb434a8bed042e156c4b3409786aa0d4c04b40cb92de08fc1a985ae816f22e41344089894222dc309405592d21ca42a1400f92e20b9412d80cf01a21d84365896312ca044c51c893d127601541ab887110e623ac476896f1bb60fcc21e88b912ce003c0ba83030cde1442007c96312e20d5c4b2811312de0fcc21e88b904b61e443b080db06ae258c4b28971022625bc1f9843d11723644439887104ca0ffc12d8cb3198e09ac13687910ec235fc69f8db317220634047800b0bb22e945d6869517e2131c07d824d0f5602dc3d78b1f10a213e40b685110d0a02a45f68089180e100418f800f099e13a45fb85f309aa032a06dc969089603d41ce855d0c6102de046833504aa13ba02ac05512e20b943658a39127a24ec4b3879104b613a43f387e50ec21a2c238812f049e192202ac2e5019e03443658a39127a24ec05b805509de259a02acd3f063a09cc326810d163e113c6ed80db091a25c41328cc707fe096c6598b91031a023c005896312ca17645d28bad0d2a2fc4263816d0d0a2fb46038401099e1354135826d0f221d846bf81131b6625a45fb85e11252080c6c88055110a039c2128d911252099412d87910ec209343d788511002032a02acda300aa07ac42b811f0f961f44366410d92ce13a41d7410b84e2189207fc2cf072d036e4b8896312ca09ac136831e8197259c5f084710826116c2e0837d0c06015205bc97105ca099412d8791019e03443b086cb147224f449d89650512036c45c83bf077a224c44d848d01ce0bbc05b80cb12d203fc212896881ff09343d788511002) (ReplayFast.packedGroup 6 0x10c221ac4c5040110c61f28430864309cc190848500b2065428940878b6a244c45b808701aa0214110442797f230044b485bb040606fc1f5cbe109e5091e1238962870b25c41a88384848f16d412340898b6a022216ec42707d505be0b78173086a0b7223ac973087e0d4423a44f78f1a134a001c0031b05109638384248847070c5f180d085ff108c33a42418482259a078c3451236244c078411d92ce19cc08e40c7818e0bfa273c1a90e52076a166c2510599139624786c2815b1ca405644d786ae07ec2ff897083a70d140e944d38eae14321efc8570b9d006e1ef801a86d3345c1b444d18d4e130420b4431871e10c4260c589199d115e24b84568043259409483e9004218ca123c963116e091a24cc9710a260bb2029c9710a26014a0b6c16d0c6a2e9410e44958146083c0ed41cd97c2259c24081cd08262fe427940038c0a000c6994491963e13141d244798d2a0e840794103863a217c08143b989e60e841dc446f916e1752234c21d09e5117e3c8858e88b730042dd444d889a110415a44578bae25b2079c0f30c6a2e94266445588aa25b20b8c2010aee05c45c744558ec2246c35484ee835b002c1ed84c7038606b2121c6c10485017e10b805e886333ac31e441b99d6191220bcceb09ad100e674864487cb185466a42f58b3e0bd2101cc190405073660c81cc811f023c5f743db811e2fc2005c08f00150f562188402877310c422d420188622fb20b6c20107b5045610084c081e705b41ed40eb81d62592018c10f0061030e08a80f280c7018c061412186860482037c68100dd0ebe1dc896886df0dbc4b8406d80da25c21cbc47912e505f613b817c868f0f944b842b5872e25ca141c4f7068d005600a8964844719a415a41198fda04620d6c6970359085e0b684c0841b0d4410641c392d22fdc2098130837f071400985b7038502de047800b17e2131a054c61b12dd013602688f3015225bc4b28971037e02dc2d68966815325bc4b8804d0a8a130c0548965037e215c2c8411d92ce13a410b404d809a18444b1411192e204741ea404d8a8a1f9c1d887e506d60132032c223022101364b88963093223dc5228857082e1634352828312ce11c4274855900ca0ebc066827f0c6217e4026441792c61f943f38a4511ee215c4b3871509d2158c24a83ae8747331c66783a2882b11544b14185830a14c41244111834e0442205c24d0aa209221eac3eb07aa0f2a019c5cb00650fd619a825481030c7404043b992ca081c0cc8129004d0e0e4b987df1252099a1c0c33104a90dbe1ec811308790d1e27386c1106a11a2063c4a1018d011e6d08da31156174c023896302e317644b2406d87e601b20b3c96502e2044c0b343418e0e13a4338433786a21062188c9730fda0ee216dc8b701a9074e48981d280d301a416d41bf92e2044c291401b84b60f3a00cc86906210056089801b003200541f981be809b1244026412784d609d2079c3a701e6049a03cc96300f2018c45b84990a69009e4b2896912de0fcc01342a392e2096c20d425392ce1c541b741ff92e61f7c30f41e786ae1b3a0ecc1ff03cd04de4b182470b620a8a027c96f009e07644b8813707e20b22027c4cb12e1009e4b2896f0786094c027802685eb1344269858919a50876100821c855713fc4328578854b1c1c274891b010d0a3e1c180fa84871afc1c0824281e303c44b64249849a090e27d842a847f0924205423d89ca1f4424e82488307144c1fa4157975a1a5209bc26512e104c66028c1a81e325cc21f8277082d035e45088a712fd01fe66383ff0d31011e2db8156804b01f403f401f92ca011c12181d903ae25bc4b883f301ae25cc0988351087e060c012828f059203c400f40d792ca25c44b784cb07e607641648047048625944b8852b12de132c2d7896901461ca40aa807f01ae0fcc0ec81d703a217c407881370795054e0a9896481af25bc26585af12d21ca433f83f303b2258c38681fb05920f2c3c885f11172128407880d5072a113406b404792de011c26589708247259c339812280ff01fc17a4237867a08da0dec26508cd05a60988972808f2594216804681871c344b3864b0b6a13741d74047808e030c33f80a30e5225c40e8852b12de163c3c885f108de1f1c23284fc82a703c409bc169026e117a075c0ef0a4a04dc0b440c383ae0a944b74047808e25c41f9896e808f02944b881d903ae074416485f112d225bc2258337008d0006051896f037a2594216886512e2054c4b4800103b2075c0e8852b0b1e0fcc3c885f10796161423788b9091a17341e9813712c6091c25086e708ae030c32f8259096e18ca013c96901ea0ef42c186af004e03aa11bc7070a01054e4b7852b03ae06f4000823f0146054c11b80a503a225c423786c912c908de394896d0682105431141538146075c0de823f12da1f7c39480a7000214ac11b8153047a25ba11fc52b03ae06f411f82ab12de028c0e881d9029612dc4b2872909fe0fdc0b083f312e10c2e3ae8400848f0c2c4b142418e0e152211fc66712cd08de27f896d02960bcc258875f1062090420a823681bb25a439484ff01b900064b8857312d206f40eb81d10a56029c051814b096e12c411f85f700020d641a3896e847f25a427f872900aa03744b9823f12de11bc123457392de06f40ec81d703a225942c7897107a6)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc317804f1966331c04184cf07fe135432886a709b213c403d86f3127a24ec2618db3012225c44b78019099618bc027807b06a225cc49e83431afe34fc15d8d1707fe331c5c8818d00162c2c0b683db098e13140158b1f0402198465984cf09aa194c4b185d900d6080c32886a709b213c4383851d1bb6364401785dd0c1634dc69184b51a06003a048c9691b2202444b9891309d2215c238868b0b8602c413f8545089e174408b81090d3e22bc29940919a0612d46918d370c16177426082f8810f25c400c896f06a208b44b9407b803225c44b783431afe34fc15d8d17099618bc02783ff198e2e440c6800b161605b41ed84c7098a00ac58f82010cc232cc26784d50ca6258c2ec806b0406194435384d909e2020c28e835112e619cc4898ddb06ae10dc03d8971003225bc1a889730ce60d5c383850b0d160f8a03dcd03096a348c69b860b0bba01ec6ed8973124e3644017407b97f22f840488d911b6607d417c859d038a0f42035cb9102da08045f083d4805f1ca4041827300d609cc45a802e80d710e4017cdb300d60be2015c70712e2258c28e801912de0d444b9867312260d4c1aa812901360cd4015802f12da09cc15982710f220efc28983150636217c038816f08fa0a7c22e828b039625a40a781ab0946197411f402b8e0e0cd44b8851d003225bc1a8897306a60d54274835b0cee09cc015827100e20a8423e404f809e13f200fc4b50b35006607580f10ce60064307896c803325c403d825b063209cc00c801f036101ee05d80eb01e2244c043841f00f6018a05dc9710176031c06680bb01d60264078897112de0fcc139850d0a3a22dc4898673067e0954434872902aa0622066c32112d1031e07580f112da003427740bb81d622dc07889130ce616d43828087094225bc05d897112de0fcc075812905b20f2c0a280c70be2075c07e40c792e225bc16c826b019a03ac4b7851d0aca25b416c879104e622dc07889130ce61c140718273116e06ac06340e381060622066c14112d102ee20f85710b1e148426e842501761e44071869b019a0352078c97301d616d43828971094222dc078897112de129c16c40f188a625bc253853681d725c4094896f07e607ec4b8896f12c6056406580eb063e09b416c40eb86ee03c40ac89710196081c094896f07e6258c0eb835901d60f2a078c22d04e605644b880cb12de258c0a08971025225bc1f983b306ee19cc078851d0886090422f8188828303d4225820707e604a42c783cb04da0e9c0d981e500e605041a7851282b30564146827309dd05664b889690a2a25bc160897102520fcc1d98377067e25b4277876102b21aaa28ac9630a3a1ca421d896f0582026409483f307660ddc33980f10a1a0622160c97112d204a44b783f307660ddc33980f112c6147422180830b1e0f2c3c8841b12da0b041f9812903ae07442f88152858309cc0c4c72908ca0b045038189004a0352221c971025225bc1f983b306ee19cc07880a3066a0d6c15982730f2209c442f82c0876722e41e5437792de25c44b184a705b10b061208530802325bc008837701f9021e0438971025225bc2258582845b25b4277850b02b21512043c96f0b1e25c44b783f3076604a43c8822d12e225bc253879107e60ecc07889690e0e04a4139808712e225bc09483f8810f258c1238609116e021c0318540845b25b430483f912c5089e4b6822d044e0b0415f44278b76104c21343d7888e110a1d9c3d7076514363c883cc898336841e883890a2912d66598cc707fe12d225dc707001d12e6383800e88371ca428e82a5087618c203fccbb00fd0fd61528630867f02341fa424b896e095a004c33f0011021e25087070eae106c2bc824b0322021a20fc5b512261c1c45b8079083e0c0220dc85f06321e342b3435b92da13bc28581590a8906be3af835a8107147404181ae85af345c25d82d71a450bae68b84eb09b2348c15d8d010861024604883b885af100c260841a818f09c41fa885f0942031a138c3350c4101ae6d08da30c06178c1e8846d115622a413882eb09561a24035847c806f00dc16b4349998e19e42c041f5998e19446818d170b0232ec6918ccf1a6e07d425c83ff0d2500464b78349002113e63f384f8830701943614093858a0954049818284d322dc4b7846f04d20ea41a186b6864b112c08989630b6a1c140bd89130ce6032c33181510a2215441928373116e10541a180e90d6e050c1d4850c8b0725bc363834306da1ada033c9730fda019a2c0c3ff071d15e61bd86c68ae714441c1431192e619cc188806686df25c41f9834306dd0da61b486048ac725b468182bb05c1156613c86c280370fcc1a8801a89cb2e4427245518e0a22dc2da8076880f1c1445b8406886710cc20c45499172148a270c47f0a25118e270846310620882231c4e10fc2118a03bc4df020a01da00dc113003514c60d58248870b25c409483848a4b24543ef880e8a1b1d7444e44fd8662099415944fb85ee073223cc17b0226091a14ccbad08f108de3c8829902bd02263838088835f021411b40898a820222017c02f035d0dd62cc8374890b081c00081e48407080c20985ba840715dc101437586ea050a224c693083510e6383893b121e11221f5c85f063a031a101cbf918020fac101433b88720cec00441bf890206fc0e644319976) (ReplayFast.packedGroup 6 0x7e659807e803700b448d801f06ae006c00c802f12e619cc10587070066003a017c01f06a225ba016c96d003e00644b7835106aa0d0c04b8973005e0994194803d005900be00f896f12da0d541a9850f12de007c1a88973122625b4316834306aa0d5c00c87910a26134c0a88035005e12c42558707025e16b403b402f803e25bc1a88357005e00644b9891300d500be00f896f06a225cc00c879109a600bc432804f0fa21f2c02c85ad0b6605d42494059803225b44b7862d003e0d444b98791005e0d5c1a1804f1226016410540358036007c4b7803504da25b418e809700320d441aa823b061e144c0a889730f22134c0898913068603d41f9835700c612dc25884ab02ca04bc0b985ad09be0c4c22580fe80c700644b7801f06a225cc3c88357122601bc00c896d12de18b400f835112e61e4426983550a260544017886506ae244c10583430f961e8c031805880df013c035c81f1052099a031c5ad0b6605d414386e50179016649e893b049e1f4400c84d310ca244c1ab84df00b2287c0ba86df0de21a6c24480c101be096202cc019127a24ec12787cd1226016406b87030ad901663e58865017a093436b80c8806b006400f896f06a225cc1a1802d92c60a6c20f401f8036007c4b782d904da09ac18f401f8036007c00c848312c61c142da807900b225bc1f980190906246c4b187050b6a01e4230802d06e20ea41b6846f0a2200d433a402d803200b422a405992e614440194035806a1b1a00fc01b00b225b400f8273003225b44b181c112de0c7414b8579024a024a02cc96d12de0fcc4b187050b6a01e445b801b005a25cc02c896d005a1e444b9801909a6258c031829b0a81018e4b18705048d016635682c901660c92016c96f0c5a0fcc4b188b70b6a1c141728373019201644b782e512c616d4382862d04fa03241b9844100321e440ce840f09a6018c01640598d5a105405980e90a9a25bc1f985b505ca0f0c2cb82ac809f21943e3403392de00643ef85b512361134134402f8032020422a402d80f2258c45b85350a22127c320401b803225a4017802d00d600cc4b783f306a2013c089801b0766157420d404f803225a4017802d00d600cc027851d00b101ae4b9892903fd00ce19f8455003100b60178969003200cc035803312de25b41a8804f0226006c2ae855b0a3a09f400c886512d21ca433380ad0cfa15ec29d8707005a0352035c311096214a40a5404f92d2013c3c8826d04b609ac28e8963116e16d4382827d00321ca4333867d0af614ec29c853f032615c407287a903a602fa027c0990b4500ce19f896c805f25a4017806b12d200bc4b783f30032013c3c8878d0f1e01bc3c8831d0a56149c2d180330c5501be094814b0aba0b2428b84b712e6025c194852f053613d2027c96f005e013c4b48729003213fc43286670e0e1474312856b0a7214ec29f840b0d7e061a035c51d00b325b448d8729003213fc43280ad04f614e429d853f054a0d0412281ae809f25a400c84ff07e6199c12d804f0a56149c29481b10b4600ca027c12902420e144b9834700aa135c32b896307760d82019c28112e624a428882b4805f25bc1f989690cce0064046802f006625cc4948913009e18fc1ab887300b200643c883b1079a1aec16482630446258c09681250dbe16d419480b308c501663838609001d013e19f896c806700bc4b78033022615742ad89690032013c1fa86870a760a0a027c33f12d900ce019802f12c622dc3b086b880670cfc4b6402f811a0c32016c969051e0372015c4ab0afa0aaa012c96917ee104c22d401f92e609f417f401992e200644b7801f004a02641a185b50e0a0d444b9867312260d4c1aa83570aae22dc3b0875712da095443483350a1e097c289815100b21504180845912d215442b684a102fe1a8404a8406804b00944b4801912e225bc1a1801f0b6a1c141a8897312260fcc1ab81290aae22dc04184a109be1d741f4802b12e200641ab896f06860d444b9801f07e604a401289690aae0fa43ab891302ee018c044402b8ae203b432f8142804b00644b8896f003e1ca428e83430b6a1c141a889730ce6244c1ab8557116e15943ae875712da132c139825f004a147426e84250afa0882012c541060201bc1ba8689054e217c187401f92e200644b7835112e60d0c1a983f306ae04a44b1802b003e25b43b0802512d20c7c01686e3001d00b64b9814704da0f8c32b849a804b25c400c896f06a225cc00f896d09f200ac4b183430ec216340f5851d12260d5c38384ef09d2215c152864f097615bc0168025091a16b4055803308ae1f2c338402589be0424110401f92e200ac2c68cb31a7e258c0f5896f01322e440c6800b0a3a00641a883431afe0d4c1aa83570252345c15d833f04aa013c190850f163e21a4663896917ee03cc1ff84131b660f6c26481c3099e135400f80f317c22faa00fcc010b76194435384d909e21ca43c88ddb12e635fc0aa802508da007c25c8d03096a348c69b860b0bba364417c401f92e619cc4898ddb086e007c49189270e0e19cc3b0841b10ae0a9422888af049a042c08f86a3091a06d200fcd911a06007a015c08717222c2c0b6818d07b613140158b1f0402198432989630bb225c400c896f00d6080c2658d3f0016131c383851d06a225cc3398ddb068635fc1ab8d170576)) (q (ReplayFast.packedGroup 6 0x84c013815b07fe331c26a8d171b6625c41ab8d3f1afe25945d285bd013e051458f83db02e2070c01286590ca232ec00f86a705ae0bac10f896f13f2001c42b896d1a060aec5f08d9101bd001e69f8cb3184a2c2c08a809f098a25c42de8b1f028a05c432c8cbb198e0f6c0e180250ca2007c16b860b07fe2fdc4b484130016084c26a86a705d635fc10f812903ba345c01389730cd636cc48983c7010a25c42de8b1f08ee0ffc6638d171b6634fc6128cb3161617645f0816f04f21b0c1b48095000e2e44250814908161e44254408597ee25a44b98963171e0b4445b83bb0d7a1a340d3896d1a060b9c36182bb010902ae013896912e619ac0758d03007f13146128cb317ee2c2c08a89690826002c10983ff198e1354158802712e624a422a866b1b6625c469f8d7f12ca2e942de812901ca051458f803f09ce0f6c0b884ab015e070c012865908da12d400f804d1a1636440b980aa82b725c40a984cb12dd054e198826509fa0c2414684ee827f0784104817b02fd03c613982cc8113138c2bd80af0c6e170a042c2e10129003e3838565001d01f603e80850bbd020e041840880e3340c27482450349012627180f0807b0c6c0f683e0804f05a44b3804912ca00f4013801900bb13dc27a403d85360062013c96f12e205a44b38049004e0d443398465075d009e4b8805d004e259c0b4803d00ba25c41a8827d0bfa10840c389650226156c2ae80f507e6012400c80bb042a08640b3852305da0cbc0a98552804f0d444b28113040e009a02ec96f02d2259c02489690ce61c1c48980fb12e2259c0b48965009200f413e80890032044c176826b0a4622e41a8855d07e625a405d80150676017410281d102b501761c881530932111402e813f04fa10fc19a825100e208e4171415b865e0c9a05dc707045e147405d830a829f217c07f4089883a10bc19b404982d2053c4b38965011225c42de848b0b7200f4024896e81771f2c126833d0a01012613e80a7014a0cb44b28129040e0fcc1e98633004217f402480410842010c0fc81f7027204d4106847f0be102260b489670112056c4b4408982d225944b8808912d2259c494866b017625ba0adc66b08c902ee2de896909fe219409483f30aba156c05d807d010a02bc19184e70436147c25b84928177219412682490802281c3ae80d5067a12ac2ba851f007d02264b7896512ce02ec144897106a210fc20c834512ca04a429188b9029e15746598967184a2c2c08a8ba5013e16f458f84c5028a05c432c8cbb003e331c1ed81c30d2e194416b83ff00f6084c26a86a705d6345c6d9816912d219ac2098bf71afe00f410f82bb17c2056c0b7863104f2340c69f86c30c160b9c256808881770dbc0be896305a225b2044cd830966022405d415b878e17bc0ee815b03c500f64b684e9007906b65f082f6806f043c01b41939a2e0aec119416992e20a240b4896e829f053c4b3819312c6159428f82af12e106963ad8524833b0d6427383f683270bc44b7418982e6182a0c3c41d0865053e4b8896d12ca0cc41fd8265029e15820bfc47b12c505de0768d7e82eb12bc29e4173857611aa026c2bb09b500f64b6804d0079053e1ae835f06b2053a0aac65f02a905be5858b1f028a0ee20b2c05912e100261f98447001105763c8858e82b706a434141578a3a055a0aac57d02a905662be838c82af1ca421d415589560bea05ecd031a1634fc05e41518f220c220a7c2650565051e047807a8223340c0884145961612420a0c9110ae504b608d82a3024b215c24e823d0b221e4401a405f8666017a090cd830112042403c80d9090e01aa08fcd910155045e3b088b70d7102566c280890175000e3038d830112042400180948223342c04940bb817625ba084cd910a11026e4b78d9106ce026a05dcd91017503fe139827081e315ec2e140ed852a25ba049c2bb017902363058235011a153c03c8da901260362075c973125218fa01bc173041e00da072cb1f042e2e9414c40e3998e32cc328801f018d037e4b4841317ee2fac32c83490b7e182c2528509012e01e402380d909e601ac13c83c1197a0e8c3478daa81bb01ac06c40cd832a190a063ccbb05d60b5c05540c187fe331c0c6816d035a135415883db03861a5c25a84db09e232cc2668bf712d205c432c801f1a1611ac30584a5012e14240238079091e03641e4806b095e0f0430385a51b55016e00d805b12c625c4087896f034a0bb205dc50902b9027e05d816c80b725bc21f801b01320a244b88129062e03041a8855f05d20bb44b488b90f22129c136826b0cd60c1c0c9834500b611dc0ed84e70422008c088804d11e625b42ab82ef013e0c742c38765075a064416182bc8183066431c40bf857210aa001cd9112de36a46d58da11b46178c6ca83b7000502f626d846b015502ee1d08156816703cc1d0802c812f142404b409580f20252058ccc707fe1352055c4f10c16026e28284a5012f01e46d4809581b2024e1e0806a812334cc0ad408d8452141a044c2291b35021e2ee85068103348c275407f9a4634e2005c00b099101ee00584c680f3376c1f3406f9bb612fa035cddb0461018e18c83ea806300c44b1405f87de0f5a02cc11307f1013e0798434807b0f7c4b64035878a25c2019c3d5005f05b4100402b8e521474015401b803625c2016c05f0d29) (ReplayFast.packedGroup 6 0xfcc2898617027a12a2022cba512ca13140b740418bb211a2013cd170ac500864b989691252147412e814b01ee12dc0b0829d12dd00264b98041082100060008970800f363c0104001800e00044b3801912c9001605182b2800325bc0138007000a258c029807300960ffc6638973066a2c2c08a8b9102da0f6c03d8d3f196625945d281130bb20fcc004821d0aee198426784d500ba25b4681827312ce0ac43838913082636cc1b7804500aa35fc5f084b505ee013427880630d8a01845fb84f30b3a007c68581730c16000407f81d9065e0c6c04d4063824615b40c8848d08fe1792030c0750896043202ec76100c60174030407380a625940cf896e80a725bc002896312ca044c00380730e52147427f8519004e25cc1f98967122604641b784f70296219433e84b10afe0c44288812f127a24ec02985ad0f22137c06b80bb05e622bc452810a80e725bc0028963000e25941f9811312d20fa42428207027204d40f9803508fe01cc289406192e6063c0a0404b92e609941f8804b079a25b41ab806080c725cc030c911070501761ab83b30cdd003e4b987df001e187a02ac5bb17c20bda029c4ff0e5209ec2bf8519029612c4015815712e624a427b865712ce244c08c8397087214cc097893d01ae16b4082866c80a3186c2c7404b867209941f8804480931284187815100c5011615983cd013a028430d400592de00140038965022e25b40a7827301460cd40a8823d094222dc0af875d041e18a40138973033e19fc4b3859906f1010e4b380db09ba0172002c965000e001400c8966800b045c4b68273000e097c28e88b70942009c4b9800110ca13dc1498043000e045c4b6827312de25940948485040e2194000851d116e1c341f983e901ea092c225813b031606cc0dd804505aa152c002830f0dce217c09b404392d20154056817902ae0b6c3ae8236800f001c4b3404194920eaa01fc4a102a900f626582d88043182c11a80118a9e025a003c00712ca021400889710c86029c052834d12de25c4036858f06fe1382008c02112d22594042802712e619ac27f892908aa001c4b8896f00da049c1a183f306da00440ce839a80430ffc01f8971037a331c6d9885f10ae25b407f84c5163e0aec6818d17000e03b469f8c25004e32cc585811512ca2e9404280b3028a0f6c0b8807b0cc2084c34b84d5096a0ac402685bf005a00842dc8963171e00f40538971014a0d3403680f5024e0dfc0e3403d9b1e0234173801f037e2f84019402d9a2e25b415d8d03184a045407f8b1f01660f6c0b886610d2e12d42df8d3f0c1608d46d9896917ee1964209801f05ce025425984ad00821b0a010c9650c86029405382071a2e215c4b682bb1a0630946598b0b022a217c07f84c5163e02cc1ed807b04262e940a281710cc21a5c17a82b109b209cc0768d3f004e00f42ec81fd005a10c42df860b046a010c6c7804910ae25b4139885f08ce00841304049803e0b9c2a780971b620f641a680e10be20d6432a83cf06560b741134043807a0294053896504e6112c061827500960c1416f83fd0a5a02e41f683e8808309e45f083b8807f0ffc68b800701da34fc612802719662c2c08a8965174a021404f849507b62c7c0a2807b098a05c410986610d2e0bd401f82070c86078c28f80a7014a17bc153804912e20d3407c8cc70ca21a9c6d9804112c62e3c25085b5116e045c0af857112da340c3ae82bb096a1af40a184d90b7e033c2b4801f07a60b9c6c7808c80830384029403f984a32cc585811512ca2e9404f83db00f6084c0428495098a2c7c0a281710cc21a5c17a8d17000e03b469f80270cb232ec1f284d105d636cc07c801f05ae00fc4b1811705ce3644046403f86de25ba010c96501de25b4070816b06c60d9415f400792e200fc09f800712ca0214321848b12de029c4b2842d040e25c431983f307a610f4010808900c2014402083030456010a044c3f3027204d41e780fd0be101c66d984551a7e35fc4b98273029e0cd4197815106ce011c049814300e2342a023c971025a08f40a7896c807f3094659896908262c2c08a8bf70016084c01389730cd6001c69f8d7f12ca2e9404f83db03861a5c17a80850156331c1ff86510d4e011c22a892909ee00fc43989711b6625bc6c885bd02ba0fcc58f81450766131414d886506d605c4288808902b2196424b846d003e1a1c2018110807f009c4b98969008e24a422a80ab07fe30946598413161604545fb800b042625945d2809f07b6070c34b82f5198e194435380850cd634fc6bf80eb1a0636cc24a84b5163e0514262886502e2196400f8d0b007e147c044815908da3644049404781563094585811512ca2e9404f83db03861a5c0138d3f12e236cc2de8b1f028a13140b886591b2232cc65d8cc70ca2007c16b860b1afe0ffc4b48413161604545fb800b04260bd435382eb09e2131468b80e3094a011c084807901b201ac1e08dab1b2a360c173836905a21392055c965000e10b2042c12b021e05fa003c00712de25944b884cb0b7100b60168577184a07340678085171d001e0138973122625a433581ab000d02a62658152800f25c400384cb12dd001e00389710b722592042c5d90359001e4b88357000e056c05584cb12dd001e4b88007014e02940544007898a30946598bf7161604544b484130016))) (q (q (ReplayFast.packedGroup 6 0x244c202819b08ca001c32e82490802281c3b2875d067a0ada002c9690026259c00187070002066c4b9800512da215c27480eb0a16063c48a813301a60472002c0030a3a25c44b7801912ca258c02c800312ce004c4b489731252003c4b78967002625a44b989290002066c0018d03003a1bac057805303aa25940e780211afe0ffc6638cb308262c2c08a8bf700162e9404f83db0846133c26a8019172208744b185d90aee009432886a7096a075c6008015006e005c5f080050b3a364400f82730021007e6d9801f017a011c236401d92ce004c0018001033607544b281cf004200644b1896912e624a438383110716125c3c7896f06ae0fcc1d98465000e011c06a401992ce000c383896512e211e4009800112e609cc45b89690336075c0e7851d00420cd423280488027259c001801912c9004619a8150800725c44b281290002000c0d081a3093225ba003c4e30a8d00164b28ba50081000e4b38003000a0b444b140058002001c0018973000a259c000819b01d625940f3879112ce245427488570002066c14d8511092e146c08085550815001e4b489cd032a065c4b88965021e144c4b783d3006a00f409c82c6800b259c001800505a2258a002c965021e00040028197139a25bc4b8825701960f4c1f9801d074e04e405382c6800b25c4001800712ca17646c8896f0252014c1ff8cc7184a32cc5858115174a027c1ed807b0426135421186970ca21a9c0018967022e2e4410e85770cb232ec00f82eb05ae34fc30582351b6601640928d7f018e04842068369006e0012003c11712c5001601386c2800725bc4b8800300022594003800512e2000c4b2820f014604a40ef89670002066c4b48963014625b44b98273066a053c0a88062800f06540cb803b0a260142002c001000e065c0ca800312da25c428983350009001e00189671a06014c1ff8cc7184a32cc5fb8b0b022a25a4209800b0426135415880070002066c4b28ba5013e2f841ed842317d61a5c32c84b5003e25cc4b284651226083c05180c5078e25c408d81df03da0bf44b2820f12e2028c4b78d9106de017c038400392e2259c2628b1f1a06309402980011616000c0ca819717c2144c0088001000606540cb8513139a25944b7811b006a00f40ef813907a500464b18b8f0ca600cc0df801f1a16014c6818967161604545f0808f171e05b40688963098a2c7c01786530066109c25a896d02e60ffc6638cb3028e084c26a82b1009a1c544b98001033605fc1cc8965174a05ec2718db31a7e004416583f312dd004630582351a0625b46bf805d024216dc0c181748007000c5c7896312da0aec6d98d03184a25a44b2896712e600040cd8d3f002225bc45b89130e2a25b413981290d8e0d0c1cc825302ba0644121885f06f500464b38053163e2c2c2628ba51afe3644060400392da0aec0298d03184a2c2c08a8b1f098a001c4b4896501660f6c2118697096a25b44b38ba5028a05c432c801f1a1605cc1ff8cc719662fdc209800b04261354158804d12de259c0298d3f0c1636cc4b28413184a0dbc6bf821f000612bc361827917c20112003c96d0002004c19a8971000e06540cb85130009001e4b682bb1a2e014c6818c251616001c5c8816d022a0f6c2118697096a16fc4b38db307fe331c659807b0426135415884d91a7e182c5f0823517d6196400f82e7024235fc0768d910021009e4b189650bb22e942628b1f172230945858be100c9004e68b8d0300a62c2c262800717222c7c4b189650bb230945d280cf003e342c68f896d05762f8403286c3095a024408a816d07b6194c0b886610d2e12d42df83ff198e32cc03d821309aa0ac426c8193046a36cc04a8d3f004d001e003896d066a00040168197032a25c42898004800f25b415d8d1700a6340c6128b0b022a00040168be1011e2c7c26289650166034434b84b50b7e0ffc6638cb3028e084c26a82b109b22e941d28967000e2e3c01981bf003e342c0c982350e2a12841398973033616d445b8913073215c428182531b6603a41268d3f05ce025401386c300ca004c27685b70d7a094402e875d0372217c3d2400792e225940168db300a62c7c58584c5174a0e945f080b317d630942ec84fb003e25b415d8d171a06045404780d10d2e12d42df83ff198e32cc0a3821309aa0ac426c8d3f05ce00fc076836f000d00fe4b28973000206540cb851303ce259c48988b70b6a043c4e68715033601dc4b7803f07a500b64b6896712d209cc4b98001033625944b88129005a028c19a814f041e054403181de805b25b415d8d1700a6340c6128b0b022a01845c7816d07b6108c34b84b50b7e0ffc6638cb317ee259c4b484130016084c26a82b109b22e9410e8b1f009e196400f8d0b032608d42628db312ca128445b8d3f005a0b9c42f8103012a057c27180270eba1af434886c280c722dc121837880c32594030836f12dd01866d989650bb225a44b38715094225b413989730002066c6bf85b5122634fc03080a3066a053c0a880fb0192102a030c96d0576345c0298d03184a2c2c08a8965174a027c1ed84230d2e12d42df860b07fe331c6598bf712ce25a4209800b0426135415884d9043e05142bb8659003e0b9c04a8be1004e01142ac405380a625c202ecd7f08da047a02acd17057616fa029c96512de259c054842c8097) (ReplayFast.packedGroup 5 0xc744b783f3004e24a427f886504aa0a14002801b184a009458f8217171e03cc1ed80d10d2e32cc0138cc70ca20ffc02d8973016e084c17a8963116e16d42098913013225c40948429063a34fc6c8896f04aa09cc142832b06660b4c167862b04d609b41a58bf70b2a12042f68449005635fc019835711d6008c0d481df003e07bc0f481f106ce20040164033803625c418e80990252095416982cf00560b14139896300b625cc21480e701d61d941ce400585a60b3c3c8826b04da082c002834b06ae207c0338395096203dc23987c6805f345c1c082bb050a331c1ff826b04da1944009834b17ee165424085ed003a045c681402d9a060042015c97112de0fcc1a1806d06da0e7a00fc963013204a421481df0bde0de42e28503003d009e04c805b020e10b41ab8006804b0c7407f401f92c622dc137849f0855001e4b98929000d004600884f10cca062400cc4a5010e006200ec2bb1a2e112402a860b046a199468f8607002d006600c801d01b9005e2a78509002e03640358019003e05dc2d2401185760042010c965042e0a6200fcdab0d6100766d4806e803336a435840179b6601e200ac2b10101004e35384d88023105c26d400f895611b2004c2250161001e4b9866b06f900164b989290cd60022000c00112cd000e6d08da30bc60722000c00312de0b444b182a30001000e4b8896f12ca0fcc094896d12e200040fd84cb0c5d00060018001000a0662001c971000e004c001897312de259402c800e800f0004002800704da09ac1d3400792ca00044b38003002625bc4b9800f0e0e11e4489800707e6066c0f386570299001e00080050332004c4b38455000e004c0018973001f010c4b1400792e625944b7836f12e2044c1f980070f22195c0f38014800f25944b7897102260fcc002800100220d4c003865704da0e9a003c011000200e44b9800712ce244c007401592ce244c00980030a3a0a6c1d885ad093604143c98082801f25bc002801312ce000c383800103361474007865d06150046000800512de25944b882d904da09ac1d3400f92ca25c40e781970dd6012c336400792e6259c4b28013000625bc48984f712e2044c1f9800501ea1c1c000819b0416081c1ab8873077a0e4c1d9858b0cba01f420082490eca06dc42f80f0800b004c4b3845512e2259c4b48001000a25bc0018707001e066c0038277002203ec1a2847480232594002896f12ce000c38384790aba15244b480130492281c01580d4801f25944b7801300060004002896912ce1c1c0cd84f708f215242ae800f0b1611940038184801f00044b3800312d2001413b896f0e0e259423c85490aba)) (q (ReplayFast.packedGroup 4 0x7c1328cc707fe32cc00d8c250826009458f821704d609b41a58bf70016084c26a879100b625cc4898099025210a469f896f07e636445f08005011e0dbc02b84bd038635fc0d482110d2e19440038d17057609541398013065613c40088357087a0ecc01183dd11c60d9c14880190c1601541c78d030ffe1fec08080be802300144b8801f04ca331c659801b184a09ac136834b004a2c7c10b8be1011e070c34b865107fe104c5fb800b0426135400382bb1a2e004c00885ed090216540108ba4802325bc1b78d7f1a7e13c44b8809904aa0cac139801b00ae084409484bd063a0fcc6c8805b12e6112400e80551a06182c3b080190aae36846d18367076a0edc1ee8163006210f4154861b07120e1c034400f92d218e406681970a260a12003c971003e09946638cb300363094135826d0696009458f821717c2023c0e186970ca20ffc2098bf700b625cc4948099025210a43c88ba50042165424085ed0892001402b81a90522150c0c084ff12de0fdc432836f1afe002c10984d51a7e0fcc6c8825505a60b3c1ca8357000e03ac40f8d030f8e003c008401f81320c7414240059966006c6128025163e085c5c780f3016e084c1ed89630826016c04c8971063a34fc6c88be101a21a5c17a802f17c2016c4b98913003602644b881290852) (q (ReplayFast.packedGroup 2 0x16c4b984131a0230940038d7f00161f7c146800d1a2e00a44b18b91198e022c313818d07fe2c7c5fb808f028e03cc09885950d2e002424084b50bda005433284f11a3e01fc3058d910005002e00284ee800f00144b68165022e258a001c0190006005a002c9710252006c18e8099001e25c400f825b12e2) (ReplayFast.packedGroup 1 0x259c000896512e2000c4b4801b025202640668639032e144c10381df016a0a12001c9710b1a25bc69f8971000a25b4659801b17c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4600400a00000004000a000000004000000088000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4600400a00000004000a000000004000000088000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600400a00000004000a000000004000000088000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 91, 122, 157, 159, 174, 205, 207, 218, 229, 230, 234] 0x4600400a00000004000a000000004000000088000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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

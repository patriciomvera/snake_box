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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74a23bc9690d7228dc35844758e2a259a239c12102c207da238c639145218ea237c7cd0f9e25fa236c54f14361532235c9630c1228a4303446990ae217c4b6827d0615118e60681c1181d11863e08a410f7d117e4b186070f520594212445d8ec224444494401880225b222cc39b13b20e7222bc21f08b111560fb84250ed21f1a032c06509da25b2229c3f307ea18e2228c963093e1924308444f92d224a43574443840a19dc2d485a288770bac17381f288731b1c212c7d10f9607da204c49f0fa21eaa203c345083110161a884038882103a1fec83107f90a561498295037d10060c0880907fb20d40fb43ed8882110c35a43e5888a103a1f1c40f07930a4414781be877725a40de89bd037106064b68805030220221dcc4250d2109ee13f827b037d0a1612d8284872f3864714425184a231c21c2c25118dd0dfe1288c6c86f30944635437784a231a2112c22516fd0dce1128b7c86df08945bd4367844a2de21b2c22516ed08ce1198b7086c708cc5b7436184662db219fc23316d50cf61198b68846f08dc5a94321846e2d4217fc237169d0bf611b8b4c85ef08dc5a542f180162d0a177c24b15e10b8e1258aee85ab092c57642cd84962baa163c0bd159d09161228abe8573091455e4247848e2ac2126c247155d08c6550824d04622a4a15ac24d151d0a964b08770854725842e140fb92be03ea14dc7e9066a0c22142c31906150a0e3218a0d0c8109c614581be84ab19142d7860e84a331940008c6684932b1c564823d89d6259a03bc50100ee25a211bcb47040a2d22119cb6516ce03e62e0896901f225ba115cb55136e2d5a114cb811706047608e89630bcd08965b9821716e902fe59a8b3313622c2a05cc0b9163d002e0058b2f163e088c005823504962cbc05f8ae115e22c0c005824b017a2cbc05f8b31162e2c645858aff15de094456f422395ea26bc57b40bf963e2b5c4d08ad88017095405f824b15e608d4572824915aa09145628229044a08ac11982370446002c7138e2514a9002e0058a628447088c5384237846e29ea119c233151108ae1158a98844b08945544229847a2ada05fc24b046a02f41228247160e2c2457b8af115c22b8c56c8ad1157e2ac4138823104522a445498a8d150202fc53f42719542159c54e4255849608d405e8b1b163a2c2c1278b0315e22b8c128cacf158e266c564424f96162bd44d48af6849b093453e81f914fd09361148a8084972b9c10a8ae8846b02f41248ad2817b092c1268235046208a45518aa5153a2a445498a8d150202f453f424d848e2aca125c245158109261248247047a2ad2124c2451585091e55580031559091655c8201157508f61128235154d08961158225152d08ae119822b150d08ce11b823314f108de11b823d1c4a388c529423d8016298211bc22314dd08d61128231152908961158225150908ae119822b14ed08ce11982351c46388452842358016297a119c22314d908c6112822915050896115822514e908ae11582311c42387c527423180162972115c22314d508a61128a73045208ac70e8e1b149508ae0058a588453088c5334225844a08a470f8e1d149908a60058a5a844b29a4111c95f14c9002e4ad8a5680130024501800a84430024500800a843f00244ff800a843b00244fe800a843700244f8800a800f00244e9800a800b00144c78006842f00144c68006842b00144c58006800700144c48006800300044c38002840b00044c28002840300044c1800283f300044c0800283ef25844ae897a83e7257c4ad897883a725744b08976837f256c4af8974836b002c4ac8008835f253c00541ad929a002a0d5c949001506a64a3800a834f24cc00541938f12001a0c6c787000d061e3c2800683071e0c00341818f02001a0bfc77d000d05f63bd800682f71de400341798eee001a0b6c74b000505ae3a4800282d3177c00341678bba001a0b2c5db000d058e2ec800682c3175c00341598baa001a0a5c5d3000d050e2e88006827f173c003413d8b9a001a09dc5a1000504de2cf8002826b1664001412f8b2e000a095c515000d049e289800682431444003410d8a1e001a085c50d000d04262858006820f142400341058a0e001a081c505000d0406281800681ff134c00140f789a2000a076c4cf000503ae266800281d3132400340e5898e001a06cc4c5000d035e261800681ab130400340d3897e001a068c4bd000d033e25d8006819b12e400340c98912000a05fc487000502f62428002816f001c24180048163001c2408004815f001c23f8004815b001c23e80048157001c23d80048113001c23c8004810f000c23b8000810b000c23a80008107000c23980008103000c238800080ff000c237800080fb000c236800080f70024235800a80f30024234800a80cf1184004405d88be002202bc4570011015622a800880a7114c004405188a20022027c24f0009013611080088097087c0044049843a0022023c10700090116081800480870404002404181fe001201fc0d5000100e60688000806f01fc002402980f20012013c0530001009602780008047013400040218092001200fc04700090076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25b237dc0010e991196002878a8443088423246f9842a145a37bc80712d903ee07c80fa844f000411346f5901225b2265c00309950d0610280da857f0afc4b6421b84360d0215ec2bd12d91bbe1008058805707e40154253800a094a1cfc39f12dd0e761ce896e87370e6c4b7415582aa258a0a7c14f12c505460a8896282a7054c4b143cb879625c21e2c3c512e10f1e1e389708b4708142d141b7836e25a20dcc1b912d106ee0dd8968879b0f344b8460d8c1a258a303c60712c5183e30789628c1318244b146c98442252a26ac8fd12e51296480897288ef23e44b944678d22259a208c8ff12e50ebe47d8972875710444b942ff8402135216ac00908cd091e1d583af12f9088e4b486bf08ed00d601a84a512c5023e17f808f167a2ccc2c18b34811f1b2416a8b1f04460b5458f86c9011e091c5888af9059a189412482b9049a196c15a8a8b13262a32111cb0b161e088c123408f95ea023c57b4269841207920a6c14d12c5098e1318269037d08d64b7844b12de03d411a46ed814202740df46e78e0e13a42a94325864a0c32326cbb90c9a2eea371c34f037d1b560048466891f07e43c784b3091d1b361e589708cb7196c54f42d585aa2c9a318c6311bd91b2e3188dea8d930b54594424984922b2a312c62515b51b1e4b6876110b2201235cc97107b20d0c1e246af92ce139c356c9670d821a52355c96d064a1d8440646a9981a1b1460746a792e20f641fa83430795100e4b3897f08061b0c34a46a39a5620dc696469f89461eb234bc657032207dc00281f28d1f312c1068c488d0f306c60e8c0d181e30044e88bf88cf7336c3e98cdc8ccb1abc4b446638612269c18843f587ea25ba330c241073d197e07a839c8cbb0fcc1cc45fb873a27641cd455b89ce2164296c4250bf607da201c90f121225fa1ffc273061d0f0e18789db06110e661e589dd07850cb6201897285e3112c0d942e9862a0cb418842e392d213fc227420d841a1ce44b442c783d60772127c1a3034206fa125c4ff0ad908de1cc896e846b0ffc2dd423383f2123a115c9670d32289434a422592ce244c05ec5ad0d2102e617482e512f9002e115865d044a08cc1228b63046e0b8c163800b017a08d41258b4316662d1457a824f01722bdc59a852d159102e65678ae301722bdc59a855b15b102e65788adf15de2c1458b80b916550b1e1638aff05e202fc58942e385e202fc1718b17165a002c5a2465d84522e32115cba1173e19745c7822b172119761228b5f06c60dcc190c22917150916190865d05aa2cb412282e3163119765a082d5164e2c7c59f8b3513662cca16ac245162a2c4c127824784622bea122c231058e2c02118c2d50cba197c12282470cb608c232fc249159919763128adc8cb72a6c25b8a9c800f315c0038c588c97325c0028c988c8f32943c88ca68c83356c4348d5c8c6f36fc45c8dbc8c6337a42cf8de68c5b38241108e0a85df38440048e1285c70b1c58282ef0c4a08d457042c785c618b412482c68c5b189456f462b991625bc1218c88836706cc4b4462992ce244c2da86908c4b2b5c03b8ad88c2b33546748ceb19b6337466789e3198d182e4b989130cd6240211dc23b04c6089a2ffc17f02f222422fdc75b0f5d17de3d487af093e05e40fb45f58b3e235c20b45ed8d821afc21245e792ce16d44b389130e2e1a5a2efc4e30d35177634b89668b9b25b4273884f0b99176e28d8495091d172e2e5886b0ee9176607c80770d5206ca2ebc59d0a33146428d81d28bab259c48a86928ba736841d68da28ba305f40bc85cc8b9f259c0a1813d0d2503a631e813f01d207da2e6c96d0b8a291440545c9820e049c2b745c78b821b2423745c5900625b22e1c68f12cd04fe31c813f0c79170636686d108490a1e39a85bf0c7109c61438270837b06f44b44413882625ca2ddc2410729168609e81590c75167e48e89668b3b15c42c9859b8afa07da2ccc97107be045c1e243a781e606ca1d2c3a5074e07ca04ac091012a06fa2cbc3d307ba25f22cac7d90fb607da2c9c571020615b22c7c80512d91636211834b0831162e424884f03ed0f6e1ed89708b1325c41e589e10789159e107810f03bd158e1cf89bb0731158611c82f505b1071e60681c7181d157626f854e8a6b37bc2268df08a5f10943d44525977e2f5228ac4f30d69144e50585768a23259c274896c8a1f25c41a883f10a091436406896c89930d14264450b92e20d44284c3f30a09120649184808a0f25c41e189f5078d14161e18970843b374410e8dd28a0727340ee45019a560bb469644f183ee1d6c40644ef91fa28e448144ed861a279c18444eb99fe344a26dcd67043635a2266cdf309991366144830889af0d4420744d393d21052268c6b912d1133e3f78308843f087c6fe44cd843e37ea15dc2bb12d911ee39a872d0e7a11ec4b444c98846105a0d2c969034a259c35f86b8898f13744b344c592c6182c0ac8608898721a425a84868983146426a44bf90be0c2a15dc2bb13aa0af225ec1f7084a1e343a787aa897736841d48da2897323141e1449b8f9228343e3448d8f4e29043d2421f9bee087c6fc448b896a121223cc7ed08f112263e788b30f51121e2b68a1b0add1216396851d0ad9120e4b484770d5e069c240c92712fd11fe386851d0a9d11f64f5830a88f706640ed44798fd6) (ReplayFast.packedGroup 6 0x222638688889197119c08585dc919315ec2718552918f25b448d86c6917b103c22289689167024c04b81be916306dc4dc81b8914b067c0ce8808911725a435b86b50b7a13cc21248898bc61c02443c963029e26d40aa45098226142243fc3f507e21efa43ec91b12cd21be279857b0af121b624b823290d717c42f781d290c317cc1e24753822e06fa37dc07700ea15b20bdc7530ece1bea074c7bf0f8605ec074485b8bd617a40e9484d893208ca422c4e50af6154a421c89b11321d742d981f6830722640c18892907f17b4212883d8b661a4a41dc7570df520e64b684e70d2a04ac37a480d813220320dec19501b506ee4b481bb134606f2371c34d0dc520de03b84fb05b520ce0168097022200aa113c23f044d13262648972905f25cc222840f033e06740df4823845a089a40dc35b06b206fa40bc16f02e607ca40ac4230831203610381eb021e07922b1c56312dd202e29382fe86530ca442c896c901309ac13681be900f21c443981d2900b19ac4b3480390e21fde3b686fa8fe734dc69c85011a3e340468547f192de0e8c21a839e8fdf25bc22580f307291fa66c08d9286f335dc6a983788f0334bc6a04777857234823bacd071a411dce6838d1a8ee3338467b4007800e332a3a8ccb719950dde65b8cd086c30ddc1b0464786ee191a3a7cc1318511d366098c2e8e930d945fe474797ce2ff23a2cbe718050cf619e8bd4812302445d74743972a2eba3a0c09117511cfe5ca8ba88c570cfc3bb8d30867f0ae43ba8d1c85730ae43b88d0885730ae43a88cf885730ae43a78ce28573001c3a68ccc800f18ac15c833f000e31ea315c62b19710ae634b82b90e92310234bc6370e8e30aa31bc6310e8a3052318c3650e862ffa1b2c3650e822fa21b2c33d0e7e2f5a19ec22906ca2f02114c091067a2eaa048c2f704522e5a02cc2010122017c0cb80588c5b193c0c4869689831fb426e82010cf213ec260445b928a1dca216c45b085908c61188780849b08c4591824d0c6e2cea17bc23105ee18b4592421d843a18c23bdc21d0ef5196e32d877a8fc7367c6d747db9b3a36ba3eccd9f1b591f5e6ce8dac8fab35f46c647bd9afa362a3ddcd4b07091ee66948d3c8f6f349c69e47b59a5234ea3d9cd271a751ec667f8d148f3f335c676479d99b233b23cdccd919dd1e661b78cc28e971d2c6614251986a09423cbcc3704a11e2e6058c1e8f13302460f4787981630823c2cbdd17e50ad615a8bcc8f070ad45e5400b9796002c5da478196460bda118c78104622bf23c0caf916210bbe70082ee8eff37fc17743739c0238121b1cdff1c09023e0478bb28643023c5d842b5811e002c5db4245856a2e62047c77f06420dcc1b1808f048a2d823bfc2b517391df615a8b9a85df380c177421f9bea087a318cde50c611dee6f186308d97378436547799bbe1b2a10ecdbb0439196e6dc821c8c8336dc32d46259b6a18921c2cd5907090dfe6ab837e89b7355426d86411ac1136e26d8d6c8eef34643bacd050ee333d43a8ccdf0e9f33243a6c62b19690dbe642836e8e97321c1b7436799060d9a347cc8106cd0d8663f83608c9731f41b0464798f20cfa315c0070c8e192c63b862b1919192e3258c9a8c8f191c6544251988e094217ecc4505f90b3662182cc86ef30fc15c40078e920ddc0038c3d0d1e3132003c00718b51d26613874798221d165fd874397ca1d065e9873f977a0d965d3833d84522e4a17bcb39049908a631b822906ca0cf45ac8b3705ed08a61148b848c6f2c84316caf9161909265468248872f2a2c12442ef872e0bbc3168e0e85df0bbc70b4397872e18dc3168e0c8c6f0bbc70a421d843a373c31b8dc4843b08746ec465b8cb6373431b8dc28cb708746eb46258c4a372c31b8dc08c4b08746ea4385870a19046b2438589b635c21bfc37f0c82358a1bfc4db1add0de61bc86411abd0de626d8d6a86df0dbc1bc862b19290de63258ca286df191c658436786ce0dbc3158c9286df192c65043678c8e32ba1b0c36106ce18ac64843678c96327a1b0c64719590cfe19f83610c56323a1b0c64b19390cfe3238caa84a3094419f868f18a90cfe0038c6285fb0e1417e868f18a50bf60038c60859b0dfc166868f18a10b360038c5e85730de415c868f189d0ae60038c5c856b0ad41b7808f16ba0d8215ac229171109361268367067e0bf45ad424d84522e1a124c2cd0c4a092415c824d056a196a2dbc5b712cd0d5e1ab896e8e7b371c1fa8dc88b9721cc2d686770b450f8e21281f70f5a05e43e242a381f2090c15185cb054903be4b9843f07c5036e102812501de036a39cc11b058d1aae18e86aa8cc325bc21f86608e6721a4187423b800208ea1a4c2050692038406d441792e609dc21184168e63028c0ca8209026207922edc1f90bb51cbe100807300b11cae100805f04f20162091c205024603c406d455d8a421572391c86909b11c7e10084c0834b06640d2425584aa258a202c40512e51c7659a858316650e661cc89708e1f0b744ec82de8e170b844cf82da8da307744e281e08a2f139c10a86d11096145a004c73b0012230c43389548dff105c4b94415882a25ca207c40f12e51bf620b8972872b0e544b746b78d6e25a2359c6b312d11a5634a89668d271a4c4b346998d32259a35ac6b512d11ac635889688c2318444b142b7856e))) (q (ReplayFast.packedGroup 6 0x1f1c1f9824307960f741e9897d086a01442b1803f00aa2804404424792de261468b896303d602644b8811b03be07f40bb899d061e0cd458f8333065630e45c886b904b60e8c135826d17c2259c1278ddb04ca19ec6598cc70ab614d439e8db313ba2bd46b98d3f19e630941f983cb07b20f741e98d7f12fa22e421a89a10a02263405c824712d21aa45fb8bd113a616cc6c88b57048a1e0c05f808f0f0a1d0c5e3878917862f6c1288bd917de1e645f58c050f3e300460d8c17186230b417e82cd0d1e192c65f8cbb0c2a333c67e8ce50f6233ec3d98d111295091e123825b12d2215c3b087a70a5a151c35742479406258c4b482150d8213cc26880f9073a091c02983b30762205c15f81f30eca00c449c8890940710940fb89ff0eba15243d549a192ce096c4b689a112da25a44b386bf0b6613a42ea49a190ae25b44d088e49403009c16d49ff884a07dc3ae87ae9343139c296499d863a25b44b384e90d8d26164b886b904ca156c4c5899d134114d629a896e8d73259c4b489710132198c185886906620c744b68329130a0264185831f06520c744b6896912e2046c28283c507ea1d8436388b90f5e139c21286b912dd26164b189e1124a2614469896e930b12d44ff842503ee261424d49ff8b7a2602492c31f10d224923b1c7630f5d27f61fa87c293ef25b445b85b50ec21b1c22e87a709c2126440349f58882106212ac9630c8a16bc12a8a090c210f6e25a896703e2258c2d78975028618ec46283cb07b6128430349f38202041412649f18c8a25d40a1828293d706c402c40ed9132201c07680eb0ad927a61e8897c92b3081c4ac4105820a04842b749e78c8a07da161c2c30582158a4a5cd230f7634dc4a54101821204042b749e192ce1b04273824c885310a411049df9a16145668f8d32849b259c3498a210d2908c64b484250bda145205fc231017e09324bcc1eb12f2259a4eec397006a09224edccbb199d276627c81d293ab259c35f85af0e2a17724e9cda1115a368a0bbcbb902ee2eea17dcd2b05f634b24e3c96712c607c44ba85af02ca183a4e2cd831b2927064b3896d0216139c2ea49bf86c61dfa4ddcbb90cae2eea4dccbe317d5088e1118968936f25f417c870e8d7325c446985bd096a168431d898102ce258c35c811b078a1d8445c8890936b1384403458b9a56162c696410b8256042c37a49b392d216f426881650c7526c6286810d0b1d265611f8394844716f4111498b92d2156c04c892912e226544c58966932b0c3c43482d3059e0b8c49984ff12ce03e435a86c112a60fd41ca498b863a25b448a8995131526be0ca8197037d26a60ff81de8bf71d8445c80d680a325bc2fd80510729269e3e18a3f0f89268643287d109561f0a4cfc4ab0f8526761718634933716a40e9499983d6043c0ef476f89560b8c3e380f90ede0e524cbc4b90c75265649989689327259c35f897493232ee43278bba931f25bc6c884bb0fae36646d48944931b31cc3b28c748747353c1948d5087430e8c1d0498b863a0ca420049898ec222724aac1ef03d225f22d2c5a50b4524ce49484ff05c6050c35a455b92e626244b980990ab60cc4499455b92e625540d181a10ab602644b888090cc60c2c43489249313103c21f896e93071ee43f987bb1297351c3de837f12951b0e35e86c28ab702642ad8331061209944b8455b8132156c18f830b04b625c22adc9730ab6103c21f896e92ef07dc296875b0ec728243d6455b92e602640d081a312ee25c4404866306160c74194855b0b3e1bf421f896e8ab725b40d181a112e220244b38983118a12e41e6896f023604cc4b1824f117e089c2ad8762930f21a425a87c2930b1d6c0be850c930721a419a84b50f861094273897b8b921bd24bbc9730332259c47e89770bea25ec4b949818c8a190c31d811d09711ae64b8811b0d7125ee0cc896912ce1afc2d985dd0a861a4a4bcc5b512c525de21f896e92eb259c0f881eb0bba16bc4b1496b8b46074a4b2c1630bb91b0e361897e92c3348c69b405b80b61bba4afcd371a8d25764b88265119d256e10789598252076a492c329060224924abc3f1079900f601e883292ab026418f830b04ba095c1274953884a07dc3b487c892a30c74185494f8eba1eaa4a6c60901aa183a3b1c7630b1d252e3eb8d7b128a25266c389479b3236a24a2c65b0c82087c3bc8363099a1dfa1d0c3a112f9250636081f6927316dc0aa493781f20e5249ac6c10df124ce184826184ce09841274931861e277c185492f92e21ce44b1849f116e16d4324860d08d604740f881dc925b17842f281d292572fac60049258fa20224055849b095a1f0c4b888c509720f3408d8963117e17da490c7a914761eaa48fc4e105fd234e4b883f311a5247636086b4923316bc233490d8d8213dc35a490990ca13fc25a856c9207137417f490181320c7418748ff9126058c44d41e183b627040f048fd92d216f447dc6bf0d6d13c63b080d78f4e035c3d7440192da10041fe84e709e123e624e857d0aa923d64b8811b0b1325c41ec858891d315ec27a8572834b06640d2896891cb25b43b0891b0b1d233e467897091bf128445b87a687d30fa41e748dd90ae128446a48db8afa11ca46ac4e90e2a153a469c97102521412468c1e903fa077a467c12907f61412466c1e903f607820d2c5bd0349) (q (ReplayFast.packedGroup 6 0x25cc21f84c88d7322b445581f68c2b1f1409f84248bff08e4173870a8bf70c7418945cf8eae224a2c3c90d12d11616016802a81a3034406c856e8ac715cc067856c8ab7259c2d9869302d222522a4c57d093a23e42a1ca0f0aa1116e4b484f31239115e2bf858112fd10c62bd84f30aed109e1528a0f05a10f6e0fb84ab0b390f462bd84f30ae50e861f983ce86c31eb43d784a311720532180c4f90e3d0b464b386bf10790a964b386bf0b661772085c963116e16d423541058e261c6423740ed89461284015811912c502ce38d871503be043c4b1406588ce058434a406192ce1c5448c405f92ce25a42e788fa807f13fc243400b8ab6002c4898966801702644b8800b00ca1ce44b182a504b602cc098811d10121cbc02f806112da00fc3e8849f116e248201fc0990e72258c126825b12b2091c076824d10d20cd425a8105060225b401f842503ee28ec24d817d0ded03b618783290302042c25a830103ed02ce4b882a50132002c0328959119a1ce42ad81db03ba259c497896f12e2091c10484b512c6112c076844b12e2091c25a896703de07c4105825b12c60264059844b041212d44b8896310d20cac4f982d112c6082425a886913e607bc105897104b60f2c45f836112c619144e383db0bca15221b0c42503ee126c490876b09320e7c1d08548816724041878317065202cc4fb88390e5e0e8401f88090c8a25d407981430c760fd41ce40ed92da240443489f305a225c44b183cb117e082425a886913e60d844348209096a259c0f889630c8a27c44ba85af07b617940b480ed08cd0d8621281f709361dac3f7839513d62022180c6450b9e190a168c86907ea158c0748425145225d415fc1430c750a9604c8971001601944ac88cd0e72258c123866306160d84434833506560ccc18f831d064625b425a832908b600fc322898101f204f40a1814b12de112c4ba81dd023a03a41fa83cd072a0e7445f82430742183444887a1093501962ad80651226259a032c5430016156c032896f12e2026439c896304b6127c12387d1054a25c412d87d101321ce44b188690ac612ac3e38243057e25c412d87d1093e22dc49042bf92da0afc0948131023a2024324872b0c860b4449b42bf92e2026439c8963093e1f440ee86cd03e222fc3d485450c510a96480896d116e2482032c9710132002c39c896312d20194094811d00a2150c12d82a512e20194094809900161ce44b185430262202408e825b12d20cd425a82c1096a21a44b182bf096a27cc42b803e857f25b43958077090d0a96480830f12da0ca44f0803e80cb25c42a1825b12d20264005873912c60774213896f001602640ee896912e21ce44b18993048e150c2ad8869066a01944b8825b048e264c0f886af084a158c4c9897103e21abc2128333065607a40f786cd117e248424c854907420f444aa8435057d0196152830106660cac4348967132607c44b886cd117e01944bc85e7119617b424d85ff03ed106e218841a884f264c0f8809912020c3c4b683290d5e00fa032c96d12ce07a40f783a107a2255405c8435084e0aec22b80650d8a09322b1c3f5130d106e20d84188a93259c0f889790c5226d422e45438132156c185831d12da1ae448a89668a6b161c2c2897e88b704044bd400b92e2091c2ad8099001627340ca819712ce2024331830b10d20cd418f831d12da0ca448a83b112c60d8429a8129023a04cc4d784b513e603a401f83f5130225bc07c845a8a6b02d40ef400b8ab6002c489896688b7112c4ca43b183d6046c0ef43a392e2046c1b3c3d907890d8604c8663124a0c2a123c26503570cc4331400b801606ac24f87d1095619242be84ca835725c435c8265001625a412d809903560c3c4348335048e04a408e84b5094227cc160842503ee126c0bc88b70f550b0632285bd0c850afe4b385e706f61b1422b82c10fe1091e4b886b904ca002c0d58099061e0cd4434824713aa25a2123c2a5066a21a44b883cb117e091c12d842503ee1d7425087aa854b0fd44c384b513e61092141c425129e07da123c9f3096906ae4b886b90016259c12d8969063a0ca44b689e1007e16bc35f87150bb9014632285bd050500fe2128976801725c435c826b04da096c12782650ab602644b1811b133a0c3c434896f001602ac05680030fa2091c4c3849b0796230c12188b9057e01441b0803f089a135420881ab127e05b44a1845b05490d8624e87a880a325b442b85fa801725c435c826504d609b404c899d00a2258c0f5811b049e30944c5897104ca0c3c19a84b510d22e444b18ddb04b632cc4b48cf30762345c5d1830f066a2c7c61c896912ce1aa41d18be10cf6331c29a8bf712e21cf46d989dd15ea35cc5e88d3f0d7e26446c8800b0f0a1e241288361096a0fd42d086930a8617721b0c3cb07b235fc4e985b316ae091405f8321175a1cfc5e38bc30a4a2f6c5ec874717de2fac3a78c051802306c60b8c31185a0bf4166874b06ce0d843cf8cbf197618546678cfd19ca1ec402a43b1848e0f2c45c83b109e6121a1d8c25b084a07dc4ff875d0a921eaa01fc395073e00fc02088090876280215fc86905a61dba123c335096a21a44b483f5130e1094279848680ab33ec6888d231305014604c899d061e0ccc195886912c607ac4b8811b03be1ae413281fd130a091c3e884ab12de) (ReplayFast.packedGroup 6 0x2a9e04c81eb0a052a9610684b50c79140e28181de954701940fb4aa18e5214742b94a9f9a6634d43518d170ee5237e3ab88de8ffb1ff44494a8d813211f253cc4e50af615524e8c35306aa261a4d5c865007d1e2e0ee89ab03c51e1e3c58787181a303c6028bf913a22fda41fc91311251ef64b38913119504262a881090a9d112641f8966870b0e14224464b870a1ef2166c2cd0c950c861908bc68fab023c5e4444988921f52347c4491b11136e26d8d2f1a890dbe347898d06de33124eac68f1981271e3478cbe89b7136c4ea437f9a920dfa4c3c0a514f11c6e38d8966915b0214456497983d6271a41cc83912cd039e42b8a8c81bb037407341f183d607c44bc860e930b02ac4c24919923225c2499c1eb03e225e43044427884e259a45ec93312d102ce38380b28e430cc44c3457f8a3a1c842bf85708a1314244b848038ce625cc33a866711791fae3f5880294ab19c4270880a868f0d1c11f88228cbf25bc220865e8857167c21545db895e176a247c499091d08ee6d08da30ba62952116c34d04ea08b411d46f58dea25b254ec197014a0a2c3974a9b8b3e236420947438efa1d0a54cc20d0e52077a332c66512d12a5e1048968952b028c1874a9386a60d540df4a918ce60eba547c0d303ed2a362748a88951712743d64a898ec2246c4074a878b52119a542c96709d22a0e38a862895030f5c1e24a7f9a8e0dfa53ec4b50c7129ee39380e88b4716fc2d14a79814e06fa2d1c5ad0b4518fe324863e8c870364067864294ef08340f045a58b72169253ac19913e928be4b38a2f08cd1c5e4b387170b6a28bc3b5409f8136027c0df4a738ec2237a3ddc7bb0f7929c6114833d0a4a05dc5d14a6f9a6629b64ea8d4309b5228e4518da2916322c44b44a058aa628142aa49e78c92279a535c3f312dd29a60b381f68fe335fc6c18d9b0fc6196c10f87f1099a1de449bc9370c8127b6691895f92be0dfa4f1ccdb13c633723c0c78106f110564b983ab13da1052533c4b50f85299635a8a270d65298e33484fd1205046608a8119037d28be51785c2809f013c0f94a6192d22fdc3548a5f9802305a497c963094224ba52ec0a5101125263208449129127a6489889a838f071c231897c87ab0f544f44687983a1a1c5fb8c0094b709dc222858c94b3027c0154a5786a6089a52ac3b312f9123e2f2848e8bb717942ed43a792d2112c1d34a53981a1b3c6074a5192c607ac0a74a4f80e21bba526c4491b0d292e4b783f3072928de4b783f3073928d61da896e93af0b744eb82da81c703840718894845f08bc0f94a3180ea0b72516c70712cd28ae38384e90a9d28a635c800303e5241633989151209289600182f503e5288e48a8466831f232c35c418b8316063c05c45cf83a6201c2e74a15942a259a510c96701c6244c2334a1d8b6e054250ac6730c51039e0738117068124c618e8281126119b63d780d7030e07da0cdc66d033625a2509c099076128464b9819907c9283642b885f12da09cc18845fb84e6026419885fa94072ee45dd8189032207ca500c07505ad166e2bd859a80870534021814e93ef15c450a857493e303e411b49eb896a15c24a2c0e706811cae039872a909b09ec4a845eb8a5217ac258884c842f085c0fb48ad900e20ea41ec85310ba25fa1cbc3971b361f8c49b894480ab0e5c41e88ad19d633f46728054931f0e5c4c749df872e25123ddc83d0f750de6456883d06f118961cb862489b720f426d477d8e7a1df2323c98d0c8d192e4c6864a8c6f1cf41248637185d1a3e4c6868e8f3326343cc43218e7a0c82122c73d04890246124873d0121023e39e808e857309244c6873d0572346a003c2490e7a263400347498e7a09243a446318e7a0924318433f8492263439e833e8e83092439e87408d2f1cf4124869693bb092439e863718510cf639e8249067908a639e824904510bde39e824905ed02fe39e8249017d0d9639e824906ca300a3c2c2b50f091dde39e898d04921dda32dc3970cb508761cb821c8ef70e5c3bd4641872e19023eac8ad0fa91ef645687bc86ff20f41bf4385907a35341c249d5915a35e2224c8ad1af50cee290852303a50b5642e86c8843311241f7833b04320b524dac0f3068126860df8271133b08fc16b401f829a007c0a9499992da074c4bd87550b1d26560988133037d262e3438be117d5261605684a90b391b3e36986cf03ed260e19883089303259c33386f78d8208aa121c24312dd1bd637b8a3b0de925ee3f287e703a50aee4b6827308760aea4bbc20d0e6a06e212bc25704ba06fa1ffc31d07fd25d64b6831d0575255659a85831665253e57a851f15ed252e4b68d030a02277a4a1c72d0c8524fe0948939840e078a49bcdab1b223652497c7150c1124966d086b91b452476124873d04521494326491987be046c486c3c513f20f1a358c21f0ef213343f846658d6228bc33248fb8f1a1e3c0e9466d8cda259a466c3b712dd11f612d831f061b11f418647a18e0a259a3c1c86909d90ad639e8783119a2e8c45f87a10569233619082b4917f05dc5c748ad92e235cc1ab8d748e7b2d542db8b56872f1cf44b842498492128c1cb483d9aa2217c6a747f19c0e0bba3d0c245011d083e045820f13311dbe3268b908ed707c44bc84668e9702644a840ff92da139c42785c481ef03fc07b856c8e3f)))) (q (q (ReplayFast.packedGroup 6 0x2e8c3fb40d381a6154a5a6c66b12cd2d2e4b384e9044902f6274891b017913f64b9843f044e093c20742ff89fa0bfa5a2c869066a0f6a3fbc74116891d663ac87f68b8f13a42e34b4990ae1d843d34b4790d21c3a55dc967123613a42d980650baa1c6c3838abb057d1de610e86cb0ef10bd669582f51a592d16292876f06f10f6e1e883da968702b41ed4a259a5634b417d8a250b150c0626f830096831d842c74b3f8e36078a58ec17f0f9106ee4b380ab016e04fc10681e303761c6c2e1464f8c9e195c0fb4a178e5a2c72505c0b1015e166c2bb8a0b07a112a62cd89850952285c2bb4b3d981a305a067c0cf01b218f259dc921093a14b259cc85712ce13a4236849d00ca259458c875b0f9205f44074b1b84e60a12589c5a1057e170a2e8c5d10f910afe0b282be956321a437d4983851a260a538c85713312816502855509460532534c6770cf226624dfc1e703f6078a003c0070ee126a625a82868f931f1450587c8931f246c213486d896221b2334c669060107f60f381fd03bd26360f389a8929f1e0412487d58a0234023bcc21f099a26fa39ec779099918ae27488dd11ca05321cbcb1b0d1e0e5c4c78a6886f32c4c4a78a7084932ac44a78b130faa0de44c682490e7a18ac6a047f196361fc259bcb1b072d01565588b1b00a92476589894f1239277e58d89de8ee32ac43b84637929e2c4c31b47b195621ec2275cab109d502464a7809085732ac44a78b130faa0ae2003c94f1626001a3a4c94f16261d22318c94f162618c219fcab11626253c3ea833e8e83253c3a04697929e2c4c34b49dd929e2c4c4ee433d929e2c4c19e4229929e08a205fc94f017d1496589852486cb2c4c4a783648f0b2c4c3c242b596260ad45ee8bf48eef2ac4589894f0faa1dda10fcb1b043d133658d84cc966b2ac467d4b3396262f6a598cb1317b12cbe5588cfc94c70cac18848e590ae128c2a745c790ae23922b9c7290b36144e289857288df0cec53144398b8e10e42374b2d92e61bf44e783aa9657153c2958308965314742cd8558935b0c2c4d68310964f06042394b258672028c18449418d7e2502591c0e1068100be017803a96430cd426c4b1d8a3a219447483da8d632c6c3bd86b0959726bc40646b99596085435c4a4b8896292a21ac5ad107d05c621a844702e11d363a3837d8e9a0b321bdc0f90c710ade1bd837d056d278e4f18cc6963725bc6f7844d1be11a1e60386869633259c3e587d1084a266e2718965962e1b9a380c86b0e5a1c02373c553140e155a362c16912c901ae03b806b0aed071636281c512d111ce34586e70a9e034c2394495892a266a58bc46708e61a5258ac96d0eb62bfa589cbcf03362f424c5c96917f230144c54b1192e6108c13e83aa95eb215c57a4b0f949a36623a9c11f0ea51d3e3a7864680b301cc13c8058812b06fc04a83c90e5d268e371899507890b7e16f89a305c1070e60681c3181d297e0e28be1181e2fac52f4b0d8412028c0f0408b8412046c0f5808b03c92c2645c83c6960f217c1884b05929e2c7c4aa822885ef253c17b4b0397da30045604b01938e334a57fc96d10ae13a42e24afd863a2bee046830e95f306fc03982d695ef0a7417046718cde19c40e942f792aa0bda57ac4970f592bce1ef83c6940304940968294842f0bd44248216806700d401987ac84a7112c500422f845e10ec12981f295e30bac035870e84a70e9412949e5859a305c616440d881a077216cc2d713ca0b62577c94b14d92bb621d85ff05ba01ac0f94aa38d5a2a8a575c96d09d22baa1a4c0f306910b363ea82cc8c8f1f5432342fd8faa0bf23cbc7d50f2d09463ea8250800f1f5400342418482126a575c96d122a163a574c27305ae0b6c19980b8920f241c22b4ae7829618ea572c3a7032a25a24fec44b00da0b6a10bc21703e51b3e1f889fc83772b9436786bf03752b960fb86cf0d8206ea571c2dd05b621a412187c8815302a4185460592ce13a43024ae1840e076a01dc0a1007600aa484c0a30a3e2422020c96f04821984020839495bf00c40c88a5095bb10841104adb8b7e172a56cc895030605a40fb403785c200dc16b4ad7887e11342524ad592e624543ef84d495a71474383870095a31a8c68b49b998361a1c35489b8959f25cc33f893d124e1042566c4250a5a127c4904acb946a23340f9435786ae25c2564c4af155918fe256863e958f1b3c4b34ac592e20f7c08d83c4934b24fc4d28958958712d4396813e958330645f0874694d335fc6c14a29919a28a2307c94d14d2183a484c735121128264b889571386143a308c6111412183a55fc96709c219e42334649895a192431e4a29946a28a255ec4fb0ad92aee10681e2957301fc04185e10b5616fc5554a4b92de03d45254ab78cee19e40e9459599b6165466e4ab580ea0cd416b4ab38b2212742a647d598761c6c61c408f8faa023c4e58bac811f023c5e349cb97722eec4e58ba2956333cc1468cf0955f259c4898466955b148c4364aab900e25aa4a8c27d12a1158e27f85628ceb199c339867512d225cc220827d09ad255e1a88956912b225451e889882eb149c29481d282e305d40b8897c85ff137c17f4a878f220c2a40dc013001e25bc40d844101e608da302c967122a1c5433b8a868c07180c302846695532e443a1896317862f140bb8ba30e7d) (q (ReplayFast.packedGroup 6 0x23ea5f2c2430f911cde33584e910ae1b0435781270baa1c6c2db81dd0a3e281235ac9690cd6046c42b8919078a22e43d78b3b0f9a1f3c2f686af020e212c38c8713020a120439b86b497bf10fc13e8b6917b6068c0d0880897bb19ac07384e912361b0435781070baa14cc48f85ad11f52f6e37e84fd055e029c1864bcd906226ac274891b02362f6c3c8826b04da093c3c5871b145e16cc5e64bdb8236028c4c6827d10ae26b41e282af062a22b42cb849d085e07dc20c819b084d2f361fe8425179912a605584a897b309ac527880897af1c9c3e18a7b084a21841ec8a3097ab23ec435828697a7191c1bf4bd182362a9a5e2c9d519a50f264fc83c507922f125e7c76d10d52866274870700c907d60fa8adc8fc725a42de86bf14310bd62128bcd12a509265d18b9112c60de417a874714da1d3c34787511b321dc43f1824904392f3625689a682770a1c2d6813b112525ae435896a978b22e43d74a318b7a168431d81671129206e2228a308b3313a43838a2e87bf1d1431b40e3833a26d440d8a2901c50f261ef89f9078a166408f83c914ae06fa3bfc66712821a6a1b1c3630efd2ede4c38722967b137c2c746cb8d962cf2067c0cf03ed28662688a1911f92e565308a9e9457215c24b8a2a93f727ec1d540bd92ce19bc38380bc970b02fc39f4b7f99a62db66748ae296d30a245b44625852a0cb2037c06f0ddd08766c28d951b56190410e83630c4a1dfa49cc10f12711fa66698ce90f621ecc3f44b69887e103a5a9ca530e9d26ae25a873513551fa66678ae316fa348c5c242ef92ce2f843548b68843f36146ca8dab0c82087410f82ef0c4b2db43128da51b4e12ec6bf87e8968321ac55542498ee609245db87809583349469b44cd9b4a1332365cbf912d22e543658ac0966701dc2454b2f8a422d4a593cb7f17711fc66d08a291b45193e5dc864f17751a5e34787f11b3212ec6d487e30d2d2ae619884d88d1325b43448b2690db1e3c28d886c8f2f021c3408ab886df1e5c1b7425184a20dba3ccc7970f310dce1288798843f087c1b94363843e0d8a3d8cb2f0f612cc65978d1095c72cbc687432186422cca047c08f16650bf661982fc95bf2f145984a69889a25ba41cc181107111ce3448472812b26bc04a49a3934625c2519ca3314d1275e4eb8ae2952f2d044b642ff8fc20bfa3eec673152d183630689628eb31f743ac408b8332022a525ca4b12dd2b2656f8962954b17c4564495792ae25c2456c3df11721d8424647d5840e2a92334c081115917ae26e86688b8f171c4b645a58bc2169222cc45912dd0d1e3c785ea81bb0d5406e427584ea0d1a323c7d5129512be2578646918f0c744634afd8b26109212ec27d15f9044611e86ee805f0974088802e97970a2457d4b8b982e0df24afcd2512bd18de5c58b02895302b425442cd8c6e0b325e4c7910621251e3eb8946978f0ff407349dd8a4a1d12257cbe113b900fe257803e8ef3190431287789787066458645158a2a0dfa554caa916612cd66738b349783231c57d4bbf92ce16cc44881690d252e2e5d08c16867f259c0c08a6900ca0cfa558cae915622e2a010c02105c127f617589fc977b06fc4d789b4976f26444dd858a976b166c28c8554971327bc1708b8905b52ece03b84c29763231c1874a5f866a030c16b49ef8b8e27bc07346cb8a4a001452f8a02899b0874312821f0d960dcc26682ee975f090c3e4441f87c2107c19181f504412eae27c8a5497531d6c3e587ac974f2504559cab30d852e9622b86e697431aa45fc41559236221c0aa85b711252e7e38d8aae973b2c2c5c88963163e25541bc4b9b866a28c25cacbf9182e2b045ca8a5295f70cd457d4b998d1e36625cbc1e703c903260648554972b26ec29240d381a6153a547c54f151e154a163c099058d2e4e6678b7c971b34ac69682f385e60be44be40b984e602e43874b8b84e602e41704b1d831a2c725c4c07709852e1e3768b20970b34dc6858a7f1a3e0e145378396933b30c417e404f887e06fc1e4899c804300dc010804e97072f0c5984115822a0d2257cc27115f12e061db8a2514dd2dfe3168bba96fb339459a4b7b8e7e14925bcc28903552cee42b8b3a96ef049c4074b75866a1bb41e14a4f8dda293a5b9c52517d92dc62928746842f34ac69682fb042d2dbe19a80a30785282e2798a0a96db1b2c2664217909e085a5b5c59b00ee15da1bdc37b036d2da63a3874e96cf347c5b2cce5166a342a5a0c911168108565dc8bbb1406085432740559a2e30144dc8c3105fa271c6008c170f3a334c6168ce9059a2cbc65d87b1199e015254fcc2d05991ac62928bed18011a5e32086b08c571c1c31542f59722258c6998a9f05f60bd43b88a030ea21a5c3234b638fae29344a3c94713bd2cee2128b3a947f12743d4446587fa254c0fb8425147e1d6c23246b99b421ae46d1460d8c8a16c4306428f851e295a3eacd0d1a3e2a7c3ea8d328b8305d40e984b1046510e62e0843896c313ec52a4b5f8ea21dc25aec17d02f214325adc8350de92a464b9891515212d6660681c5181d01260ed804903b92a5e0cd866b152e076a41cc9670e2a018419fc83903ed0926124833f1a2e1a8c3c04b578412028c0ed4b4f89d62d3a5aac0a31641256e051895a87cb0a241f24b538cfa0bfa5a8c5b5145d2d3e3d987ba8fef) (ReplayFast.packedGroup 6 0x376c5f08beb14c22a7c65d8ccf16fa2cc46918d370e8e1d3c3a887710c8e0dfc1c283971a7e29b20c4c27312d2258c2928b9d17722eec19a8af103120644316873515da113422d45838ade09cc4b18971056627e4517456f8b8e259a239c27305520b843858bb305b50ace159896912e2012c4fc8963054a259c38389730cfe13a411586bd155e244435780bd159e215c3b080e708922f9c3d78879116a22bc26a848110822e9a159c2b312cd114e038870e877b215c57542b392e225a4025897307e20fd42e383bd04e60c7448a89b105650ef6139896912e619fc48a87270be20ef45d5866d10d6201c33484d5048611345c443bd84e60c7457d42f385da1c3a159c67f096a1c9c4808afb10d229ec35786e10b250a9612d8ac4854713cc268421b84d604aa0ddca1912cd067e43482dc830b25a439386670fc505b63c883c4827716cc44840cd8fa2269c06687ac826f0a2440d404b92e2012c1f9896e8257093c16341078b5a1772025c971009627e44b7410589f215b2071c91b13d103561be8ba10599032639685ef10d605d455e4097979e1182025c04b12dd019e383822a809b12cc556404b827625c4026896712c625c409d8bd10512012c27388c7179612d4396810700ce2f2c1448bd110060fc41fa8791078209ac13688a5105e27d4154809710d214742c9409789ce0ffc29588b30b2626d443288670b6e288416f85d50e12090c21c87c480cf198c18688690a56164a025c04b12e204ec4b3896317a21c9c1f8828910fa0fd43338b5b07820ef4135826d114a20bc03384e70d82041c2ea85b7136a15ba033c26b04da12d4144882f12c62f444d8887d00ce0a2441789b1088a21f443487270ec2258c4328bab01c621ac143863d0c2a170412181eb006a00dc0b6406794f61f0c2f884250f9e1f343338449054a138438487030db6201c24089048097258c4b8813b17a20fc41f783e7051221f43b083f5009612d414488a513ea09ac136882f0f22258c5e8880307e2111443e876107ea019c14488a513ea09ac136882f0f22258c5e8880307e211141fa8869012e0aa412e83ff0a561cb4432818505ba090c03b86150cd2247c435409790d2219414488a504d609b441783c10f222f44222887d0ec2038c04c872d0f220fc41fa830f1762216411e84e10e5e21ac4048ac308a618541028b5d0545019e3e18461084a090c2d9872d1586171c15f86b50552177416d86d90df5012e52b866310d212d423080670f1a012c3c6872d096a1d8408f8097078a254418688b907b21b1c27088fb10d616b409b84528097012c08b88b3037e2544186819f15f21cba025c24317a20a2433183350e5a12d44348445078a0f7406489510a5622cc37d856d033a03cc1d381b71056012c55840c987ba0a241218bd10cc61cb425a886901921cb422285ef10d605d410084e114aa1bec0df86f5106e067407982f3074d0326561863d01320c3442c8b5d01aa22b2033c72d096a21a439080e9084a21842d988b907b22b9a026c96710ae0fc41f783e70512111443e83f512c6171c4f780e70192171c07384e913de0fc4144844510fa0fd438380bd1006119c34a8065025611cc1f884250b6e215c1f783e705121d841fa879104b60f041de88a50e421ebc34f87ad06c227d44da8885143a127402680671012119403980b88193046c0cc8a75142226fc159841d08420abc25a8a9d12fa0cac188830f0f22202428f80f3136a16dc595887f0f8a0324433884b020a2112064c32b096a13a44f788570f8a19a43e9842504362aec0dd858301922ada595c24310260b82239c4b5025610942398869066a1c843e0878d02fa1cb42eb44738256109438384e910ae13b4595852b093a11cc1fe817d05ba1f1403b891f11f5206e19a881a95f308f436340d581aa07da179c2f3009606da09bc13711252b9e448816715cd1cae40986aa8d6b1fac5b0886a8adf22cc395880882db18b40a740e38cd205b41218af9006e038a09dc96f0d6a25a44b883f512c6259c09d85c7063a2f2c2b784f3091621a41ff80988adf0fc42e3831d179612d44b1896907ea04ec14489b10cce1c9c21f856f10d20ffc04c456f8f8621fc21282430fc62e220c2c289087e2e22093c18503e5041e48d84e7118e2f0437a8107024e12d42bb856f0a561cca5adc3f507e20a244d887270cc621a419a8bab096a21fc59c89d70b2614ac4a84b3997ae29ec0b6886a82770a2448d87611426046c04c820d058e066c0d081a30016202418683c50746231c45c84e1096a04ec47d4a2f9426046c3a5820d058e1e440cd800a93d3139c5ad49d78b92040437a49b18e4e1e443318869066a12d433684f90a4e15b2336c4b50f1a2f52286c9b10cda143235ac96f12ce171c13e80e709d227bc48d896912e2215c3b083f512c60fc421f89e90e0e199c05e86af145e0b442248be70e422ce435a825b0cda2bd43d68879110a127423281f713ae05ec03b81d30676247a59cc91b12d2199c1f887070b8e09f41fa86fd055e0c3c2958b3893d310fc1f883ef0b8e09f407384e913de246c4b4876107ea046c5e6811b087e171c13e80e709d2246c42b87610f221e3c1d183c5117222b424e8bdb0cd60b445ee81f7032627a42f58806979b2f7c33582d10d6a0ef4135826d049e1cdc5e684490e422f941704be79756))) (q (q (ReplayFast.packedGroup 6 0x25c2384ca0312c6193234bc8b3063a09cc185442983362b84402896887c30f8421445ab8f9e23043e2443d866a0c3a17fcd910d2e25ba11ac2650b5608d421e896712ba0d5c1a6834f15220bfa37dc8570942153236dc97312221b6a178c96901ea0bc2370c72d11111b6e40383ae8db3217c4d6443d96f2147446e8966866f0cdc21e86d4846b16ac4b38705046a25cc50a86d906ae233a36cc9730ce6246c2da88b70ffa0eba11ac23506a225ba11ac76104691af627587b28d6b1b0c34d45ab8b5625cc51c8a84886f10dc0d94401922a1002307c85714e516ae1328289048e2ae429588dd12cd166645b85b508b915be42b84a109190fee45b85ab10e611721e7c96f01ea28da1d9c129079d0eb61d983ad12f908d61fd858312ce1c142cc891b0b6a25bc11a8661112225a4455866713c22824307411180ee0442096c12d0add01064b7843f00811ace6d986408cdb228c6d0463d82262bca2e6c74317061932125c7290495166645d83cc8b070474282456f824a06fa0d5c28d03550f7e5f08beb07be259a2a8c59912cd14ce60b82fc8a47368c49288770d82177a28bc9c716fd137e05585b30efd11ce24e857d0aa10fd62918a2a87931ca41ed4397862e0cac187438f8d8617521c6c16b12f50e061fa897080ab01544b783f312e10dfe5218afe843709b410d42ef99d21ec2170c32b061d0b1e28b897e85731fec3fa8d011a5a1fa2159c51f14150a9615c894e8493259c3a486a90e9d089e38d84e908cd04ae1a7898681ef1d843d3405580aa25ba066ccc70cf62d7a02ac05507e225c202ac249019a0a9402a896912c603dc159897081ef25c4462843f096a0a5c39389f9044e066c09584b5052e1c9c36e843f16d21bfc0d181a10b3e20243578a57176e03dc230866d167104ae1438b69034606844048a5709fa2edc0fc80f702561182159c249019a0a9414b843f044e068c0d082af90122d52124c969019a231402a87e70fca092443584b5050e2a944bd42a592d20334462805512e609243f387e510d612d414385c1092e25ea124c7e70cd905ae42b849709190156066805502d623dc14b819b087e25c4113c9f9081d05ae02a896912e619ac4b3412b82d6074a076c5ed0d65015602a80cd118a25a44b1897107e227e43b080ed019a01544798a450fbe23bc56b8d171a7e239c3f3812b1afe258c4b889f9031232cc1f8867b198e046c6d98857052e30944628b91048a2e8c5d68bf712d2023c15a896717c2109c3548bef0f1230141b98c1b0f3e26744e38cd319d21ec41598b1f0e6a255411880bf0e7e2b7c5f58a61153e32ec6678b7d1662348c3db87f30f7629fc113876112e2046c4fc81a3034220241e283c9117223ec22e85bf026a172a113c2c708322c2c5ce82ef0ea21dc46868227096a0abc239824308c21f244348bc8844f347c6808d91049103b60768a4312ce246c5ef8afe81db25c408d8857052e10fc5b489670dfe068c0d0891b1012109c1e284fd044e22b4053849d01da12dc15280a716410a9639a8bb7090e118403b84f304860b6c0fb847305490ace4b384e90ec2028c14d879104d609b4127878b0e362d2c115897b0bda2bd2095c96300aa25c44fc83a304d609b41278b6912e2258c02a89f90312046c1d1826d04d604ac4b4824f0f22033414b8a4511e623bc56b858d0832259c274896307b2046c42b87610702109c57f8737084a2cec1b0888d173d0a964248b1483232fac530405580aa27e44b84189854a25c202ac1891afe03344b987df1a7e376c6128b91048a2e8c5d6808f056a258c4b88db307e20a946638cb303220fc433d8cb3198e258c1f783e70ec2215c3ef8d3f051a29146128b91048a2eb45fb8969011e0ad40518335061e259c5f086a917de1e241b982b300aa028c19a830f0236263417b8b0b142624041918317018626dc57f40558e7e2b7c5f58d9100a9064658f80bf0e7e2b7c5f8878706e619ec3cf896917ee30144dc899d138e334c67487b11a2e259c5f086a917d6298454f8cbb199e2df45988d230f6e1fcc3dd8a7f149a2cdc6c18a6d0c8e1dc43a882ef0a4a2ee45dd89bb03221ae46c88054856736846d1838d071e00dc1708a29054217320c4c18913f225c20c4c0cd12c625c46d988f507460a943c88967198e25cc69f8a450fbe376c33d8cb3184a2e441228ba3175a25a45f0842705662c2c17b873f15be2fac5308a9f1976062217fc987130506266678b7d1a2e25a43548bf7172209140478be117de301460d899d138e334c6748b311a461fcc15a878906e61e7c3d887b714fe0e141cb8a6d0c8e1dc43a882ef0a4a06244dd8d010b161fa2159c4e90ec2215c1bf87cb0fa217b455185d50a8e223424640cd92de25c41f882b3009627e446289630ec225cc4888969125225c442b8b4d09aa0334456849d092e201c17f84df0a66203c4188aa2819b25c4152811b10ae1d840b680cd12ce109c5e342f38b1e203c13982f285670acc4b7444d84d60d341e242b392c625c44fc82a505650bbe5fb82ef12d10dfe3d787ad111a151c55742b38ade160c6d9896717462e4458582f70e7e1404025897312d219ac0c48971009625a43548d1707e219ec66382b3184a32cc5c88245011e0ad45d18bad16160bdc39f8adf17e21e1c1b9879f17ee30144dc899d138e334c67487b10f66) (ReplayFast.packedGroup 6 0x205c0188a508b4b28f43d4414382861772072c5930ae203940fb41c38e9e2d640e145a386861b3226bc869061d11262e481010b89092e432824a888725bc1f883510cc1101e21f840687f710fc26b437592e2046c50142c1896a172215cc791078907c613e881481ef25c407b8a8d078103de5568b1f017e1df404782b5152230943ef8d171a7e1f941468cb3116e1d841e08247013203dc663819b11ee19ac55b867b0e72376c4b48bf909322e3c4d2848d0b9a22245f88b030f0e262c6d982fd153e0dcc4e38cbb0f3e0ae207bc761116e25bc3f2828d0fce16d404c80f704d608fc1a98a57061a217c246849912f6201c1fd8375125a168c555896901f2112c11b40f795220b044ca88b70fca1f9c2da8913096a03dc04c891309ce1dac28189e112d103de07b87e70fca24b414680990ec222dc5e885030e3607c43b5893312f211444f387f9093227fc4bd880715561e441fd889d0c3e198c283817f04dd03de4b4879703a623ec24c80f712421fe422443c191ba1c542748a1b0df50b061468a9101321d8445b8aad12de1f943f385b5122600341e084b109321e3c246892108121ccc3fc87cb0582003450a8ab1089225a2160c92d0886026430683b117a20834160896888870a0c4f08969089626bc039869313e62b1c4bb43c1851a2a4404c8761116e25bc3f287e70b6a244c4bd880707f622741a183a9088621643fc830b0ed60f02221c761116e244c2da87e7100e22744b7897b07f60ea41a1828d0fca1694331892d0b4612d4221896901f2112c22c82370702090c13745a5922625bc548809912f61f9c40383fb068616943b088b70b6a22741d487e50f222b34273876b078324b42d1844312d203e428183c108b12ac60068a1513c225a2556c28d066a2dbc05183090f22183a548c67315090fde4b184a10215070e3548a5312d2000c0e181f2866f082c1fb83369517093c20c41918332259c5f08190844307bc110432d833619cc1964a8392ce2454274869494f708e417382da94e7083439381de94cb22e41c083ca94ab29544b94a618eda20ea3a6c96917ee1aa43a646db92e61f9436d4a55900e244c1d74a47930227fa1d9c25b0765287650e8b2094871e442854a3791721e9a517c8b7107d28ae50e89728f5b28f43d643f987b21cba1f5c3eb07f225f2514c32f062a0c3a4c0c96709c62602511c265157128761a8826b04da093c2264a09837e1b8c591499f8fa2267a4efc27d112509061218240916725c41328a08894f219424d41b780ee13fc0db4233894e08ca3dccd0b1a4a1ee43dd87d71166277a50cca6d0a0234ca50ac9af134927ee3e984e30849104e4b989fb0825284602a83ca922f258c42d86088d93215c48b88b50e221b224e4c97107e60d441e5491f8a3a237248ec97106aa141244cc25b064d1fde26e86e68fa7247c3d7476392e625ec548469d85ee1fda1bcc91d06f2258a346c27116e909be434826f08c10c8638d870703b9058e1908bb9011e09145c88b8f13922eea06bc0d702c50c7e18f87d28d131a3434440d581aa259a166c33d05990d863b1836086cb1a0434e433d867a0d9201dc12d0075221619e888489bf02dc26f48058f220c223d0c7a111311b861ec8804887b0a3421e463d8a3a1b82026c5f100990c9e31e897083eb0c9c0fa49e993d225b2226cb6912e50ef61de896c81c7038c4b6435b889a25c210fc21f12dd06761ad819d1369134e4b984d3081d0ebe4b984a5148e0eba277ca6512d1099e2778972807b099c01e47e18fc22cba502c7e116c11cce42f87328b9b1734554401b80360064384470b92de1c2c32f45538aa61c6c5024a038d4e25ba4f7c8070d8a22521b5c36b08b1157e55b890309ba157c37349c392e214144e183cc8beb29a42fa49bd9a061dca483c90b120d1fde3fb888892d7265428245b98f22228a2d3c5b90b4e25aa1cdc96f073e26f41cd49b98fa2132a2bac59b03ee13d42ba49b792ce244c21346ad8d5a259a34ec9671226172c2d6869d0bb926c6340820d0412113c2df482394ba029405389870dc6208a2d4c9630b5224ba4c1c2651649253e2a481f6923f281c3d546ad89c61ab2482c5b51226060a467c2bd047a2a0c4b348c58ce622f648984d49177259c33989670b6a1c143de4899847a28523e0c5b5122622620c3c17d030e1f02459cda91b32293453f85011a6d228e45c83c49127167c4898b2c91132e8c4b18b8f0c9a2dea131c2630a1d22161b28a9e90fb288c4b3487990f2259a41fc5b5107d21e633987050c510b66121876d05b121de33981d3100e16b44b5486191961b140fb484b92ce246c55f880690931c6c0f5854e908b2fac4c58c07137121064b3871516a10a6614c8af69063147c184463789d2215c40746018b6e1c6c01a860102990d9617b877d175a2e0c5f683650c6e259a417c35506a622ca40dc96f047e0d4c525480591721172129c23f04a51ff64b8811307b2113212ac9630bc609523fac4a1116e184a3f4c9690e5222f209dc9670d8a04ea3e9c859063a14323d3c97107e60d4436643c792e2044c1f583d3078d1dc65a5897a8eb323ec3ac41639126226c0b1852c8e9314244b747378fa22a2a272c4e516ee154a318c27315f5035631880d4807706fc404803a8abb215c2ae472f92e20d0c1f983ca819b32cc066470b86a2)) (q (ReplayFast.packedGroup 6 0x219c3918bb9177626444dd825d0f22098412b8659058d069639a804f05ee2c2c04685a7085a2e441228963033606944b8850b0bd106965d184b5175a0d84046819b10d215ac43285650ad21c8c12e879112da10fc1448bcb09d20f0c39980b50ab212740d2896d09d225b43c884b5033625c445988a504be26cc2e684250ba207da0d2caa703be069413085cd14be10945d74361852a1474437833507c612d427f85790a720d843b4830308c10d862be819b0b3625041b043e3887e0a24402830308c21f0c12184250bb20b5c03b89b2858f25b416383e286c3168434c429583222e0c04681eb03be031c06180cb03422a9c0cd830306c21e44402858505290d864c884b514ce1efc21287cb0bda08c4279857b09c61be410a83ed1022158212fc6fd04be167c3e5875b0aa216dc1b042938e0e13a448d84de84bf1bf42cf8aa2809f2aa40418b910c0e2e8c39f85250b4e25c44b3860d032217a430980150022013c14989ad10be2c84295808d0e0e12d443288c90a1e097c327404f809e2c82309c5e90c1a2e1a12fc76908c1096612c825f049d181e216896312e20fcc303460d801e005c12744d38d7e17b4269460792e2270c2f4c26b04da093a2ecc289156917364b386ad0bea116a2d3c5a70b9a25c4135824e8b9b0e0421685048b5318bc30b8ba317762dea2d3c381085a258c4e18971001e003440441c1838225b22d2c9670e0e26444dd8a65148d155e21284d3947e27fa263c5a50d3d12f64b48198890b1b2c54f446b8e6e1f4424e85a4885b25c41a8896e832330940c88a9e885720243314417975a2e0a082c175020a074a1efc2fd0321020e4b38be107be1d340cc407f80fe020c04386850b4d0fee1c0860c86f722c41bd43bb84ca25c21a7c11b01461f744b3423783f6082c4be40c1879e0e6c11b80f901810d1625a886711861182060c38114f902ee4b9843f068a105a027c0bb0182013a178c73509fe1992173cc05183507064b9843f04ee1bfa0c5c8a1114e25fa0bfccc70cf62e4a0bcc97304ee1c7a023c42d085500664b8801912e6011c1af835d130d03ae5dc8bbb0ca619644bf4047808e25ba067c07d12ce1c1c33884dd0b66119a02bca2d098e155a023c1d7089a0066023897112de274402b80eb070225bc4b8804713a207640e6805701d60fcc43580a30a561cb425a85930ae20d3c00c818b019e03a40bc817f0b72070443986d28383225c09786d281d707640758504831721ac4e8872d14fa234c075ca5d040a1b4a02bc0a303b225bc4b889d1091601dc25a872d014a029c1a782430052075c0e884f901d625a417883bb074e112c1388a5d1342176441b83c509720ccc195847100ae258c2cb81c100cd011e051852b03a2075c1a78001130e062c39684b50ece011c4db859c831719cc4b3412785ce062c09343c981120f221a7c96f069e27444b8406792ce19cc03343e58e2224ec16a43c981562d0a1a0c59b06810df613284bc86d70fec4b9434f83ae0d3c226896e869f0d3c4b881d906d612e425a846086d725bc4b8879106d612d443f436b869e1e4424d8971003207640eb81d10a560f2c45c804d0f9e1f2c0518a5d0916081402384b50e5a0f2427c84610ae2201c0e988c3120e1d5c47f434f83b207344b7434d92e610fc26941538e1a259c33885b509ba119a04bc3e512e5011e4b783a7096a01dc242402992de025c01481d90a56028c4b8872d0952073450b8865096a02c43b4846108aa1e4425c4045808a011c0a943418e0e00820c6c18d0fa50b361668962839b25c41f881cc860725c4132850e839b0994282413f8e0e260204bc09712d2242204bc96f005207640e680a5014625c443284b50e5a122c27d830311a6141425c813f07e2025a181c9710f222024552820503a6201c23c8a608577258c2508606839b25cc220802903ae074405380a3039a24240798865166606ca117c9670ce617720e6c62512e503c63ae81f681bf16d430940d597c20352014c97113a225ba00cc01912e20d341a789868043138c373401f92c6216c00ec8b70b6a24ba00cc01d12e20df452e84b50e5a00640708a2d07ee259a00cc1d703b225c41be8a5d068203e44b7802901be0c0c1828307013214ac0e6896701e21a9c1ec84710d9a18ac00f815307260e444b68019004208ba078c70707ed00a64b8896f02461cbc1f980f106d5007600e897112de0df43c881d903ae028c52e8265040a21944d58969069226d44b389630b6e28b426084a1068e074c3b684b50f7e2994235401d92de075c22640198032007417582bb00521c3a283c423080d037e06f894487430f5c1d044c5884609dc2228418897b0cc4506437d92ce0e8c4b1837d0ff225b40eb8b110ce618f223fc9630bd216a21bec1d90df60e8c4b1809909421c343fc896d03ae141c1c088a312e214ac37986eb0c1213142db837d12ce16a423f8b07097a234c4b744bd896a09bc31c824301f20d04411447f868e128438688c908fe11cc26e84bd03a50df6139896c859b1284304400586f22f843a382f70b9a0f7c4b3837d059a2d6452980050e111fe604c83a312c6247c4b346fb950225c217fc8b71121050e53f8a6d070a0bfa067cac3019d04f609e814282b305640b2869a8da7074c47d804c8cc32eec5dc8c0d181e2d64369862c8c1b047428245c983e6) (ReplayFast.packedGroup 6 0x2132131c2f704c62e422f8cba30be117465b685d10d17278c667468996fa1a165c589da8d07259c4b684e9122a127424b833e8cfb125c2fd467192da1f9c59e466f841a1cb40ed4665888a0a2416e46638332296a32ccb730ede1492166c963116e0b3232bc5ef15b5194e4b888090a1514b64b88809074503be21280ef0a590bde17b8b8315be272c12b463f97c218fc4b3464996e22e2a31fc9e50b4e1aa45fc8b708c732c7c4aa87408c632e0c45f80be8c5f2dc445f858e8c5722dc4c446258b46262a1fbc71507ed18760518a1d12e509be25a826e8c271e44469461191f620ea306cc010a65181e53484410979180e3ac81d28bf729c44b645f3911a223c24640bf817e2e0c56f89cb170917c61e28bad15be098c5c88b8486ff0dfc4b645e98a4a2dcc5c8864c86ff1d8448d837f0b8d09863c2826084a316842d187871316094209ac13512cd134e36084d281230f1404845d199d62b8a2e6cceb1661172667587b08b7f33a459845bb93aa3352041c9c7010516a64e38cd485fb306417e45a798322a7a0b1c16317dd16960b18bf0856b058c15a408f811e2fba2d1c08f17e1168604782b486f30de43a2458f86f21d1a292c37917d90bde17b8742885b0bdc3be40bf817e1d0a1e6c8b907020f3219ec10f0b91035619e80d486c31a2c34441bf8cde149208cc119037d054e0068360824f10b44b8407980f2049a03ec07d02a50e861a183a08acb15944b745618ac225c22c4c2650bf515462a88970819f0214067450784ee141a2adc0850db5156644c89708aab0cd426144bd918a25ca24cc4f70aa90056145801486031f9c180447b841a01dc061857680ff21cc03f440b89f219f4405426f870209ba026c78f00990eee05583ba87f7178c4f380de84c31e1c130429583d60a52128c99d04a109861308250878b02fc3be428792d22fdc35482e6844f023c15a8bf10f0d0856549896e83130854152406580ca23dc47781890e5a259c292418980ca25ec43685f080cb01944b84135844e0772032c065026a043c0c4820511ee0a1c136826b14ba093c0ee871b16950a1e09a818900ca23cc47b896707f6043c14383c487f716b43704287840a0d744c383fa826b062403288f311ee29144b8896f06a2046c102840b14ba12e425a8135050e25a40cc811b097204d45a5871b03c6083453e812f0dc20f12205c4b5023611ec4b3840b12ce046c136826b049e0c845a5440b826a12e41438a7d12d204bc113850287f7259c08d840b06422d2a09ac1350dc20f120c4c971031225ec03288e711e623dc52287e70fca25bc4b48735097a2d54258835112d2146421883a3078612c41a888fb10da0fec24c44bd82361e4412d821b10ae125c5d4896709d2017c5da449990ae125c4568761097a2bd45188424892b215c24b8848831325ec03288f311ee29143f387e512e22f444b7818907b212520c4c51906a22f4447d8857092e1d8453c818915ea10944b384e90ab512560cc835102360d244b384e910ae125c1e2846d14ba0c8223ac96709d221f21eac60315990196032860512c508ce4b8841b07a901964bd87e711f61f9428c897112c6126447b8a4510ae12545468ba908ea259c54184e90ab201942338121162e2cec2fc8232892b258c3f287e7148a23dc42b89670e2a13a446a849508cd16161448a748af318444b143eb884a1eb42ab43d587d60f541e54571866a0ffa2b5c753141115a618e86308abf157c0e9432792e20fcc193456786620ffa2b2c43f0b75101e14484068ac30f6408986cc8aab139c36088350df10bc6178896882131284084401b97722eec00d86b90cad15461f985a28a9717cc36645478e0e13a4594454392d625c229ec3510831143e5be8b3513c61d42099c9710266143a292c5ef15a50b8e4b487350b7e0b8a180c6830601134642b8736882708f411242db9226104a034c06905b512f64b88113139112464348310802b00540098a4e84671244119442d8dc6162213ac26b04e906fe4d78349037d10562a1855487db1924513863e87c7258c040807d116e126448b43c392e2096c48c43bb816e2b1a1b0c9af00dd0d664b6804b0eca163a163c3570e910a5608d850284c72e8c326841684c321144ce41ff83fe2e5a12ec3e707de25f20b0cad902c203c444d42598b3e244c20a41a58d3a1d1a077c4930f51005e0d2896e8023005c008897306b203ba0d2c1a503b225c41dd83f10a0906964e8897081071e6c3ce89e319a5013e4b38971009e2c7c05f8aa9010606445ce842d172206944b18260834b2e8c25e873f0a4a06942f785a9032226443968bbb0a3a0a5416341a5896a064428e872d0c1a068c1b0819103aa068c28e8bbb096a1cb414a860d09f2098c12e85710a7e0f0c3c882590b4a06921e1c72d097203a414388fa86c309742b642c783221cb421285e90512198c261872109f223ea131c26312dd0a560cd86c1086213cc30e819909a109862f481130a1625ba12fcbe11089013e027896e84bb21a4144842a809f013c4b189710235095e17b873e834b12d439a886f01d1013e0278966819713fc4328578809f013c17b8b0b011a2c840658969114a25c2065c04f05ee2c2c2d38b91048a258c04681a50e361c1c38c87130a9614f42a385671532077c0c88ba3019606840d184b5175a0a545c1856b10c6))))) (q (q (q (ReplayFast.packedGroup 6 0x21607a805701b6244c1d9847f010a01f207ac97101ea042409080f500ae026406d897112de0fcc139883d0a3a22dc48986730ae20ffc434872907a21fe2090c74712d1042602b80db12da03dc2e340f580ae22dc06d89130ce616d438283b3094225bc090897112de0fcc02b81290a120f2c0a280f514ba075c09140f592e225bc284826b01ea015c4b7851d11ba25b4284879104e622dc06d89130ce61c140ac8273116e109c084415986821fe207ac0f512d1048623f82bb11a6148426e85ed01b21e440ac869b02420a0a1c6c3190367124400c40db80ae16d438284a1116e036c4b8896f1456142206dc6090bc5015e4b8812912de0fcc1cc897112de258c02b881b01b62b2c136850881b71b540d9870700ae25c440d812912de0fcc3d586d50ce607044b183b303ae261c10280db0b6e288426e85cf009906ce223827300ae25c440d896f12c603d44b8812912de0fcc3d586d50ce6070428e87ad027e184c3fc40f581ea112c10383f30252234c1e5826d135e06cc0f28073028206f4404405780ae0a3413985c680af25c44b4860f12de015c4b8812907e61eac36a857112da171c3b080bd0719183e4b1851d0e52282c4b78057013204a41f987ab0daa19cc0e0883d0ff1015e4b88969025225bc1f987ab0daa19cc0e0851d0e0e1eb41a088d30f2220544b689b70c1e2c6450387d305061d5c2be88490a3a297410280570da5212613987f98e5226dc3078a070e660f2414147ad92e204a44b783f30f561b5433981c101460cd43af84ed04e61e4422b885f0c1d1eae45c83ca8dab25bc4b8896314561422307c13f0f59137e00b8a228927124c3d543b3876625c4094896f08961fe2223c96d0b8e0fd405e897a876725bc469897112de0fcc1d981290f22111c4b8896f14561e441f983b3038225a4383812904e6137c4b8896f02520fe226fc963059a183c45b84df00fa216a223c96d0c1e0fe44b143d7888e1b521d9c3d7076520f63c889c2907736843f8838913f920de15a878717c2058a41ac9ed0a2f32cc663867b0a2d208e2e387e50cae1b4a40bc7290a3a215c1498a0b07d614ec4f54235846a09c412348158e5214741498a0b1675204665d817e901b0a4c59d4571811a15c20fac3dd03e9137e25087070eae203415b8409047a137a407c9130b9d11fe2da89130e0e22dc1f1847f0b9d203642f83190f1a237a3f9c7cb0ece1f123afc96d0b8e0fd405e897a8d971c1c274885705262a3a2e2c75f0b890d0628e80af06811a2e68b87f30b9a348a317cd170f6e1ecc69185011a021d22114c2290c5d17362df868b0b9919b633686cb12fd070e0e180cc8213115c2b8885f0942042222bc335152901ae6d08da30cda274c3f88925115622a422b82eb09562d14035870e800f331c33d80068fef331c5e287f68287331c5808d031a2e1fdc65d8d23199e34dc0a1894b0cf62df2405c4dd0b9d1e163f38baa8777303c1dd8c0c88570224055859481270b141ff809308550f3e45b896f0c5611741d48343079d04b6225811312c616d4382811d122619cc40d812d0402201c3dc88bb0bba22dc2bc834302ca0f3c0fb83a90f091fe64b7872f06860db41e747ed92e61fb452a47f78cf62db215bc2b70e5d1fae4b883f306861582323c64714d91f762d1825f07bd0a8e36082a28f7f29fc6ee8b6284932e4412447b98e0a22dc2da87b088671c1445b80de883310cc20c47b1912a060c43047ad884e155a1b3c97102520d9a3cec9150fbe203a3cdc04f19751e163ae889c8eff217c1f5477d86620994276463f93ba18fa287c50f1a1518c65d686308d1b21a4583434181620d02017c02f0d19049e5fc81268bbf25042ef476f8e861aa4299474396e61d0a3b6c74f019a34323accda11b4619b4454883c8bbf177c0fb475196fa173216ac7071276243c16a474d89ba23ea200c96d0fbe10023a1cbf918021d0c17e474999761d22093cb73024d1d2e4bd80e68e9316ec2e8474784e61d2c4068059032a20223a2c80911451a165b8868489bf16d448988b709be0a0c058877e8e872f845b8465d92da340c3dc42cd859a258a1b3c97106a21972166c5b5059905ce4b8834b06cd05c62da87f482df05bc0b9817115d91d063c686ea8e7f1cb44f54659974617c43a086588e3f17c436dcba3163e2c2c4aa87410db5049e600863e801f25c4009800f022e049a200c40112d906e61068727037117b638387f68b0b0a1c5f188448a5f32ec2d4442388462cb209fc13f12cd07062cf891b12260702288c51112de10fc1448351000214bc1368a8a8a5f16144b4896f080e066c38f878d06a2000429781a112ce12e45aa84b50e6a2edc53385ed1116235c1d1896308e227cc2de84248207153408184ee8e6f2a0c4b6411f87b2047a2c2c96f06a2161238fc51112de0004144843f06a2234c1368a8a823f047c486425592c61c1412a451181020214043859f084614442fd452f83462652012c23d004a0c842364109821214ba1bbccbd06ed1c76106872903b51c4659f86ac8493092406645638e52158a11ac235007a258a37fc357073229ac4b846fb92e20d2c296469592aa163a16dc59f05b5119e34a846711b61b9a375c7570fd51b8642b8a968db72c7c38e86588d9736844548da28c8f345c32346b985de1a2c2e4469d8c7a046c4b146998126) (q (ReplayFast.packedGroup 6 0xbc4b7896d06aa0d4c34b896f005e0d444b9891312da19d41a1835506ae00b43c888090dd6080407280f5096212ac38381d30b5a1ec207ac02f12de0d441ab80f5005a25cc489812481eb00bc4b7835112e600b43c886eb024621940a787d10f9603d42d685b302ea15d207ac02d12da25bc33a802f06a225cc3c8812306ae0d0c0a7891301ea0eba072c4b5005a25bc017835112e61e441ab8913025a00b44b6896f0cea00bc1a889730f221bac1aa88090402048c432835712260ebc1a187cb0f46039407a412d829e049640f882904cd03962d685b302ea170437280e481eb24f449d84390fa200b4375886512260d5c44a80f5143e05d436f86f10d36172c080814b08a903d6016893d127610e43e6891301ea062c381822e81eb1f2c43280e5084a1b5c46540f192c6130423f4093900e10d2017c01f005e25bc284826d04d62b2a03ec86508c100be00f802f005a28144b187050b6a0f8c078896f07e600b4502891b12c61c142da83e30e1601f41b883a906da18ac4038093165901f6016807d06fd03c64b988070285024e500872e805f007c078896d005e09cc016896d12c61e844b7831d12ea0adc092809281e325b44b783f312c61c142da83e3116e007c03e897301e225b403e879112e600b4375896301ea130442d40f592c61c1416640f18b0614144a6812c80fb25bc33a83f312c622dc2da870513be177446580f112de277c4b185b50e0a19d413e88cb0bba11040168791114a103c375807d01e903c62c18579129a0594078896f07e616d44ef865f031e0bfa0a7c8650f8d050e4b7802d0fbe16d448d8607079d048e016856906fd048645d84548217096c19341098942042a07ac3e312c622dc48b8807093e2b62068c78f08aa1094249408d8f2226b200fc969011a04244b4808d12de0fcc01680f50f221e343c7801f0f220c74295852712a20344543401f8252092c5218505123a12dc4b9882f109a20cc260801e81eb25bc04680f512d21ca401684ff10ca199c383851d154223a429c853b0a7e0fac35f822a821314744b6891b0e5200b427f88650ac6144c29c853b0a7e0a4c2a383fd0b8903d64b4802d09fe0fcc333825b01ea14ac2938529050a254406840f582520e841b389730ab21fa437f8b0912c624142b940d1850225cc4948807097902364b48667005a02344b9892901a22b5443888730fc21b4a068c57112d90236046896f01a2044c5218a3712d200b407a880d169214ec24c40f58ae225b2068c0d1011a258c45b87610add03462b8896c811b023423e40cb9bba25cc4b68d9112de19741a6879b02fd01c6255857d0195015e4b48bf70d52183201dc9250eb21522017c97304fa108a016c97100ae25bc016802f01320d0c2da870506a225cc339891306a60d541ab8a2f116e1d843ab896d07fe21a419a8697068e2024100805910b6173c55589690f7208bc25083650d420344219402f80ae25c44b78343005a1c141a8897306ae28bc45b834109421d741fd402d92e2015c4b7835307e60d5c0948963005e07ac01d896d0ec201c44b48acb005a09b44198b0902ae055204fcb09086901c64b8805712de0d444b9803b12da1e14411403b92e200bc5468cb31a7e258c4b78099172209142d0851d00ae0d441a18d7f06a60d5468b85010ae20ffc04287470d2e2c7c4348cc712d22fdc05f867b0d5236cc2d18789050e1e643cf803b017e2f845f5403b980214cc58082ef0f661eec39487911bb635fc1e883c9124a205c68185171a4634dc53f8a4d1b22251a017c10917222c2c17b82450b4625540178b1f0a4a1a1c582896302ee25c402b896f00e21dbc4e88d3f0b421e1c383851d06a225cc3398ddb068635fc1ab8d170a0209cc58d80851966331c1a087990cf61e7c58082ef0f661eec04f86f3127a24ec4368db3024225c44b7805713a22c6c042809f0de621b41a88973127a0d0c6bf8d3f0a02345c33d8cc7172209142d08b0b05ee168c3c38955005e2c7c292868719661e643cf8b0512c605dc038876f16020bbc3d987bb068214746ed83571b2200ec5268a7f1a6e348c28b8d030f0a1b2c32b81d312f603d2090c9691b2204844b9891309d2215c5418b4b0dce034c58b897b09aa039c0d38193174a22bc42141219a06145c6918d3714fe293441d8946821325c402b896f06a2111c4b940f58ece184204fc05712e225bc1a18d7f1a7e140468b89d11636021433d8cc7172209142d08b0b05ee168c3c38955005e2c7c292868719661e643cf8b0512c605dc038876f16020bbc3d987bb068214741a889730ce6244c6ed8357094a027c4b8805712de0d444b9867306ae1c1c1fa8b4b0ec5027e68185171a4634dc53f8a4d013e376c4b989271b2200ea04fcbf917c208a46c88db30286251c5c58b590fe101c65c882f70a4a2f841bc403b8e520d04139807104e622d401d407185aa00ee6d9806b128d00be383897112c6147402b896f06a225cc339891306a60d54094809f066a00ec017896d04e613b422b8791077e202418a831b10be01c40b7870f053e1bbc54e81cb12d2053c21384a31632131a01dc707066a25c428e805712de0d444b9835306aa13a43af88e504e600ec22b807105421c3a06dc28504b60e32042c0170ef9015e02b80db0ce60214542896c810b25c4042825b063209cc24880190509) (ReplayFast.packedGroup 6 0x141c4b6810d0782258a086c50712da019442b84070b3e13a437a83510cd6046c1ec816d0d9a0d6408683d482bf17b44b389690cd626dc4b385ed12d21cd42d480711b2236cc4b385ed024609f44b883f70236244c6bf83510b5219ec6638c2519662fdc585842d12d21aa40c583730f3e057c11a85a3050e267458082ef0cd6345c21f85010a7a2f843d9841d08422fac5ca8cbb005e1734345864b043e046c051833503c20124061821305ba0b941fc421f89b60acc3a780cd1a1a2f4c58787db1a7e191c289821f124a1e0423f89bc8ac3028c091827d02360d4421f853d083a28a41fc442f883a10bc29e4071896a25a43358929098221943a0858705c623ec28c807108a90ac648985b50f2e22dc42085db1015012e03282b11676012c3d5415f8bda259c241897082b715843fe83a302be056c13681e1014a15aa241c96f122625a44ad860f0e6a04a43358a43146e0acc21285570fa6217450388530eba1d5c141859b0a56194430c86210caa21b456d89d90905125638d896d09d2215c0328915092a0cfa010c7cb084a166c01045138ade29fc68b85010a25184624e853a8c1f19ac4db460d878225b2159c6ad0e360c8415981e2824725b427481228c13167c0dd46078a3a2e9228acd170a021452301cb0b17d60d7c4ad82348bdb25c4144836b12dd04be09786428ba31d6c3ce45a192ce16822e2cb0b046a2fe4612871b0e2a1e2c5c886db160a170660084848b6315bc53f435d92ce0fdc08d89bf06620ba219bc97d0b2e16c211bc237172e25f2174c26504fa0ba41ae833687d32adc1128518866f046c19b826504fa10642cb83e912fa16c618d81ed15b9106620e8418820725a427186c1020516a64b385a187ee22cc4b743f787ee258a2c1c51f0a91007600e89628af3098c6bf45758eea28622b7c5011581158e28087b48ab71b642ab412392da019409145258c8a16c42f187f486bf255458f8b0b17d60bfc38f435d86ba0d7c4c38524857729fc3da83850fae0aea2acc5a90ba1044e08989708a8f1e4446942b3841a0aca29dc57d0a5508b611689870ef914ae25589b88a531e44184452784fa0ab44d6452584ca13b2290c8f903ed144e68f83268a17023c0bb42e38d020b8a26dcb0b09b51416585863889e3360c1148d91056d0de66bf85171966331c5808d170cf600bc65d82b50d16342c6d08da313a629fc68f88cd144a0de226dcb1f12aa0692166cd3f05990206379808110d5133617783b2898f24ec36441438426050a25bc4a307d512963a086d285e70cd417944998d12342a249c1f70aea13d428f8a77090d11fe08d83c308b3215c24e846b115a1e4408544578666050a223c131123910e66c1822907a205d41b1893702dd10ce6c882808857274c492842508d612742dc87a488471d8445b856e881f2c2c34a40db84e6036a004c92700110fee6c2822904390fe62cb825d07950f8e685824c87af201c0bd421d843a25ba087c96f1b2208ec08743d19b221f6a10ecd9104390f3e1398456867b15ec3734263897625ba126c501067908d62168262845729fc1c2822b173205d46d4823506c50436360810d04990efe4b9892915a90af62d2898a80c725b403182eb057903c643280f08767331c6598b01005e0e321d6c16f06c50e865ca802e87330654570438d997618bc3458280821f2e64125405d803e01744b18971021e25bc10d850a86f32c3c15bc7b514de1eec6c187db1b2a36ac15b437190d20ffa10ec7db04390c9e5878da90c821ed453787bb1b0608ac6ca84cc858703d44f242338702116202ec96f087e007c04c828912e204a41cb832706a223443d3850b12d222e43c88a2b04da09ac3358a8b049e167c02e86d103b61c74108800b04660194479896d145e1f0438b831d12021d941d6823d05860af2193c199134905660ac832686cf08c44d3436589e227fa15acbc5197618bc66787bb16fa1f5c34582b486a719ec2df434d8cf60bba15dc16514de2e6415d433d8f6a2b0414042b782ca0ada193c15706c50c6668f842b16c90bfe05f88bf01210b363d989610f761efa15dcda9056f0adc1b1424b8fb6092a15ac16514fe0ad41b142b78c82055a15ac94902ad0a8e663867b0f3d0a163d9896105031eec53f82678fae2c3c125c1751b520d8c11ac64102dd08be69984da84571a3c3ec42298d1e366a0dfca4d0fb1069e69187b6831f348c69c418b8b421e220bfc2b50f1105de2d0878682eb376c32d41719bb61dea0b7cddb0e7905966ee865a82b337743bd41579bba1cf2012c85f061d008e011802482ab1c141fd4153940e1a0a009c0130d31053e19e896282870fbc1eb411382260fe2096c2a312d1047e08f8970824b1c540b841238dc225b204dc72d037d01ee04d815280f301ec03c410b921a25c207ac0e506f10206040855a81cb0bdc29240e38e521474038401f803e25c2048c091170500f640f872a805f32cc408401f805e00f4071801f12de0d5411a40e3868625ba00fc4b5005e00f4072802d12e625bc417835507e61f7c1ab8865140a246c00f80f502861d844b1811302162c2447f84350c0607e4068884d01c503d6017803d01ca25cc4b7835306ae007c136814312c62b2a078c99f12a50396017835112dd00f64b6802f005a25bc1a88355068620bc4b980e504ca213401e80f081cb))) (q (q (ReplayFast.packedGroup 6 0x279c1f684ad099617e449687c30b2213740d786b4846f25c402f823683cf00240b0805f12e2079c4b3418192de141c4b684e9030108de0518a228453017c114879116a908a6004805f12ce0584091810d12e225a447688f111b211ac0f389630e2a28bc2da875d0bbd079e091810d12d223c446c811b0f161c6c0f681e70d5a046c2ab896f06a21eac1f7856080bf25a44d5896707ee259c0b0800912e2046c02f879102e6048c13b88d911e2238411b85951b6623bc4b485eb184a32cc3548b0b085a2fdc0c5837311da34fc2d08cc711f61e7c2d682df0afa12ac114851f0a921a344fb422992ce058409185011afe25c408d8d17001223c41908be108ea08a46818b4e85bf07dc0c1896f06a216e202fc9670012058446c88f111c225c408d82370b2a345c4778969184a32cc3548b0b085a2fdc0c5837305be215c1be896d1a0634fc66385010f3e13ac3d9831b00be25ba18dcdb31afe1eec5f082299afe25b42808cc71a06345c4aa8b1f12e2259c4b486a917ee05846128cb3161610b4047835f050e2e544ce8cbb005e2c043458aef14fe360c114821d0f021dcc066874f034a120a16fc9670012058446c88f111c225c408d823705be12741f542df92ce00240b088d911e223844b8811b046e25a447688ef05be05ec24b83ea85bf046c02f896e82f707dc2f5818d02f622cc4b7417b82f6074c2d68895163a25bc1a88a6485b3141c39b42d59a0613a41fe85d0858725b41de84e910ae1d6c290405f846e141c4b683bd09d2215c3ad823f11f212540fb81e3041a017a11fc96d10ae13a428f8a1b0642054c2a6423792d2116c1068710836b138c19e418d908607dc3ae818c82c325c4144836b12dd04964f3812482870c6c0f683e080c318fc326866117220b0a004c96700120fda01dc4a10e0e101c283859f12da13a442b855d0c0a2662004c5ed12ce0184004804d0ce61c1c48981230b66050c4b74009801217b44b3803b00c1050e2838067819e27ba01dc7410ce61c1c28e84c10e0100663a0804d0cae11e423786d2801325bc21f80610512259c2f689710a7a0d443398707024610bc2108009003210fc29e8421085e0d4410c81370bb20b94153823f002a1d4c1fc80a303fd006601d809b0d3a1e4447d816d138613741e983ef077216dc4da82df003220141958236807701842d48289087e259c2f681230a7a0d4433987070a3a12d4396869d00422b4c01d859f06a2259c10084dd08ce0ee43ae85b70fa626d43a2403b90d61d5c3e98a650e421f243f98b6b05b100264b385ed00c210fc4b8828902460d440f8853d0b3e19cc38389690cae04fc08d8d9100761e3447d85b90a3a137416a80f108ce019c004840b0afa160436188f3113e058201dc5a9161610b44b38061005a08d42d185ed087e25c4144812317c221145f5805712d2046c09f8bf706a207c46bf853d084200ec19a80a303fe050c2b0403b8cf6331c6598b0b085a00b411a85a302ee21143cc879f16020bbc5f58c010e4e1aa46d9812312e20d44144867309b6147431e8009171634fc0258cbb005e340c2ac8d0b0a2601ac0da803a85bf12445db82ab051d0a0e25a851d0eae1f4c53287210f921fcc16c80770ae5051601481ff1452165a030c06112dd03c6373851b07d101864b383f712ce16a42f68061178603c416f897106a2048c13e84410b1a35fc6c889d31a7e19ec6638c2519662c2c2168955163e264404885a302ee0dcc3cf89ab0c4a267458082ef07762fe45f0835f1802279465d802f0b9a158c3dd87d71b660a642b78a7f161e36a43bc8da51b2a360c25a850105060c9c052833712e2046c1a88bc3163e30941c084b90d9a20240ce8141028a24e45c88ba30eed0cde03e8243103e204c52580e709b6340c3a780cd0ae90b7e4b882890b52331c33d8c2519662c2c21680611786255458f80f1132202442d1817706e61e7c1dd84410bda259c091858d1afe183c5f089d31b222fe4312835f133a300458089e505de32ec01785cd1b660a6469f851285332c2c6858d0d1a060334211874f1722163a141c289088214f42108351085e046c4df81e104160b82078c5a900c22f0c25a85ed12ce03c42608865015a1e443c788fb12e20d4408d89c3074616e44df84b907ce0fbc03e8123100e1da413e842f066e10d424983150f26160c18540f180c211042f68967051203c43c8897106a2046c29e83d5024503c614485a900c22f0c25a84410bda259c4b88351023614f44df8123085e108400184e30af603c428f86e70e36078c106820b08f6164c434866505ca0fe2078c06106a2259c2f681230512110429e8421085e1002056c4b510ca03743a080f108aa02b424e857d0a56185c311861f0b96175a06ec0890162124a001c289088214f4210842f023626fc1a884b5084a100414c851f084a046c1a884b5070212e453286cd14ba0c142ab87d3033a0374503875d02820a0c2cd81e3000611ec21d866485331f14390824305be0a64172831104ba1fbc52e4401823626fc0f0820b05c10f564e189bf085e108412e831514c50b861fc815f862a0b82030c06112dd043642f83ce80c325c42f6896712d2057c08683510cd6141c203896d0b3e13a442b806500c2258c1ac811b07b21b3216ec96909ee1b04277421f92da215c200410d92ce17b44b8815f12d2) (ReplayFast.packedGroup 6 0x32cc65d8cc7160200bc3458a7f12de112c6bf862f0f762f841fb8d170cf625544b98913161609b440480a904e2080403980890162138c2bd81b514a603c428d874f010e1d5c06685fb145e191c53d8b9103120fea003c04b02160cac09c814907a62ee45c881c7000e0a9432383fa815334fc6598cbb198e2c04017868b14fe35fc31787bb1a2e09b4056827110ae217c1878aef0656043a024c97100de27444b7402b805602a4069402b92e200ac05380a5042900ae6128cb317ee2c2c21689690d52062c1b9800312e602a433d8cc70f3e19ac6d989711a7e244c6bf83f70236012419081dd17c21ab40f6808f0c060a1c02b8b9516020bbc4b7802b10ae217c4b68273061e3644195833304760eca015c971000634fc6d9867b184a32cc585842d03160dcc663879f16020bbc4b7835513f232ec017868b14fe18bc6bf864b17c2046c0ee81e112aa345c0568b090216155c0a381491722031c4b8811b03ba042c0a48b91028e07b45f0804903c236cc69f8c25000625cc585895b0422057458f82991a3e0f1c5c6802b14de2a4c2c783fb04021d3c3c088fb019a2d2c4de40c782722e8c5dc825716e21d3c066864707f60a9458f8335018e14a452c827081a725a400189730e6a01c201fc97104ca25a4267886905c61cd401f847880970c24276804a815b00bc6598cc7160234fc6bf879108d624946c8838c815325c403789d112dd01be19882650efa0c24025c28d0b8d00765868b57023a007201dc4e30af624d2004c969025a18cc218400380de012c4b38003001202b401d81850152236451c896f088206ec0f8896c8153259c0048003009601bc056803b012e061201dc02d0512200c05488d911de25c401d8a5b037625b2054cb11015225b2056c06f069625c2054c609075501be4b3800300960024144806f12e20d444b7406f84b2200c4b8806f11da02a2037c36b12dd012e4b7804b001225c44b380030e0e01bc05681030a0e034a081c51d0005034e4b6821f09d2215c06940ad92e2012c1a5844d12dd01be1a58707005a0a24401806f11b223bc01d84c512da0ef40a984e910ae0fd423a855d0eaa15342a7833f10d6074c374812e80df0a241b5896e807725a439384df0a2201344b7834b0512200c3838507007625b44b184e910ae11d45418153067e0f641ac83610a9a152c097833a809725bc4b38003001204dc4b88103009602b41bf827d11da05844fa842102f600641fb84190302259c0018707001204dc46c8a3912e2040c02580ad0a3a0dfc13e811711da05840bd83f70e821e44135806f015a259c0258009000604dc46c8a390a3a1c1c58c81450ed2129a0a2c0ad12e2259c025837f04fa040c0048003026e236451c88ed0a3a05841fb817b0e0e2c6410c841903ee12b44d38381079605120c0c9ad13860c54155825d040601d4590828f074e1bb208bc0890162266a037c1170ea61bb4100806f08261b4a0bdc3f70e82285c26084b510ca1d743b486d308c210d408d8a6482c30d444b740ad92ce02b44b741378206259c4b8804b06fe09f4202896e82630d044a7404b92de000c4b3813100120a240818445153625c41a8840513ea23bc0258289080a048c1a889f5065a0fdc22287070bb204dc19a8243053a0a9c188808d17b219a41028117033a1b4c26e8a2080973644383812305120d44196851d163219ec6638cb3161610b401682350b4605dc5f088450f321e7c5f585011a7e36cc47688ef07ee2e8c2228d171afe2c7c4aa83410e5a12d40258341024605ea025cbf9034a300417e8b0105de1ecc3dd811b009615f423983c90aee217c3998077092207445728a5c8097048c68b8d7f19662c2c49281f70fae1d745178b91000a32ec017868b14fe2c3c6d487791b4a36546c18aef0c6e012c0c985b9108504c64b383f7116625ba081c96f026225c41a8827d001210fc4b380030e0e058408189690cce0b6c58c813f06d623b4477817b87ee046c32b804d0bd623ec369817b050604342a441618a3a000a098c96712e2048c2e3829706d625ba081c96712de02b64598303023a0072012cb91095d000e004896702c20094001897111b223c447680a90cc6048a054c5b3112a05a43628a0f0d25000e4b383f712e20094004816111e223bc46c89670006198c09840038006259c0b08123004a00244b8811b137e23b446c8b0d04fa1304081896f06a2110429e842f015a10843c888fb0b72270c2d6843504ba060c3ca8793062a166c054841482630f6408d896d077a1d6c42b84e9047e166c16185530b6e2702081c02512ce0584091897106b9000e012896702c225c4081896f004a002425a896702c2048c13b844512e2046c4df88f111b20d4429e842f084204c428f800304ee111429e8421085e0d44586811b137e022405884e30af6259438d81e3041a082c23d859307f221a417286648007000c3c889c304ba0cac18a8310826309dc222853d084210bc1a8811b137e078410582e08207048c08d89bf06620ba202fc781043900964b3802502c2183c4b4402580be00943c88b54804b08dc0f389630942259c38a897104520d2c02f89690012058447088f111de23645aa851112b6028c19a8289004a040c24484250f5206a40c081ad14ca04c44b78bd90a0e0b6411e8ab3107106060d4871511e223bc46c818103ee)) (q (ReplayFast.packedGroup 6 0x94403084f50a3223ec4ce879f197600bc4c280c716021ae41a98925077603c2069c00312e6002400e8049015a36cc1fb8971023626ac5fc8d91096a21943a0867b198e0dfc4aa8b1f000e34fc4898d7f184a32cc585842d12b20c843378ba3046a1b6c5f084870a0a0af41288061133a1e7c65d802f16021ae41a980d3018e0eec4e980f185320932069c9730f221e3c25c8ab708c2207441384d4818f12d4432848709ea1d0422a857d095211ac29880f0815b0fdc003897102360732054c37f1afe16545be8d0b049a249425485490e761c943ac404992de02a44b883f70236001c0e6867b198e00246d9801d12aa2c7c69f8d7f184a000c6598b0b085a02bc4e989911b22024402485a3010e05dc5d186db06e61414343879f133a2c0417783b3024e221439a8b91015a1832054cd91001200744b883f70236001c0e684b50cf6331c6d98d3f1afe30940018cb3161610b4024851f010e08d436d85a30d0e05dc3cc899d0f3e2c0417780a9036a1c6c389871903c608342c9843110ce218c2e280c6815325c41fb811b000e073433d8cc719662c2c21680090092021c11a85a302ee007436d86870f321e7c612899d16020bbc5d18505137e36cc68b8955163e34fc6bf80030152078c10680ad12da340442b876108fe162c28b842b0509031e33683b2815b147c22583f712aa2c7c6bf8c25161609cc5f0806107661fc4492806d05d6067c4c240a987ee36cc4b88d7f184a2c2c0e481ed08ae2f8403083b30ba608ec3f88925065601b423f80b912d9021e4b8811b127e234c1f98a5d0d9a05040de404992e20fdc08d8007039a36cc004801d000625cc4898d7f0642021c08d89bf0cf6331c1398955163e34fc612800319662c2c216895903c207745d182350db6082c5f081ed0a0a168c343826100c226743cf8cbb005e2c0435c80490719021e4b685c709d2215c3f3846d092e19f45198b4a8093057c11d4009800625cc4b4866b001224a416e83f7184a32cc3548b0b085a2fdc0c58373000e1cd43f1859512e225bc6c8811b039a331c4d589090f3e256c3c581ff03c208d40f6821317c2168c301884500ae2e54580802f069a16fc6d9837f1a7e35fc4b98273021a0cd451485290476027c12681f705aa342a004c3f7184a32cc4b486a9161610b45fb818b06e6000c4b9866b000e34fc4898d7f12e236cc08d808712de36440e68cc70cf61e7c00480a3066a256c0258321046a1e445f085a3013e180c422852300ae2e54580834d076500266128cb312d21aa4585842d17ee062c1b983f712e2046c003800312e6021c4b781cd198e19ec3cf8d9110e221cc39a8db31a2e19ac69f8913163e01244aa851905fe0fcc2a380090b461eac143899d16020bbc2138d911afe109459d87d312da340c43a85010a2e368c142408787ee25a44b8811b1b66309465986a9161610b45fb818b06e6000c4b9866b000e34fc4898d7f010e331c33d879f0152028c19a895b00960c8411a879117c21ab42d18603108a015c5ca8b01005e0d344b7809f124a36441c640a9800625cc4b4866b1226109c61289690006001c1fb89710236021c39a8db31a7e02a40018973000e0fdc4b8811b010e25a46d9866b1a7e244c6128d9100920acc4b783f70236244c1f985470f5606342ab849d0a76217442986510caa1202054c0a912e625a4335860b122625bc118845b096a0fdc08d896907e6151c3d5818d0aae127429d885d10a6189c32a86210f861adc0d786c281533644024409f92e211fc235810d12d9012658f8b0b085a2e8c11a86db0b461a1c02b8b950091021e0e6896e809332cc65d8cc7160200bc3458a7f1afe19ec4b486a9161610b45fb818b06e6020c177862f0f76255468b83b3161e006c1e8817506c605bc3208dab1b2a360c577864707820922003c3571a7e000c4b989131afe30946598b0b085a001c4e985b312de364444a816702d22eec024801d163e255404885a302ee0dcc04f837f07ee25c46d989d1010e046c1908ba30cb22f842e185050d0e01844ce8cbb010616ec054802b12e102a627486b9005e340c33d85bf07c5027e6128cb3161610b40038357000625cc48985b3112a059c5dd8049003a255458f80910b4605dc1b98d9112de274c69f8d7f07ee027c663867b0f3e25c44e88959174619645f085050d0e01844ce8cbb1b662c0435c83b2813f25bc0158970810f27444ac4049800625cc48989690cd6109c003402b93a201ba003c3571a7e3094001897319662c2c21689711b6600ac00e8b1f12aa0124663867b000e0dfc260874110ca0fdc4d584b5023625bc6c880dd13a227e44ac83210cde2e8c11a865917c2121c28282bd04a201844ce879f197600bc58086b90b7e021c4b989131afe146c28c8ab70b5a2d2c2ee8d031a1609346d087f1070e0e2c0e281b6810f12a42ce84550eba1e4404f88fa800f25c400389d112dd001e68b80490cf6331c015801d12aa2c7c6d9897106ae34fc6bf8c25000632cc585842d12b22e8c11a865907ee14142d18687023626fc0f081770f322674190850317c2082c3cf8b0103da01841778cbb005e18bc4b7868b0f7627e41aa8a7f000e25c41fb811b0a0607b40f0820b003a19bc19089bf1b6625cc489866b056602a4186804b1612217c2aa85570d4a13e408388fa800f2fe426d80071a7e) (ReplayFast.packedGroup 6 0x345c00b8b0b01422e4417b842d0c4a001c4b3802d1746095c002833504e62bc44b4844b0bfe1c243a18d030a2e258433d8cc71966168c0bb87990f3e2c0417787b31a7e29fc1c28bf917c22dc410c8beb1802000c4b98db30ce61c1c4b183410fe20a040118d7f15de00bc5c58463021a050c063401d92da02a427485ad0d2100160038967009a000c4b989130e0e1474037800712ce000c4b98017003a25bc0148969000e259c016851d0e5a0d04139806d19662c2c0508b9117f22e8c58f8955000a32ec00b8cc705ee10b431286db18022f8426d82fd160200bc3458d170a0219ec2d181770f321e7c17787b31a7e29fc1c280031b662bbc6c8802280df25b40548857098e1d84274809b10e601fc2d6813115fe24f442381930c0e22bc44e401d896a147402686730e0e215c26384e9003a02f44bd8a89108e05f41a28607118216ac0c3878d0abd001600289bb01a901b63f8892500da0bac5a38984802f001c4b3806f002d00a60148007000625cc00c8966805325bc0538967000e000c4b980a10052258a053c0070006259c03dc9730982013443288070916208441684bc80530dfc3a0804d0ce61c1c4b484c1094a21dc014811b03fe0824102822501f208f4053826d04d6202413d807a814f25a410c84ed02160cbc06284370b2d02962998be113b901f619c826507e201f2050c007084625b41398967013b14743868525116e12841a0815500421d743e9848d0f22217c0d984be80fb13b44e1809d01422a4a003c00712cd01865248410807f2744284402594fe0e14011cb990495003e585803e800f0fdc4b8800f06ae001c001897302360f640b6802301462c341a781e10642083401287e31106220443d89fb155d0096003800f06ae25c447a8023161a30945f08603172a00bc6598cbb0cf6331c585842d02b608d42d1817706e61e7c143899d16020bbc051800312e60d3c6d98d3f1a2e18bc345811b12e625bc6c884bb0456244c441813515dd008e003800f06ae25c447a8375074609b408d83d906b612d40118865135601f44b7896902320294337882b090d008e007835712e2001c0ad8061074609b408d83d906b636cc4b7811900460294012402380c2003c1ab8971000e0e8c136811b07b20d6c08c80a50045018668b8007001e0d5c4b888f50cf6331c6128cb3161610b40ad82350b4605dc1b9879f0db61a1c4ce8b0105de36cc69f800312e625a45ca8cbb005e18bc345896f1b2212ec1158aef10e621c4440887b060205ac0e9403f92aa018201bcbf916160bdc58f8b0501ca170200ec4e9122a119a007c007000625cc489803706fe0fdc4b8811b07b20d6c01f80d3003a029c003803707ee25c41bf800f0459029e1ba84b510ca25bc03e834306921da40b6852d130e267c13f866f0642124c2438111162500fe1fb897107b2046c4b9891312d219ac49487350fc60b7426a80a7051a25c408d83d906b6003c4c18987007d029e1ba896f13562424212834303c205b417a89a7103212cc4d88478806f345c00382631a7e30940018cb3161610b433d803710ae217c4b68d030a020f3c58f895512e236cc1be8cc707ee03740698ba3046a1c7c28285a30d0e05dc3cc899d0f3e145c275856312c2009405380a5015a363c1158aef005e2f8403040dd800e331c6d98b1f12da14046818d1704c634fc612800319662c2c216896917ee1aa40c583730f3e13ac3d980dd07ee001c3f5896e81bb08d438f85a30d0e2e544ce87f7005e25845778d910455009668b885712da1404681837d184a2c2c21682350b46217c1e78b1f07ee1c7c343899d0a2e2584663867b196605dc3cc879f09d6158c69f8a7f070a2e8c282811b137e001c0a1895504e6000c0f0830f04160cac5f08061005e0092069c97102360f641ad815b02562562056c275023100de00383f7006e25c41ec811b06b6008c05380a5023225ba011c3f7023626fc003800312e6244c0ed832103ba082c0f680d30cee19e44b7811b07b20d0c22583490d9a14b41f38a9d00e608f4056802281a725cc4b780c787ee046c1ec89130686112c1a486cd0a5a0f9c1008a9d00e608f40118225015b19f405c8ae9048609ba054c96d12f6171a043c5b3057e177201bc3f7000e25c41ec811b06b625a439a8375000625cc25a80a90a3e028c05380a5130e10c44d1856b0dc60384043896f0f220c1418380f90d9a18ec238839307220b5c01b80770c5a088c25b8150815336cc1fb811b000e30946598bf7161610b44b486a903160dcc00189730cd619ec68b891304c634fc0378321198e2f843cf808f0c060a1c5ca899d197600bc58086b90d1618bc6c8822b15de0c0409a8a831696223447d84d2810f1fac4b7404992da1dc42e3402595de043a004c27908a5001e4b7800312e6002400e804909820dfc4aa8b1f1a7e35fc6128cb3161610b41fb80ad198e19ec4d5874110ca12d44b88d9117f2046c6d980c70006002400e8049015a36cc4d58bf91b2219ec66383f706fe255458f80071a7e35fc6128cb3161610b428f8087174608d436d8505057a0944600899d0f3e12145808cbb005e0d3466783530152274c4c8824d1a16343468180cd07820092054cdb312e625c425a886507ee34fc06e80a91a061f7c23f8bc6818f2564190866f01a62e8c11a86db17c2121c4398505057a)))) (q (q (ReplayFast.packedGroup 6 0x6544b8811b12e6259c000891509d2215c3b0800f00ea028c404829b05e5003e015867b198e32cc585842d17c2142c1b9879f011e108c5c882f7108a267458082ef12de25c422c8d911b6625cc4b38b1f004a25545fc8037081e202465d802f0c5e042c34583d91a7e003c036864701622d4c0664009996600ac6638c2512ce2c2c2168be1011e0a1c4ce8b010002108c5c882f717d62e5465d802f0d1619ec4b486a917ee062c1b9879f05de345c4b78971023611642748973122a000c0cd82d10b161ecc3b080611b2236cc42b80a3066a34fc025800f0f2209b45378d1f1a16340413983cf05420ab4004870f00aa2a4c03b87ab09a61ebc54184ef0f9a1f3c389871909010186015867b198e3094659896712d21aa4585842d17ee062c1b9879f17c2023c143899d16020bbc6c88db300020d7c1e08b95172232ec017862f002a1a2c3a780cd1a7e191c007402592e2245442b83011012042c45c88ad07b2125c3b08807086a02a447d827300c2035a011c3d907060532007ca7f070a10e42bc80248003000c0008197032a003c4b6897110120cd403740018056259c4b980010006066c011403f92d2066c4db402392d21cd43f18070801f25c40428003001e046c0ca81971012008c1ec810b12dd008e4b9800100561d040018967001e340c6128b0b085a2f841af808f0d0e267428b8db3032a065c40489cd0982066c6bf802317f2300469f809112de046c08588b912260b1c284803f152602cc0fc81d30b5a1ec424e853b0c32188455540919a0600ac33d8cc719662c2c216850b06e61e7c275896d0ac61eec4b384db0b4e36440178d0b0ade093453f8da11b4610e451a88ab038615d2042c96707ed008e00089aa801f00044b489aa800325b4001800f066a25c40008195032e2024037400192da140468b802b1a063094585800117220bdc21685a30b0a267428b896112ce36cc33d8cc7196605dc1b9879f09d61ecc69f8a7f17c20e145f58b95005e2bbc21c8d7f04c63644011400f92da140468b802b1a063094585842d00022e4417b85a312aa2c7c58285e90d0e267428b89610cf6331c659817706e61e7c27587b312c6259c00189711b66046c0428d7f04c60f641ad8091032a065c4d78be11012047c0078d8f005e342c28a8385004634fc577409184c636cc68b8c250056259c5ca802f1a7e2bbc6c88024810b25b42808d170056340c6128b0b085a0bdc2d18955163e2c142f48687133a145c4b0867b198e32cc0bb83730f3e13ac3d989670c962f84007802f1a16145421c8d3f15dd018639a84f31416130c4184001800225b419a8003010a065c0ca8971101201ba000c003010a065c0ca896d04e625cc4b3819b12e2202438a84a10b6a22dc489862909ba0184246885f097e14dc2988491130e123c4f58001125a2aac30d80de80c31d74030408592ce02141fb403b89e600ea042c97312d2259c38a896d04e6000c0cd85b5116e244c04280a3066a043429484d30bb902164b48d3f1b6619344b685011a2e340c015867b198e30946598bf7161610b44b386a903160dcc3cf84eb0f662c7c4aa80910b4616144ce851712c2026c131896f1b221fac0428024813725cc4b489670006066c3cb871505621d34314408595de1b6c1d0402b805625c203ec96d00d6340c68585151a2e347c2808aef09e235fc05d82631b1e0aea030c75700c101b66bf8925086501ae68b850112c100ae4b7826512ce0fdc1f8802b138501862da8715125a232c092401596162c7c4aa858e800f19040ac400592e6018423b400392e2001c0018973000a00544b3802992da244442b87610ce213a41fa86570bf500564b78273000625cc00380050cfe00a4050896300d60cd44b38913009a195c00a88570ec213a4149897b05e601dc4bd876110ae244c383851d014611fc48184e50a5207dc1eb81d2802b01b4663867b19662c2c21680a117220bdc2d18177000e01ac19a802904e62bc44b3802d00fa1a1c3cc879f000636cc5d18257000a1aa42808d1712c634fc6818be1027e2c9c3f880a513ba13ac28b87b312c2021469f8a7f070a0cd41398af10fe236cc2258253173636441e7806f04ce0a7c1368d7f002a0462042cbf716e22e2c0178aef1b22009203ecb9116162e8c12b82f712c62dcc1a08b2680df028c276406d80d6028403e896280d70014003800312e614744b38657009a01ac42b8293060225ec042813080d701ac6638cb3161610b40508b9105ee168c0bb8b1f12aa039434387990cf61e7c014800504e6001c28e872912ce0d040018973003a005c01686a90a02345c68184eb0f6601bc6c8806c80df015c28b89611b2201ba042c1d311f60f5a037cb0b163e25540728bf7180236cc69f802515de00bc5c58be109b501b6681844b0052345c280806b198e32cc585842d01422e4417b85a302ee2c7c4aa80e50d0e1e6433d879f09d61ecc0028273000e147439489670682000c4b9801d002e36cc32b87070d52244c33f89631a7e046c5f089b7163203d4299851712c20a046bf834307b204540b6852d05060804369406b800e021200ec90b116a0f9200bcda11b46274c03588ab10ce0f6a002c007000625cc4b387070ce6244c026801d12de09cc4b4800500ea0cd4003802912ce013400189730e1e0bb400b80bd0e95005e6c885010052) (q (ReplayFast.packedGroup 6 0x164b989290cd60012000c96f00020f0c1fb8966800736846d189d317010006000800300120662000c9710002259c0038255001e25bc1a180090006005a007c0070002259c02689730e0e000c0cd85b31226019a003c003001206640038967001e0dfa00bc195032e14b2007c00112ce003c3c8800303ae012c19a8007000201ec4b3400f92e20024001800f032a065c404833500dd003e003896700021c1c0158a170a3a00843b484a68013001c4b3837f12e2259c1fb8009000600544b4800f0f22000400380091356005c0ec8b20802f00240158001000e259c0c289691356003c4b78003161610b4354879106a2142411a87dd0cf632cc5fb818b0b4616143cc8083198e2c041778d7f003209dc09f89c3011a217c6d98a410b72038c69f8cb3124a07dc3ae87a50942013c65d802f0b9a032c2938054801f00244b78351000225a401580071356259c0c28277000604fc007826d04d6093a007c55b11460f340ec878305e900264b98001000e25a400c8966800f259c1fb80030336259c000800f004e25b4001819b12ce00ac000802d0012003c00b80251966331c585842d046a1f7458087070a4a013c017867b0b4605dc12f879901060bbc0034027923606ea003c289160232ec345862f13a6273c0cd896f1b2213246bf864b0fae274c4b88db306a2001c4498da903762c3c6818d0b0a2900962d9804d0e0e244c0338971027a033c2888b40802f000c0048001001e259c4b78969052625b413b819b12d21c9c47e897106a217d421340158346068437d400f800600240cc80090006259c0158001001e2c2c216802d046a168c0bb867b198e32cc2c2879907be1e7c68084eb1b22048c0d081a31a0225b42118d3f009e36cc37d8378801f005400180090332000c0cd896712de0004016896902f21c1c007802b0cf6331c6598b0b085a08d42d181770b0a1e643cf83df16020bbc6bf850104ee000c00081d71b2225bc4b38d17005632cc28e809d12e236cc0278a2b197600bc23485cd0a9224941664015802a000c0048198802b25bc4b48009000606840d1800103aa075c4b38971002e0092004c01506ea00244b98967000200b448987070006066c39684b5010d00564b38001001225cc02687070006066c48985b300cd00266d989710002000c0e781d503ae25cc585842d12ce00b411a85a302ee00ac0268ba30e0e19ec663819b196625bc6c88457006e25bc4b88001000607540eb897312ce005c0048195032e0092004c02b0cf6331c6598b0b085a259c000802d046a168c0bb85850f321e7c5fb8003001200e45f08beb00ae2c041778be10002259c4b78971000607540e581d712e61c1c0cd8029001e09cc2128d3f002a00044b3809c802b2e4400a8d7f0d4e0f64390814d061e128c3bf4009805619ec6638cb3161610b44b38001005a08d42d181770b0a1e643cf8bf712de25c400181d503ae25cc5f08beb00ae2c04177800904da20241388201004e2f840018001039e25c44b7845703aa072c0eb897312ce1c1c0cd80290cae003c36984250eae1f4c45b8b911a7e00546bf86a70686050c39087ab061e1c3c1f3885f05d602e434f8079110d00de4b48bf9057a06540cb879917c220243cf8beb021630041e983dd07b235fc48980490a3a045c69f830d00960c544348335038e1cfc26d85330afa2e2c5808925099900964048008802f1c9c3c88657009623ec27c8554802b259c000802d17462c2c12b89730052147411a8beb18021aa46c8896f1b6600ac00a8335013e2bc44928b270c920eca00ac00112e600744b38029161600b411a8beb18021c9c3548d9112de00ac00a801717160eca004c96700021c1c001819b021622e4014800f04e612fc2ab400192e2000c0008199001225a40d081a3055e26aa007c4e30ded00264b3800f12c60f046128967000600040cc8b0b085a2f840478287133a00ac33d8cc71966142c1b9879f16020bbc0078b8f05ee06440178cbb0b9a00246d98d3f00f9003e001800112ce06644b4819b004a263c00180010342068c37d8c2512ce000c0008199161610b45f0808f050e2674015867b198e32cc28583730f3e2c0417780250846013c6bf8b91001200dc5d1825712e2046c6d989690d522fdc5f08c2512de364422c858b1a7e003a01bc003000225c408d81a10346194c4b74025805619ec6638c2519662c2c216800300022f8428583730f3e259c0cc808f050e267458082ef1a06145c6d98009006e000c0008971023600944b74037846a06440178d3f00f900960d081a30ca5003e6598cc7160200bc65d868b14fe173468b867b056a2c3c00d82b716e21db468f400992ce0fdc4b88001000606840d182af1b66046c6c8896f0002000c68b802b0cf6331c6128cb3161610b45f0850b06e61e7c4b38199011e0a1c4ce8b0105de25a43548bf70342068c58f835f12aa048c5ca86fb0ca6140465d802f0c5e35fc26d868b0532192c012874f1a3e145468180cd161e1dcc69f822f00bd00064b8800112ce00241e08962801325bc001819b12ce00044b9891500121f7c00780370236065c0ca8809021500de2748857117222b41ec849d0ec2039c5df83fc801f259c1fb896f12ce000c004800112e225cc08d89710fbe00fc073845907f900264b3800100120f044b1400992de30940018009032e) (ReplayFast.packedGroup 6 0x344b689730fbe171a037c8350009016625a8865140a034402bc807086a074a006c003174625c44b4800d0ad22c7c2f882bd096a0124396809907fe21a402c8cc712e620dc5fc896f1b2201bc659867b0f321e7c03f811b0a3a164c03d879104d609b4404811915262ef45f082051a7e35fc4958057122616dc1a388b710f213742e7405797222e1402b87d10f9624943278a530e862dc4580807c80ff013c024407d9716018a02bc96f0482015a03dc099063a0c32027c9630e0a013a02bc6cf0fdd00364b889690ad212d4024872d01320ffc167886900b225cc4b78057023614742b6882d10562084137800d097a20241ab87ee80af026418e8963061a1e4402b406f81b625c2006c9710a3a2194001872d096a15b427d89730e8221ac2c989eb021622e41ec800d00de0364308406f80de01fc56181d3097207e4549406f83ee11543ae806b8f1e024c47d405790ca12d412a87050bc616d42288120809f258c084404992e225a404c829507ed00ae1dd89d313ca276c6808b6d12da00ac5b2804f000a1a8c4af4039924614d201bc58b124a00da008c97312e206641a8840507e2004414885428027000c5d180611a0225cc6128bf7050e01244ce852f13b61d2404180570072004a034c825089d015e680874913b634044b68961031e0c642c5402d9a2e2c0428089db005a19ec02b40639966331c33d8062804725c44b183d900462842033c7bb12c229fc002805f003629bc5b8806e80c7276c02740498be23094024404b816e02bc0558735009501761d489f0809327940c887390091013e68b8751007e001453f806b031e34045b340498be22e8c4b18b8f0c9a2e14358401f848a105c5f0892a800725c40018969003e04a404c8399134a065c404820703be02d4186403792c2006653f80058f76013a001c971151a25bc69f8971000a25b4659801f17c201744b986a91a0230940248d7f00c61f7c14680f71a2e091c4b18b91198e083c5e882450cf62c7c5fb808f0a1602fc173892b133a00644f2851713b600dc5b287bb1a3e063c53f8d910005018e00285c6809300144b681130846258a017c2fb0fe1000e027800300bd00164b88129003e0c7404c807d12e2019c12d897100ce0994663867b1966007c61286a9010a2c7c1e2826b04da28545fb818b06e61e7c3c8805d12e6244c04c8129085234fc4b783f31b222f84002808f0fd6284c0fe82871afe0834108899d160201ec68b850107fe09cc017832b0f7601241ab86cd0f56002c1ee88e30476116c0278a7f00d62db468187ff0ff60b441b2404992de00143f58d7f1a7e25c40338265198e32cc00f8c2504d609b450a8085163e0f145f0808f050e2674580867b0d522fdc0c583730f3e01ec2808d17005e1eec04c837104e6284c106805d12e6244c0948429063a364403489db13ca24ac05f8b91096a16d445b8a2f13e611743b28d0300c6145c3f8804880d325bc3f58d7f1a7e1eec4b8809907fe0cac139801f1426084409481fd063a0fcc6c8805d12e61d4402b806b1a0629fc3b0804f145e36846d1823b076a0edc1ee8221029e1b341548a9307120e1c034407d92d226941cc819710120c3203dc97100ce099400f826b04da285402e89731252026409484290f2201ea033c099063a0c32002ccb3003e30940428b1f078a2e3c05f822706e6168c4b186a900ba02644b8831d1a7e36445f08845133a020c04d8be100ba25cc489801f013225c40948429063a25bc1f9808d125213fc43283ff061a001400f8c25010a2c7c1e28b8f017e168c422899d196602346638b010cf601744b9822706e6020c4b188b70b6a1aa4489809912e204a4214831d1a7e36444b783ff04e60c34195833305a60b3c543826b04da28545fb892b13ca276c3a880911afe02741ab88eb001608340ef807d03de07a43b5823b1002019a04ec01f12e20c7404c812907fe0b4c1678091058a09cc4b1805d12e610a441f83bf0eca233a002c2d3059e1e44135826d075e001450a8357103e1fb41ca84b101f203b43e3409b9a2e159c280830d198e19ec135826d160200bc50a8bf7125627944ed80570846340a033cd0300cd02464b8896f07e60d0c2a8836d073d01f64b18099025210a40ef871b0bce264c3de807c811b026402e893112ba021e1ab8006810b0c741e7407d92c622dc22f849f13fd01ee4b482f1096a1cd431a85bd06cd001e4b98929000d019e03387bb16ca16c4027406f8e9e01ba027cb0f037e013a02bc5011a2e1d440358a7f070a2d9402b407994fe2d9403d404d809a02a2024c7d700d6012453f807906c5015e68f8a6f00bd013e0278057075901ee68f8a6f070a017e5cc87db00920d8c0b7804f00be15e44e2407982de2c3c027406180c2169203bc4991a3d01c64b0818f1a5634b417d8d1f109e2c9c3428b64805700ac568803880df0ddc2878d1e80db1d0c330853280cf1404015404b928207dc2de86ba802729fc1c287d700960d8c587804f02ad0036006801280c317c41e2863080bf36ac35940579b5205c2027cda90d65012e6d98164809336cc0ba403f85de069a01cc5c9034d00de27581a6805f0bbc3d9402d8b921eca015c5c90f6900a61fc8970804f021c4b340238046258a012c44712e100860ca811480330dbc151400f83720dea004c5810805001e4b9866b1179))) (q (q (ReplayFast.packedGroup 6 0x8a007c00b07ee25bc1e1897101320a54002800702360f644b683430d9a01543b282b906ea25cc0068739033607ac013800312e2003435483f71b2225bc1e18c2501320a545fb80071722002c4b68d01000a046c1ec8be11746058c143899d12e6003c68b81eb122a34fc33d8cb3198e05fc1b9879f0e72066c53980890d82139c357845b0b1617544938923003618044ed89e50be6007c42a8016804f1094533886310ce008c01a8033124221542a2888d115e0e3a00cc031042d005e42880ea801f25c41a183f702360f6415c837501321ce40cd8295001a07ac539892905ba005a002c00b000e2e441fb896f078619ec6638c251966000c5d1800d0d5225c404c829517ee05fc1b9879f1b2235fc0028991001e26745808d3f003e00aa002c00312e200341fb811b013207ac6c8896f0786309414a8007001625b43b08d7f1a0225cc33d8cc719662e8c3548bf702fe0dcc3cf83b10032345c69f8005131a084c013833512de25b43b08973122a139c014885f0d8e03fc14680c30e1d00a621e85c6804f1094014832310be0c5c11d80270f2200cc3d788b917c2010c0b18a25050e1af44ce806e805310f42e3400592de002c69f80191a2e000c4b8800d07ee02646c883c3184a0a540038b911afe34044b6867b198e32cc5d186a917ee05fc1b9879f163e17c40308b85050e26745808517007e2f8449589e5000a018c0178066804f25b41fb83c312e2046c04c810b053622e4035401986fe002e4b8809907ee1ce40cd800d001625cc489842680170c7400583cf12e20fdc08d83d912de0d0c3668099063a008400681eb14e612d41b886cf084a13cc243400b863a0f3c6bf809912e20fdc4b783c3063a0084139867b198e3094659800317460034354829517ee05fc1b9879f1b222c7c1b885f100c20a1c4ce8b010016006469f8be112562794031802d124a340c3b084d080330fdc4b88099001a046c0f58a73058200ea005c97312e202641fb873903360a54006811b03d629cc49482dd0032021c0054007800e25b41fb896f0786108a00bc4250fbe269c17a800b095a01a416582c900ba1192003c97312e202641fb8295001a046c00181eb14e6001c2d785bd00a2088c2f285e10bfa009a003c31d079e0fdc4b783c3000e02644b8831d004225cc33d8cc7184a32cc0018ba3001a1aa414a8bf702fe0dcc3cf87390336046c0f58a73163e12d41b885f100c20a1c4ce802906ea299c21287cf002e243c4f9402992de0f0c6598cc7160212d40108973184a36443548d7f116e244c69f8be113e624ac21289e50936018c01685f7124a340c51d8408804f12d427c847106ea203a003c09912e20c74010827312e60fdc39c819b052a003408d81eb14e624a443282dd084a126c40f800706ae002a010c7910619006e33d86bd0a2e258403c40198cd624a440f84ff0936012c2124017896a1cd433586c105820404279845b0df2249c01c400f848a105c2d28be1108900364b4800d033225c44b78351012e25a4006819912e2003c08d809903d6079410581fb12de0d441448397002e107c20d8028802f00344b4819912de25c4220804906a2003c459808b0786046c04c81eb03ca083400b896d123600643c8801b051214f41cb826d04d601943398003096a082c0fd8761004200dc36e8027084a011443484d706461aac18f802905f2299459587c4808b25bc4b882410d9e0e6c36680530b2d00de0cc896f12e21104144853d116612d408d809903d6079410581fb041a0d4401b886909ae0c8c355802905f2014c3328b2b036208cc30a4037833225bc4b88441051214f445984b5023602640f581e5041607ec106835101d20e0453286cd0b2e014c1cd839d048203cc2128095047a2efa013c02714ca04ea010c96d096a026427389d7118e135a00dc96d00ca000c25a89e910ca006c28883750041006e4328003096a046c3b08741019203a453280590b66006c4484021819203a200dc1670296250a00cc971001a25a4007808b12de0f0c00b8199023602640f581e5041a05cc02b4017801a25c44b7800f12d2066408d809903d6079410581fb06a209f40fa842f072e00a2007c04f009100364b8800d04ca003c0d585c6801f16244b8400d92e20fdc08d81eb12de00344b6804912e619cc4b4809900320d0c1ba83d90042005c29681e504022a74039828b00b608f443c8081001d0066006896d0ec225c41fb811b03d625bc03d8973122a25a404c8019066a01d43988269032e202414d810b064a22b42a082f2803335fc4b883f7023636444b7807d0cf632cc03d8d17001a34044b68cc712e601240018ba3106e2fe458f872d0be234fc15e87990f3e01fc5c88b8500ae1e445f0892b00da2c0428b803f00360eec00c401b8cf6345c6598cc71602340428b803f12da1d845fc800509a200da007c4b5041a25bc1a189690896003c3ea8045159207cc1d28239018100664e980710031001633d8cb3198e0224058858b14a61af429987bb0a2e258453f800500be006c5378b7100ed015e00184b512da1d8448a89710132042c18688b900ae16cc47f889106ae059c0a5899680af0ca425a896d0ec2245404c806b051a1f943f3830900ae21a43c7844901dd01ae194896d0ec22454463850d09c201aa03fc7050b6a16641a3884a80fb25c404c847c80f7) (ReplayFast.packedGroup 4 0x28ac25c84d9061a1c8c42f8449084a1c843c7878d020a17bc4d44007800e25c4002800912de003433383510382109a003c00912e20fdc002851d12de00341e1811b013207ac539857112e209f418e896f06a212d426b89eb0b2600840058a65000d00260048973001a001433389b6801300244b98005001a195c0264009863a0f3c004400b896a0dc457e8a66801300344b883f7023602640f58a73000a25cc18e80210a3a199c25a83710b2627dc2128a6711862304383857f003a14e400440078a7e155a002c3f712de00344b880990e72066c0028351000e0704213400787ee25c404c8739000a00546bf896f0236086c08581a1034630941e18cb300062e8c00686a9052a2fdc0bf83731b2207ac5398cc7000e25b448d8761001634fc007897107ee046c04c896f000a086c1a8800712da246c4e184d904de00f4186400f9a2e1364157830d10d22c7c42f84b5002622b4224849d1249002e003896d07ee25c404c8739002a046c10d835111460f0c0f5840d00ca01ac185400787ee25c408d821b01322542002c3f712de0f0c33d8cc7184a32cc0018ba3001a1aa44b88099052a2fdc0bf83730f3e1ce40cd8d91023607ac53980071722002c4b68d01000a0d0c5f08163050e267400780ab13221f8c00f8d1713ca276c69f801b0032)) (q (ReplayFast.packedGroup 2 0x1e19889710b1209944b783f1004a02644b980110512255c1a8843f02661594020844301f613f418986fd00a603f41b48323008d0016003896d001a0014149896f12e2002c30e8009000e048a005c3f712de001c4b68761123625c40048351000a003408d8003013207ac53984b50016001c09180088017) (ReplayFast.packedGroup 0 0x12ce00040028003000e00144b8858912da09940d587610779))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4600400a00000008000a000000004000000088000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4600400a00000008000a000000004000000088000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600400a00000008000a000000004000000088000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 91, 122, 157, 159, 175, 205, 207, 218, 229, 230, 234] 0x4600400a00000008000a000000004000000088000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

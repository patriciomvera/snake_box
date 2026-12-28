import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b7)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da334658c5)) (.fork (leaf 0x102175) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1576a7290)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15deb4566)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61742d84b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e61dc39863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x85))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c63857)) (.fork (leaf 0x11e23445883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15aeae292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x153876)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1181f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15369f28e)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631461883)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16fed829e)) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x160eba296)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x188f0a2ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bf)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x164ec2582)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc33857) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1596ab292)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c437831) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x152874)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4781f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021e434839) (leaf 0x124898))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15eeb656a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232463889)) (.fork (leaf 0xf61cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x185703604)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21a433849) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x4f01e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623c45883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1dc33857) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15ceb2294)) (leaf 0x1722d459895)) (.fork (leaf 0xf21642a849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c698cb)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578ab) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1488e0)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c631c61883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x172ede2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x161ebc296)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21d439855) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18c7112ae)) (leaf 0x17a2d45683d)) (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14585a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xea1742c855) (leaf 0x2023fc7e881))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x13224444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1646c1580)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x149862)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x101163) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 51 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1181df)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e43a859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2d853) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x184f022aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa1742a845) (leaf 0x87))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15623445883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xee1cc33837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14a864)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c17b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1546a128e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19631c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1616bb296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1578fe)) (leaf 0x17a2d45689d)) (.fork (leaf 0x102169) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220438841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19226444809) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x159eac556)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63746d89b)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021c434851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd219c23827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15269d28e)) (leaf 0x1822c456891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x14f8ee)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842c821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45582b) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14b8e6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1e61ec39833) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 46 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa15422815) (leaf 0x5a034))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15626c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15d6b3564)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2e85b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1566a5290)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x173ee02a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1626bd296)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2b3)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba1642a845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3646b857)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14c8e8)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x157ea8290)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e2444788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15e6b5294)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19231c62889)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1558fa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1642a815) (leaf 0x7))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623445883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14d8ea)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15b6af292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1538f6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x104a07) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x153ea028e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1706d929e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x160eba572)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x15787e)) (leaf 0x1822f45689d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x15226444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x63e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1656c3298)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x159eac292)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c6585b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1a433827) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(finish h)⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14f86e)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842e851) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14b866)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec39853) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433829) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc558a7) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x5602c))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15d6b3294)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642a849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61dc39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1548f8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x155ea4290)) (leaf 0x16e2d459833)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1736df2a0)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x161ebc576)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d439855) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18ff1862e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1b43584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0x15224444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x164ec2298)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0x122814))) (.fork (.fork (leaf 0x10114b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1498e2)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x108a0f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1776e75cc)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x103163) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x118a2f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10aa13) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x15eeb6294)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0x1e61ec39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x4e01c))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x19623445883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1686c9590)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1cc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14a8e4)) (leaf 0x1722d4598a5)) (.fork (leaf 0x1b21842c855) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc5588f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x148860)) (leaf 0x16e2d459893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1616bb574)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220430841) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x1622bc568a9)) (.fork (leaf 0xea1642a815) (leaf 0x5))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x1922a444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15a6ad292)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17aeee2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x152e9e28e)) (leaf 0x1e22c456891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18e31461883)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16f6d729e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1606b9296)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232462889)) (.fork (leaf 0xe618c29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1887092ac)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21a433849) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043e861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 46 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15deb4294)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x181efc2a8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x156ea6290)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x151872)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1626bd578)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da344668cb)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b5)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x437a132c12d21b9098e5868b0b186909862508c2283e71e9c3c681f284bf2ee45d68c34849b03e407e89a48497255c61342318462307a124c83d0ed5088e5e5822284771b2c5f78a70825b436409690da846f25e44ef8943128108d63c88afc84672154429811684632efc111c791111508863628706843f30841298212840b02fc063811c82ef307c6118177040a0edc0b68b4d177e2bf4445885103a90876060811c8437306c3e38cdf0f890866081811c83f323ac0fc421792aa2e6456c4215857e3082109c2bb184108464f088510d8a19ba107cc1f109a2efc445420b93be045a102c3bb184507fe09685ac83fb0b1461041f9950e1b2c38341f786da0d9c08a41c586e607120f9c123108a1dc43b541ef908a07b65ce8b8483cf0b1464382be83c7110c21f811883bb2e2c6818b8683ab2b045618116839b30842e0825b03d20aea0e4ca23144e04720e2c36f0229025604a887083871e34561876a837f13046138ba9037d07060a98155023106fe4a981bd961e2b6a0ddc3f507e6045207bcc2513e603dc4fb41b987d60fa408a41b787820f1c08c41b5a1f6442a0b5c16b1e6906ce0b58f32836305ac79841af82d63cba0d6c16b1e5904be0978e44835704bc72141a9825e39020d3c12f1c7d06960978e3c827304e471b41a3827238d20d0c1391c65067e09c8e30833704e4717413d827a38620cbc13d1c2d065609e8e14832304f4709418f827a38420c6c00b1c11062e0b18db08313058c6d7418782c636b20c2c1631b55060609f8d8e82a305446bf417f82a235f20abc1571ae105960ab8d6e827735840b2813b1aa505f60b28d4e82f730640568179893e05120bbcc230a6a0d2c1d9417592a22c3c4bb4173824219ec4e6866e82e3052460c416f9e923d2c0b6c34d184505ae79480011e5505a644c889b113a227c08e89b7137630d2013cc19028a009c0a54159812602320a1cd871b1205063428c1c827b38340918e0e827338ac7168794826f386c6368e1c826b391c724813383aa1eb460d412f9c72049c71d40eb8d9a03ac61040879bf237dc6e58c688017002c6f98de2801705a404381631b66056c6d281591b2a05446c2812f026a04dc09c813d0266002c88491071a29002e0058d22826704cc698413d828234ea09cc13d1a9104de09c8d58826b04d46b4412f828635da043c16302b604fc0a881571b8e37246da8db71b6236846d18d971b2235fc6b8812f027604dc6a88d531a9a35040438d3e825f35846ad812f183105a60b1815b027e37746ef8dcb02ce370c6d88da31b1e361c6298d8882cf372c6da8c611b6d05960b28d3d023e34fa0b2c1371a81058e6d381251b51056e09f81591b2504fe0ad8163027e04ec09b8d631aca35746a88d531a9a35040428d3e82c7055c6b9415b82a236020acc15902ae050c6ba415982a2360a0abcd6b000635b20a8cd79024235ea0a1c135027e359a09ac139026a355a09cc13d0272351a09ec141027a34e20a0c1410286441c8828d128287002c6904141826634ba09fc1350276355209ac139026a351209cc13d027234da09ec13d027e44148818d10827f002c68f413d826634b209dc135026e350a09ac139026a34d209cc1390276440c8808d0e8277002c68e4139826634aa09bc1351a6604dc09c90ff21fa342a09cc00b1a3104de0998d26826b04d409b910121fe343209bc00b1a3504d6694813398263492005cc0f1a2d00260048cb1001504c60048caf001504b60048cad001504ae0048cab001504a60048ca50015001e0048c8d001500160028c45000d049e0028c43000d04960028c41000d000e0028c3f000d00060008c3d0005048e0008c3b000504860008c390005047e0008c370005047660a8c11186104666098c0f185d045e6088c15185904566078c131855044e0058c0b001104460058c090011043e0058c07001104360058c050011042e5fe800a820f2abc005410392ea001a07ec973000d03ee4b8800681f325bc00340f792da001a07ac96b000d03ce4b4800681e3259c00340ef92ca001a076c963000d03963d1800681ab1e8400340cb8f3e001a064c79d000d031e3cd8006818b1e5c00340c38d6a001a060c6b3000d02fe3588006817b1abc00340bb8d5a001a05cc6ab000d02de3548006816b1a9c00340b38d46001a058c661000d027e32f8006813b1974003409b8cb6001a04cc659000d025e32b800681231954003408f8ca6001a045c651000d02263278006810f184c00140858c22000a041c0070c1e0012040c0070c1a001203fc0070c16001203ec0070c12001203dc0070c0e001203cc0070c0a001203bc0030c06000203ac0030c020002039c0030bfe0002038c0030bfa0002037c0030bf60002036c0030bf20002035c0090be2002a034c0090bd6002a033c355000901961a8800480a70c94000404d86420002023c309001101160de8004808306e4002403d8366001201dc1b1000900e60d78004806f0604000403382fa0002018c0c5000900be03b8004805b01d4002402b80e20012014c06d0009009e0358004804b00ac0004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x40ba0d4c26b2079069e0d381a902de3d520d4c3231ec5069e1908f70834306840d3816f1ea5069e1918f6083430c847b7419f833e06840b78f5083430c8c7af419f86423db20c8c191033e05bc7a7419f86463d720c8c3211ed505ae0b5819106723c620c8c3251e4d06160d9818506723c5a0c2c3251e4905fe0d8817f06723c520bfc3251e4505f60d7817d06723c4a0bec3251e4105960b281a902ae388c0d04165826a393a0a1c143034e067c0c88e20828704d47264063830a0c440a1817f02ca05f403143eb8efe30721f4cab9184d0f9e855833121590f8e55e8775108a0c5a1ebcc2103a60af2184c00106110c1e60d8813060d09fe091827e855b0484055808c85572c2c58682ad055508de000823682eb00140ba43d397362aec5c241c38246070a0cac0f901fa065412643cf8dbe20fc0b940098a72002424b85bb0bc50f2e21c8c5708650f263848cbd0e1d0ef660e8879197e21da0f9cac303e50eee4498c1e8773223c60f43b790ea30721dac87318390ece4488c1e8763223460f43af8f9e306a1d6c42118490ea60008940874f2b6c6134131826217721d2c8d718410e8e4698c20874327e4612439f93ea3092193c001064d0e764fb8c24825304a455841838246060a1cdc41f18490e662138c24872f049c3d24395824202321c9c11f00690d9600283648413082460d420d841a306a18bc1230ed50a061408c1e800f001c18b42838506307a1c7cadd184d0e3656f8c2687171f2c60d43898f8a306a1c3c7cd18350e163e38c1a87072b84613438182622fe21bfc3bd18450dee1d98c2286eb2364610436f90e230721b6cad7184d051e0a38c18828b051460c42c185823082161c2c31841079e0f38c2086cf0484337436391b630821b0c8d118410b6600485e2832b33e44d54187984e2cfc16c82ae82af06540c38e01010e380c60c8de31bce37440ab8db501d636da0c3c1871bc50d7e17582c686bb30844698ce311ad081e1038c1a86b70ddc1be811486b32394341870a86af29ac67c8a7086ab39ec40b8e7c842f085c6134353801216f42f1414b829630621a8ca35147630d2031c0631abd061e0c38dea86370c6c867434f863643320a1c1431b150c461888d9a869b307444e887486933e741e48f9e868f3b3c4508ed0868b3fbc5148ff086832a1c0128a6d12f6045a19fc825048a047419dc00502310ce678782f71e190cde76e8edf1d9e3b447618c891d750cd64458c1e866700041ed8308866314fc611432f972e2e4c61a432b8a32325c28843298a7a072c28e42f7922e308417b8c18857b3084166828a831b308416682bd0313097412d811483031e444004171812e027c4d241678772308a0b1c11f0c45056e60e887919ae21d20a7cc1d173604fe3ba8870827b27344e48116827330640b88c57029d04de220843d186504be7ce83d71f3d002e09b8329025e04e40a88e29027a06240c0800b027e056c0b18e091c16059c0c68db71bf23624372418d9b1e368c0c68db51bee365c08d8c18831b36c46cf8daf1b8a37646f18dee830306046df818d010e37520c4c18d010e06246ec8df10016382a194c1351ca504de7338e650652395409b8e568653054471281a30356065e09a8e5082a3065c19481871be205440c48dda8653381c0c38deb1bc5061e0a88dd71baa059c0abc13b1b75054609d81811b8104ee0c38329065605440ab806302750cae0a18d8c86530c446ce40639832356c0318d5c864b3c6c0038f1c86473d5c0028f5886433d9415d8f66863f40a4130902a863b309c8518b4121410c6e61390cb05b243220ecd0eb026243b20c5d0f3001243d20c4c1811b8a062c188815b1b4106060c481d9028606020ecc3111b3d04d672381d91c8e04d461087b31c91076660d81d91c9109ee13d8c1e863330745cd83158efa21c2189cc1f0f22243444943119b2e02bc6cc430f9bee37e43af87590239083e60f8791121a083a186c97b150e18ac4d3430b973620e45c5430986860ddc19343078c5e1f3a182c67d10f50c0e43b8c1c86031df443b42ff8162047217dcc2715ba33d456f42f393e23092177c86f18390b960528118850b0a1460f42e3885e019c21a42df8f92306a16dc05d076504ce09987b318410b665d58c1c85af2e645598b8c85ab035c06d811485a312fc25e8114859714842928c32858b26d44df811c857f30944aa8a7f13962e6415942bb86fe308a15bcc2513ee33d44fc42b393e63092157cad9184d0ab63ad875d18690aae5888b0d16162c3c08e87550eae30d2105d0811626420a0bbc5191932144a0a6cc2105e2071c0f3406380c6308a0a4c9e1041500b64bc8116804b277c012402ba1a2168c869402592f229b2011c6c513c229b2010c023004200ac155814d1832052462a8c1f04de02bc0168025023e05dc3c842a38a6a0a8a155cc19093e308a154c3b718450a967408e9685470d2c1df414d829a3062150cc210f52236a14ec4b10a6a144214bc9fb18490a5629b8510842319c4108428d817e02ec382428b857a308213fc7730ed504ae85a812b216d09f664182bc84f33064175814e843302dc10c42779fde11147f84275a102420c5908b23023909c60a78c1884df247c0b840af815e3062136cfc11fad09ae81b81292071099686a826484d3225460f4267984614f41db412d825a) (ReplayFast.packedGroup 6 0x2a5a2a7c15702a115360e985350a39152e1aa8e568a6714cc582454988e611aa2a3c94b055d038607080df14d900fe02e803f07251516613811d0936254407e89ae8a8732ec38445418d060aca244c5411976307444d84888a83307444d877b060514fe5a08c268a77306c59f877d043503d64d480f5134d14de31c86350726074460d40c786de031c1db453381e62bf2298cc21059a074c10a452f85e23062234cfbd1faa3f9c234452b95662e1a1e6c3cd023113ce61082e909e5148e407811c828741d4843413b9f9e3f8c7fc40878276021c0a144fd859a13f460e451f9ef63e42117ce7b045e39f2287d05f20e9143660c80ad0289142e0cb81aa811f06043c8808e8a1339ec4128e7c873b3a9475640bb818602ec1ce40bd852e02f41594507849e094408a450585c20852281ce7b103a39f2280cf3704963ce2276c76d062d023e047880888d311a42018477202211e40d784ec89f3226427c44ff8ef62c441b644b9983e226c25c44fd8efa306a27dc317022d0326064830289f3227c61a44f79fce3ff227acc2105e213ce0f0821289e314d428d421f85d6087a277c38501320e1a276c47f20a213b48319079211513b62428413025a10640cb8265035513ae3be838889d3227408e44e785d63062272c7a70f56045a271cead1d85138631889a90992027c65d870c89bf19dc1b344dd855e03241c144db9842084c63a82c082c7189c0b140c581ca03141dd44d992aa026e4d3809b135d135e612895517520aca26ac635167e269a269c52d0a39134634188f50e0d133e0f0853d0a21133647584b68997309434084008993027c04d8708898f0dbc05d8302898b309c206849a8543309c2938c1b0efa2d0c1c640dd91c60a8206cc0d901ba0452261ca7d1516098a260cc27071a103404b809d071112e63c483ba896f1ea446e44af8662145214ac1cb052912b63db87b5022d12ae3dc851287930aac206862f079112a624a80d308d5129e3d887af022d129631681628943309433d8ba9080109fe3d7827e880330944aa84008937309c1c1838d12a2124e3bd811c891b0e3407c82ae891729ec542826289131dec1da4487956a2adc08b442392960ea2207c26919ba0eca206cb0f16220472205cb9b17090a0e60f828318b60a12115c25904ae0452113c22704560462204c0e9092a11aa203cab3184d101655d8abd022d100e7fe8fff04ee3f8c7e28fce8803309453f82b287fb30843d488e306e906460c88fe487f73f2c7f243f99f963f7a1fbcfa31f7105be0b78f8c87e33ddc7c643259eee3e4a190c32506410fb676a8eea867f3b5477843399d523afa191cea91d8905660ac8e96863f396c73940d781ae39b218ece5b1cd90c6e0d69085081e41ba0d6c1a9081e41ca0d4c1ad0352103482641ad863e41720d4c1ad0352102c81041ad835a102480541ad835a101c7fb41ad832210147f041918322100c7e6419182fa10047dd417d82fa0ce47d2417d82de0c8c7c7416f82de05f40c881ad1e7d05be0b78f7882fb06940be83fd1e0506960cd83fb1dd9066e0c783f91dad063e0c783f71d81063e0c783f11d55063e0ac83ed1d31056609a81a51d0504d606b819b1cdd004e09080130372056206bc18f026a397201ac00f001a047c02e81f70069023609080d7012609440464249903a08f419f42118f6a2adc091878d0eea09220ecc1210d16084209dc13b0845050e09d8de702860c746ff418f8276063c0ec8de8825704ac18d4415882a0c6a20fc12b083d121620a841e890741f48484481a0fe423a23fd07d211d11ee829906888f3414c8334477a02a06c2234cfed2005119e7f5900288cb3fb480044639fd64002230cfc11fb1117e7cc8fae88bb3e6c7d8445b834e3e0a0b5cef702d5115677c816a889f3b34770442d9d963b82215cecd1dc510a674f8eb4884f3a8475b400b80163a3a212c00b1d19108e6f3818e8277108c09d8dbc884736e46e9418ba1c6062a0d5d0e10315068e87190e6832f4384873415182a239da0b2c1511ce9002e0a8800b1cf1055e0b28e5e82a3108c0cb81ab0346055c0a88e2688470594731442182ca39820c5d0e5031504b686b812c8637431c18d441fa18a0c6a1a7d0c3069d1066860834e8257427c0954415a13a04aa188d09b0621104e84c83108367425c0d94411a12a06ca207d059063f103482441b1a04e06c20d7d025035d09ae811826b063e40c2135c26b207d1036205840d203a0c7c816440d84d640ea205d00708133fcc203cfdd080b3f24201cfb708033e8419ccf8b064705bc7ba41a79e8e069a0d0cf450341067e7a0819e86433cf40c8416f835a0c841918f3b02de3d32191c3231eb50c861908f6882d73c2c0b541859e1206120bfcf0502fd0c96780817c835b0ff40d683251dfe0ce47884325864a3c7a1fecee907f73b4c1fccebd07ef3a9c1f8ce9507db39fc0d2ce6b033704d472c418f9bfa050a09ac31d026a06940cd8e1f1bf6063a09ac1351c950c766f281d99b72373a031cd4d00c506d66a58062831706d40c581d921e1062e0c590f8836b06d418e81d921dd0c760c590f6825704ac859831d215104ae09590bc86230c44858831d214d0c4609590ba836706cc857831d214906ce09590b8836306c418f9034836309ac82141af835e0c7c81941af84d641020d4c1a9063e))) (q (q (ReplayFast.packedGroup 6 0x1442033c3310a6a2c12032c06500ce0e62338c97b02c513c625884f08cdf075c01f466d984e0e9c679838c8cd702bc0b68a1b093e10ba116c843183908a61168229186519a60748c188ccf3a8c758422f9cae0c7c60d8e851d0e08bc734831c84fb308413e8214843f087c6104665818e0472331cbcd0b262bf2330c949027a0ea225cc3dd026e10da1fccc1f177e20e425c84e907750d167fc8ffb068a3f6c1fc465f87c2272c612444f98420a2c63182c28857113c2158ecf1da23b1c75d8c891d7119766138b9b055d11ee60e8b9b098d02e638480b90e0d0b0612982c088f33e744de8f9e836306c423d419f836211e20bfc17f033d05960b28e888b530544745447b8b5211ea0d3c5a920c906860d08501034e3e1232dc1a11f0119660d08f7e835f404c0d7465781d63062320c0eb1831189e60e88fc8bdf03ac60c45af80f6189a2c6ccef0bdd01d603a85ae89fb163461343d395221902067c84107a500fe067803e85a70b3416984fd070912262448c1c8027003400945cf93be173a303c60718410d9e41b86730d160d9a18fc421063d19562e68b888ca7098c15588f10e15194617b82eb07630ec460f42858f2a1e44142864f85d6307a326cbbd1719171e60c82f10b8d192e5ce8b88896712cc25a81148c9321045c243af8a460eba323c4ad11b9191616482ca8c831a0c31f432785a20c9a31fc955175227f2266c6cb121a2134266463d938a2ef4295463b977a077231cd011035d189e3138c2680bf017c1c94627881a1dec1d346258eea0c5a311cb0f12ba2c02276c78109d917a641c85e88c33307430c836e8c431264235447781c6039c08a43d588ee11e21e8c3d107aa30ca138c13502b20a941178e68829730640a58c4d04e116ae7fc826b8b564034135461f8e1632cc38645239026148a0afcdf91bee057c60c43d59f3a0f547cf43d19f3e3e741e88c2287ab0f54611402d92f600b22e3c061028d0dd62e38bf318410d86610836119920dd21d9c3b319b20ee230ecc1905d6052a305c6c50cee20dc305461b97e6308230ccce505dd185e60f8eb9068e18567618ed88b07306c31a85828c2729d46658a6a889b2e742264611889a3092307cc270ef20aba111c223183d18364ea89d9022d182e4ec869706cd0cde76f83371d723b0a304ca7f139615ac01281168c0f0b0c62f82128c0b2acc154c40d1609059e6118167191e0aa22ffc8f50bfd180e07383928ad3272c2b44601822a0b541c945ff950e18d438445fd93962a0c53645fb81c617da2fccecf0b363b422fbc0a90729033606680cf022917d62d490628be70d2c1e545f1815a17921c0c8e716760e022f7c02514da25ec11945ed8dc21b7c08b45eb828a31740a345e997822e3a2f3c16d0795179621a8c8f0865178e19e811884cf018413345d98bb2309a2f0c16d0696177e5838cdb1601177605684348bb7239434187068bb30e9c66a83828baf21345df8b8e841f02bc056820e8bab127c2dc842f015e083a2e9c95f075117465cd8b8e8b9f2aec12145cb8d962a1c536424392f2108a11fc23f048604da2a3cc27022e10142a343fd87fa30822e1c2f7077516ee2e08c210b7616b461088e518390c6618c8c1c83f318d40fc45bd95662ef45c743fd921a0ff22ddc84118390c66420831887d70fac613455b8dc205220a9c153004e0b8c08c4549935e026c07d811c84ab156c12a8c1e82a730640a980a3029509161ec80df0922152211ece7b1cfa08f412281188b73127c056842e875b17342e08b84830f309c4a58186873730941cd8c9d075916ce093811c8b5f101421145ad98421b2c5f7835c88d30f9c2a885531f5a3efc7d38468882b0f9c20a41ad8aa2154c0318501036a06b223bc55108ed10461f38410835306d42a9855100c614040d4907684d715441354421836a1082190c5010641067e280819e834314040d0445b8a02116a0b2c1b502c9055e0da815682a306d40a8416f80c606d4280816e831f06d4031818e82fb018c0da850102fa3ee206bc063036a035a0d2c1b500c606920cdc063036a066c7754159836a018c0ac4135836a018c09a4087836a018c0434429801610a2213c00b084d06460da850100c60642242c3e7090904ae1f3812a883f0f9c20f431187ce0c42209c3e7082511ee2a9847a88f3154c23c41af8aa206ba0d8c551202e06c22d5c553209d16a62a9905083bf1b0c3638116833b06740c141db83b6077c08a45a78266074c60d45a583d207ac08a45178a2e31f428d45a1866e3a8c75642df98360c1c317881305bd166e45a88b10239166660e883302b722740ad420798360b340e982068a832efc295cb990a550ebe60d83af05bf335416f41e58a7a0794288444d95061502223c447089a30ca2cacc1f177e1e441dd413b984a3f1c13b813a8b1b2acc206838c8b1330840f082e90585160e47a83848583308417580d10581160603181b5026a0d54152457f8a4e074c2898ca70a2915f661082cd03a607f22b7c3c3078a30ca2b5c97b0ad329fc536456786923e442b1cf731ef515767d38fa906923dcc1f843b18762339419a455b907630722abc8e31839153e6138b99084b2534157400b836a10942ab8e690aaa153c005455782ca002a2aac22f1ca9154e82283e9208d06d670d8c2707d63872031c0630c7206d22a8d01b2032) (ReplayFast.packedGroup 6 0x1dec27e4159984e254c0ac42d78b46165c16b4551903a209408e450b9d9e3b6205dc0f701760472139c273030501462858c2080430084028450b85920b7416145058d9218ac3834501929a1842230c8a10769106661082c90a090f9e13b8fc48637220443e8afc813300ac132850a8113022404c880284eb06ec1844271883209920dac2750db503ae13a80eb04e106ce13a80eb0b0106b613a80eb0d0a16a40d640638d0a09d407585a907ce06d42a985510a02018c18d81b283531a1413a80eb0b5206a21fbc68507ed10a6342846084db1a14136416f81d609d40b7418f81d609d40c740d781d6035a0d2c0eb04ea06920cdc0eb04ea066a09ac0eb0269021e0758086854b09d4152419184ea10a2005c27500163a7c75b412d8d0a09d407585a9032100ae015812c84cb00ac132464b8d0a3ef2324c2751d3918de13a8e9a8bbf1a147df43939522135a028c0510725168607b820489d31e1c588844a86bb08b4129835c893b226c2744469808600d20bec2750d0a03ac7c4817c88871dd432e442786720cfe19f817e878b2e6c32443bf893a0b621b7c9550d6d0cde4e5864a805700ac8688bcd21a500ae0158c1e85333b2419b42878cfa0a1610280e484cf099c61140e58e1632d438740c981ca0322141c8a10526307a102c36f040a0eda13ace91045a3a4a11bcc1f1d763b1c2d0420d87d21a4a0dec5f520f105666138b0f070500a60148c1c809f0fb4190402980521a244ad8236808318dc0278c1a8053210401480ef184203b435c8c27037a1b8c58783eb0542012a014c0291f6a210441c8ebb00822fc45bd9093045a03b4369820d0bbe3e244ae8fdb01de16cc7e38dcb04aa10840a88e911d3a109c36490bf1dce3e7c869808100fa09d48359055037a1b8c42b885b10ba395c1178ed11d463a6c333842d1d5a0564763816b066e03e419c8ef31dde0fb40c2817f0642068432d8f7d08be3e547c8826d08d24014527862b0e0d023605583df01190836040807d081a309a079cc2105d611dc26d404181da00a40798b8c8073045416a81bb055900a607686df183a210461086e71836149c014804b07d606f2014c6bd045a1b9c60e8839108230844ef8c1b03a61b7c3448c2313ae272c612865f18320bac1068c1905d6127c0568c1b03a6149c1b580050dd210dc2dc84430b3a00e408c81b70052015c16782c900820efa106c1fd041a03b442e81bc841b189c31586c9150e1c1a022c6c9150e25ec53740418a5a04da01ccc1b0dd20bac24f80ad03a6149c1b5803906d614b41e2837e8073010414282830a6600e419882990d69010660d8041008a0a1c10682cf026d1ba6040807d0bc2103461346e781da1b8e6138b0f0bb11b7e4ef80ef01da1ae43448c1c8dbb10dc62d843881df03bc07e85de837b06f461346db81d60d5460d823d02be09c236ccecf051e3b42346c2931d463b44756861482b303ac1168e91000a1a341528e7b1cfa0d546408c1b1cd208f40af81591bc51b5e61082eb01d2136a36ac2eb03a60b3406885c1058d1b4e07881030bbd1b4617580d10af91b3e29f85148d1b306412a831d1cd21a34367816d1846127c03086d08d1b1a34077895b01da1ae43448c1c8d1b03b42ef80fd0d721a3460e46d1984614f41b5837a8d9f020403e85df081a309a35dc2bb099e308a12ac6bb01d736d46db80eb183103e67578ec30d3d03b607680f90bbd08b612a822d18411a3611b868889f702b427d40f381e61a32366c6591f290bce6128a910d060bca346c08100fa177c2068c2681e73074611895d01e605b435e88411842170434685970ae216e460c46c185aa0f5a346c5d90706306c29f868c873f30941798cfd073d1afe2e086b48d7b307c41c8c1c8d77021c6f146b98c5625ec54389ac8d6f309453f82968d6b074c359c5270a291ac631388bb089d112e5818cf7160900ee2258a3900751abe1a5859f0b711ab661088e506b90826610884106b9012605686a8805f05fc76c8eee8053306c0248209005e00a40a343db87b60452355c03304f51aa62178c9d086115ee2bd8b828d4f04ec13545b3950616ca226c44d184919961a686648b671a0c4fe417f8b5205fa190c5a9064106162d4818488ab16a422a416b8b5205aa0b7c5a902dd05f62d4817c8af733a45c6403b8b66046201cc03b00720832098c57b0261187660c80ad0c391a963c583e287c30f844e78c24840f11bc1ec846a83db272c0f6404b9836012c103439d9dba0cdc1a3839c8d47306403081388b87085413e85c28d43166c60e43fd8a4e074c289436d86da34141fe469f9db63a8c19c436d93d2279c1b643fd93d2279c15743cd95fa341457f40dd9066308448683fd19a20372097cf9d1f3e04bc1e6469d973216f234dc4f118ee0a7234cc58d10a617b22b5c6e10ad500f660f82eb050200f413d469581a23062349c4ab02ed1a3e293868d83a605da27dc2eb04f501ce03780730f4e1dcc3c584fa806300c4140468b815e0ee22ebcbef0bad1a264228847022d0b167ce82c51f3d0e5e3bb889b101e0e5a273c4e709b516a677e86271df505462d481510d0e39c20a8c1511d111a1e73d8e7d190239a2342cfb51f660f844e78c248ceb30745cd836e89f7101427d4673984e1df44aa85a786da341415744ab8b4e12ac6104669921a19a461043998662)) (q (ReplayFast.packedGroup 6 0x124a0ffcae90b8505c6243871d183e1e4461080e903a6106460e839307ca1a0c3468ba912aa0cc429685390c420c8c238841708da30cc07d85850bce2c0c1d48b13055e045c0ff8acf106a118207dc3d312aa05c451085d3166a2cec07d45dd98360cc4611852d0a6a14e460c82bb12f6299c6108c23183a0e4c1f286830d1a0f4c5d4897903a629fc4aa871d01d2307c31084190f2211c4237846d186617741f484bd097e041c3258585055e179c59d8987079a2c0c3868bc70555194e3ba866c8bbb25ec15d85130a7e05c437d43b98b2e177204fc68307a6308453f8955144205c42e98727166a2cec3188c19135a11dc04f87210e1a1b2407d410b897e12f461084770e42307c3c88561177e179c1e6410792f225ec1e98c21144205c459a8b3b01f6094c0798c1881f7307c5e587910c160f3408b8a0507720ec448e84f8816f1a341e98393175230840e98a7f12aa0cc4289853f061a198c27f817107ba1bec4d3809b135e152408380fb018202dc60c8683175230840e986eb14da29cc385810b09da23ec0b98653090e0e0a375cc210c821a7436286eb183e121c15786650f220e0c1d4822d15d21c6237dcba912aa25e41578c230d8a3064325c49f0c96307c2cb85f08c971e4437d80af0bca10dc2d1864a82e325545d484ff061a1a0c53f8a270a9207244bc863102e20abc362870c855f045c2438775055d198e29a8c22864712fc25e83e91842074c23b81d108321c841688189183e1cdc2278791059e127c05486b70cc612e207cc32301f11cf63c383cc8e7725342e947399732175a047c08f12be12b20cbc19703551cde60f879118422ea45e5844b18322bf4611847703a2062422784db0d062a0c31386510c32281456a89fc8b5b308442088e50b590d8e6108833121a0d8a285c95d07990016002850a8e6b185c0bf4733952218ac2ed473186d2188209fcc1d107a239409f4715810e378a0e3c2cd038e1c52397c08706391cb67d586488e3f029c1ca4611815e11142f240758c221a644bc895f00e919862e08c2106ea307442086608e0b3dcc1f646b787ba04dc21a469f9566175a330cc210d961ab2325c16d07990fc67f48ffc848339ec1208e7c87db0c943258f8907e10e8653f86b7197e0e82002cebb183e0fb4002869e8aa31c1473d44559cf6154473e407792f201dc330407380ee213c03941a188aa06820b5c16b0341116e22a845a8bbf05ac22d41a38056068a0cbc02b032d10a62ef84288dab177c7ea46498bbe3f4a0b2c1650c9105460a88648830b3bd40c246379d0e18da2d1cbcd0b46307a01cc50700711ac62f28c2288a3114461045818b023092327c8410c9d0f9e1f38c1a8bd717ac612469d8c821a7234bc2530da90db61b68c2685830b0461045af80fe16ba03ac07100e90e4e1c98c2489db08b435844698f4e13b206ec0dd184109fe4248ab70f1e09fa1a2c345027507460e8846886431c7c1904223983e212c34b890d0445058e32181628337066c190472b9dca05fa303c90d1066237219fced9067d03e630380f88773307c3c7883507711ca636286c9022d0f8e3c683e28e4f13a4392c1c907a51c8e15283228e433084175825309b51c7e751819a8e3b30842e2871c8133104c208809884cb17d482f907920ea422c843841304c91c7612986d6845f08bc31b464b9f52192a23ac5c508e90d8648683608c0f181c76c468d872632841e94005854a0014346823c869f37e40b08df684cb04ac208802b069e068c132818a8e37127c1fa47198ca2136a234c0e708d11c5e33586508e2b0bc4163408b813a022c4014127824e04ba37fc6ff1831181e1a38eba81b7308430381e701b606220a6cc21029a113c12d84768cc705b433143f787ee3062249c62705150bee24982fa8e0f12542ee43ed9d763b6434f87070bf10a4e19083ed051f3b3c76885f905260a3c19d4713834e41e223ac49106d211d237cc2c9058d06d66e58e570df20a9400281b48e0f14241524097812e1c1a15ecc2105aa0af2388cf910e051c3e779818488a320cc47283a48077114401d47099d0a18da37ccdcb1cae306c15280eb0a060c3a1fac3f50df11c161248e7c8e073e9c3254701973a211c5c246ff85f205ea37ec31d05491bee41b817286cb0f041b246f9815210ba08dc11b000d1bde1528eae8deb0a9419c42e583c60b9223ccf9d1f3e11e44dc8c348de70d3c13246f19efa3e4201dca3f00751bbe7d3864b1f9d15762ae864a8b032e642c046ed84be2e3a21cce7b1cfa08f4092855085cb10e421a833d05c905fe777817e8dd30d0c2174671815a00f20d2c1a5064117ae4aa8b9901790f9e407877907150d167e88fe3068a0f9c7fc427584ea045223ac3ef08ea037c23543f7815a17aa0bec6430ce105be0b7817d07ee1b9e1a48f728dbf0fc41fb46db906a20dc08b4315983a2ea418a42839d9e0a0c76840478426011c145464f984208b441c864f04251af617580e9042513ee27d8c1e89530fbc23a84a8862f1e2c18b46b98efa1862333cc271752254c33385b28d3b1b2c10f8c188b5339a42d44097812e1c2a349c839183904fe3418ba9027d1a1654187068b53035c2d443938d060e4a333c10307050266095834f013118464e2869c8b530a942a580ea8abb3e246118f7d1f2215722c0c9550565154e613807b00fe) (ReplayFast.packedGroup 6 0x57633e834c800f0b9c0ae80068127024c2fd460f983623ac3d482de8bef309c3be8b9b091917964208b9b170d12865cc84a088f730744208c1d0efa238c23d4327864e045218cc1410631051e60c849f028d17763be8b9b0719145e28d85170ba72fcc61045d184ee3ff2008c017002206ec2cb842e8b9714fc289403d807a04622dec1d30f723082255c4ab0a250af625e84bf0ae60af22c8ce69183639541aa86fc8a9b0d6c14e45499296174a2a0c22d04a60772299c839177e07720e1c853038509d66128a7f184e2e6459f836f0bd609d2298c24b073d13e642085d0819b3064066811500b604e2207cb810d31087604b821c844f0d6c20741938326089a226cc251396113226bc0a9072911b65cd83fd93ae16f2064c4c701920472184c5970b7107de2e083fc82d311b44d8816883b712f4184405f822a07dc0ed805e873b3ab411b8ec9073909ee3ca879104f5135600e80190146078c21a44cb983a23d435c44a98d062a0c3854361895a0d82250cbef13962e1204dc4730135125e290851483373aec0cd4495984a2734250423d847a0d5460d42e3977e168c60f80ad05c50ed660e8b9b0769124e293854c877b0ef4613446d89f226cc0b44461892e16441a943c1984e254c371423384662e121bfc3c106fd03ee4e580fa884709b423144178cf2187a113c1cb044e0892207c66f02290dfe19e837e87df2ad439d427592aa2e6413a85490c5a101430743bd97520fba065cc1d0eee0e1c06583bc87ef2cfc3be821683db21045f781ec87df309c59f8672877f16741df43d390820f3e5ce83668793309c59f8773157a085a1e3c02d0a91099660c806105f209921dbd09308250ea61e482ab0cfe187a1d1c02d09a90e862c78c3286db072c35943459d5a18540bf43298a4e0ca2132cc19093e0fda0b3cfdb068a100c13581af04c9016602c83c702cd03e67518ead01f230721b3cb891a122e121b1c8e50d960e8a0c2ced903090cde36387328667103c60f4323956e1e3c5824239952208e2181cbef066d0bce67d82f2855b3eac2144297809e0d1c60e427592aa269a062c335018a0eea139c0d10a61068e4e581a28487308412e80e309b508e6282813c84330b440bb41d787ae096c12e81d6818b02d4062412f86e212a2092c12f024a0b12102c2f70cd2136a0ebc1c507f9073e7568616838f308c7c483490e2103165828533018a04720d1c013184e307c3498540824f068c0c540f19842239436583628027004c61340c7818e307205ec3ef0179036e08b87750605034e0fd819c817b12541dc40b784720462055c0bd0a920a5a053c40d0cd9027e06881c68027308c330809f00263264053847307ca026c60c40a79932307460d8661013e02dc0098ba914fe25541d084a109ae132c0a080a7024e3062053c3ef028203c418481d7039e036408a82590559026e06986208027308c05b809f1836326410c809b0026306204dc2190a7214b460e80b7013e198460d809b013e02dc60d807518421a5c60c409b87ba0ccc04d81d303ae073c610827504222fbc09082590156024c1ca85ef0c11026e1ee8597175229fc4aa81770a7e149c29280a70422036c5d48a7f12aa1a0433d802d01362acc26240db93fa11142f88c18814f0f742cb8c21040a0b3412980db00a22acc32e813707d609cc2f24013897e12f433780cd05a2096405380128433306c330809f016e307464c8ba914fe25541d084a109ae132c0a08219024e306210cc14114fe03c40e981d7039e30840dd827504220964156802d17de17bc53641278cde049c12c82d0824f12fc25e866f019a030a078cba914fe255407881270eea00b2102cc2104a60af20ffc61113f9049e0bb853f06d9042e32d8f948207049c162407594fe2fbc03a40c78d06239406340b7983e03ec05b40f182ee14fc29384ff0a91030e25f82d1037617da05bc09f0cc2306c6118c991832308416681d3007e0344227818d04ba096c25e8274813f29fc198809f0d96030c60e8ba907260f4c346868311ca1ccc1ac85db07ca18c4081813f016e14d461140b781e20f4c39380b7079e121a078c597021603c40b883cf015e1ac2085c8410409040e53f809f0d9630742ed863107a61ccc472868317520cc460f88330cca0edc078810302161e445818aff090e22041e74171890e090c08b410b8a6a308a083c40d090e2c1207dcb990d3d030e04f80c317de172a061c09f0d9629fc198897b12f2308c29a8c1d07260f4c34682110bb6045c31883cf016e30641ee864a816f07245028a090e79027e04f80b70a6a308a05bc0b71932308a05bcc19183a1a0c1e98ba90cc2177460d8c2103a629fc4aa871d01d2307c3c880b7183630741e985dd14fe255436486c5018605c461140c38d921b142438c1d0d062ea461081d307fa144c29f85af134e026c333838304321baa05bc0b7097a0ea46118331183a14b41c9853906460fa438e83e50d1a05c407d864a816f30840e983fd0a2614fc18684ff0a92030406183670e16121c157862709da0e0c0ff8422813f027c64c8c22813f0cc43308c1b013e198460d8c2107fa15fc1988c230a5a14e460e83930646306204fcc1d016e329c04f84bf097a1a341c98c1b020e0f740858c18813f30641c9833107d212f465384bf013e0f74346810a8753308408f85050312)))) (q (q (q (ReplayFast.packedGroup 6 0x3072029cc270d1a0ac40228c1900a6098407d8c25041e1aa2029cc1f09f616e4019805308ed03162218c2681472acc27c4093859e16c4294813080770f7408a81890125003e22e8f891f29000660c8573183608b46f18087045e12dc00086cb0076003c60e403b983e094c60e86ad17e6072c0f28c22802f2a1c3658bef004a008c323400f983615cc6f18087045e000425b81cb074a079461140019bc6021c11780f9002e15cc72b8c1b1cd2073c18e82a5036a39ec73e80190cca140c2848241184612dc4868c1d074a209c4108791001e08b4333822b002a00041bb864b0cde14e461380c517ce2fb41b1849f03b606ec1a1824b066630943418ba9073e00ec1a8843701460922062c90d0d960e9447282470f2208b446e835d095a0b8c1118249093e03121b1cbcb0a1619fa199c1e3093e1e441dc8333015e10d41b1843686670ccc1d8889d09aa09221b1c16d05cd0d86030853d06f5079600781e5052a005411540c581460d6c333822703760d141a185a3086e0314223852504190d1608a81bb0dd10a5629e85108023127c05683430021073e60e8e57183608bc18e834505060a9200bc0171845036612a831c802f005c60d81d301b208bc38a40d99dca05fc0e78017183a15cc61087b9183608b429a80d918ee145c1b14017802e021c6f140179cae306c11780f9052a39a418e8de3036a005c1b0859118450d8601f8c22802f08bc25b80f91cae0a54734831d054a30744728c1b05060d14486822d0456000461183770d360dd464380170d860d821d2c90d06ea321c2284017845a0dd464383a4801f003c00b822a852b08bc25b85fd183e24342b98c1b052a193c1be8c228c9f08bc115837718450a5614a8375190e114460e45fd845e12dc2b985fd01b2308a2fecc1d04a6306c116829506ea1742228c6cb08a1174636586ac8b23003c006835a868b307c75d82531d463b941a24005800a05fa25bcc211dce16440bf422b83121cac11581ce884f39c4384438f871e309a07ccc1d1d4603e40bf842704a63b9220bca830d8a105a0d7c671183d067e48684b682cf2e6c559869282773f6c7e38fcf1fd217440cf813b035e17d4240816685db074c074864f18390b7616e82ed1865169e2d38c26884b309c55a8424858708b442682c2887f0cc435a43e39d8e3b721cbc785072d08fe5f785fc808b01140748c18816f10fc11f80b6808b309c5f785ef008a0d5c0a487b507c63072185cbbf06151ac61b586be8d5714f41b5836c8d330dac35a4387977e13ea112cc1b0a7e30742fb8386827b309460e813d04491a4e2d1859717151a365f78c2715662ef44eb84f9183905ce4ae86d301de05d2072c8e501c903f607e817280fb020403e84c50a7e05da340c8e505c519fe08e849d0d22225a2b5c117005a15aa22bcfef08ae3fc21c7c38319ae0e3a33dc77d0fa119d629f84c481cb19f4072434d98361ebc1a6467383aa1002337c3310c95198660d88e30a750a0e73e8e7b1d9e3b4414188b504910c5e27283168c9b1df412c45a18506168221dcce107110bfe1ee81e3087502d61dd80b506690936048880681ab03544d2824d05fd190e55983c48c1b306c31a853a8b430d1c2fc8c1f00061b6408c435980da00b41ac44618c86201a1cdc2ed0a721182082c35b099d03fe08280ff073514461ad85108b33275c200459184a6073e60e8ea3039d085617b890d04290ec660f85a30f220ec22c2c405078915c629f81768ad7183427f4427983e3ae41a3842682730f745c2405580aa04e21a9c4a306a513f64d484d799e626b2171cc1d0cfa166201ec5a3177e0b8c26a803c896b0de434d438798361ea460e88e30a7e309c23d877d0a460e1a252c4fd023910065de864d19d22e0a1d0c26b04ee3fe21c2cab3184d0d663d884a483fb190446381fc827b04fc09e42e78b46164c1e642599836129c1c241e586fa079212bc4b50a21089661286cb1506239434185a106b107fe17c8061044906ce33b80e482e70b9c4d740eb8b0a0e8206cc25704b20d6a04dc2550b2101de0d980eb183501d606c84bf0ae612f42dd84010136272c6138b990ae20fa403a8bef0bae307c03b856b0136272c6138b9914fe103c03a89550ac215c40b98211183905ce2f681171846307433d817303fe1252200c6c11841036660d83bd183901de03b816d0cc2308a04dcc19139619bc25f84bd01b2309c5cc85730ae216ec611809b0802050426b822718360ef460e466f86f2308a334c62711ca0a2a0b2c1651cf605440ab8e571caa31fc73e4075939601d2157c2af184d0d861b08c208197032c60d455793961ce218cc557063117762ee8c2685c72ef4171454997de15a227fcab50a910dfe1bf8c2286c70d8c610432986d60ca202cc059184512ee27f8c2686df0dbc612419d8976095c0ce43f3971634045c243b38766307a0e1c7b50385076e1f981da8ccf0df4337407780e201da11ecc2104a6014200cc01b003208f2332c01f003a08f2331c9e109bd0cbe53d832f0dd9168604b85a08cc30c2460c464b8a2231dc28d4621984e2acc5cd84c48c3f2acc3264037806e1aaa2d4cc1d0efa1a2447a86748b2316a42c846178576172a30acc2303960aec29e851089fb1de427e461190822e6c5c54583983a2e6c244415d82ba30721a6cc1b0ee2160a173ccb51355) (ReplayFast.packedGroup 6 0xa441b044479bf21d7c6fb44438ebe090209cc65f0271088e76882231d9d01ee03c807b05890a1655982848877272c1b3440f977e0f8a192cf730e0a0c941b0427f84fe103a18eca850639035628c80d50a2110de4718b3f0cf510d62c38576832b04740ca849a88632704392442991621ddc177442597de0524536437b92a22b8a0ccc8410ffa23943658bef0fe623720c1c72306f503560cc80d50305028675d80a0860b12741824421984e2ea44a685d888230aac120440f82922e6c34f4409898e19d20c9c84117de11b208cc19302310efe2db83be87df0de41e54305860a04721f2c70306c10f6e08583da87073dec1c140a18dee02821c1c35907050dc61b8846f081103963ac80e487c72acc30840838de6424c208407f80f601fc041827887c3272c5c743df87ca11bc39843db8e5a159c1b140a19d860dea018cc19183e028401841c7838e1c120d9c8e503650f4e1718ea507390f2e29e864a86a33dec1a843b98d0230720a5c431193e10da018c03102950ec660c82f10d4506de60f81b7014a15ba0a6cc1d02ba189c472814c846b2efc11a43a587be0f6a1cfc0770dea057c2a843338b3a0cca099c1330b7a306a1c6ca910b010e1e148835c8137095404d8e5680930d2c2cf849f00910e0e1b182919f123e42013cc19015a009a0bdcc1900ba05ea052c0a50b160a44140428b8c4e238c14543818efa309a0aac7b50d49015660c815500a9095612a87090c6e1a1c06c437b9d463074017817f068e3aec37a4373984e254437143358b260d2c38d425f98362cfc12f4301867208da16dcc2306b60b6c08a41258cca0492179c8f50c19072e25181ca84bf18b4180417980c205e2089cc1f121a0cd2088cc1d0d062ea4265410f8c6a2a1c4d4410d97d60444087810d0226097c0514087810e1c2431b86870e5d0646612895517520bcc1c9404d832201320b5c31f067210ac11b816a827704ec612403d977a00f21b1cfad0c910d867d686d486bb3eb4214400f8cb6003a1acc65b1f2d0d4e32c800e86a319647cb417f9db605fa0b2c1651d610d160b28eb280170594005415182a23ac219cc1511d650c7e0a8800a80ef01dc19c429f80ee3aba12ac255063d07c612a8420810f021c18f40f98dba03e2006c00d03e108be36d829e816f1714117406980d202da19ecbef099909f6168827c848b0de412242ed8b920bb219dc45118410cce17a8352863b2e941c041fd845a07f218bc06f06b109ce1398c208043039c1b981eb0041024e23e80928617270c1f7422380f6088a181c97913aa13fa097c5bf025d0c0660d88e30c990bfe5598532809b10ac02640fb859a03ea0b5c70f02d50136026816a85fb127c0a942e3983e3ae41a383e2852f2fbc0cfc8e31066067c365427d87d20c2c613419b84fa306a0c7c18f033506b61b08c2283370a5c0cd41a982be0d3c19d830e803f06a40d690888037007c00d42d99832018437f4153983e306405682eb035e054a161c66705350ad661386250eea2bac1c642b38b762fcc1e942b187d2155a153cc271752109213ccc2717362acc310811d19e616ba055c4dd0155070660c80d1038209e2152c6410d96084a14fc1170ee20c5a14dc49f0689051660e82a5183215b42ba85650ae608b415d85ad04ba096c14d86c513c2182c26f80af093e19ac1a2842f01ce01741a58145053e2efc3c88399079a309a14dc2a50536306415285ad04b6097415382530b590a9e2b685750aca15cc11682bb070a1a6c32581d3184e0cc430b851312f225ec0168b9b0f1e2efc57e82af02da092c19380e700ba180c10082150cd60cd214dcc1b053600b2152cc1f04a616b460e429b80e6309a021c1150086017a142cbbd0bc909f621d838a849b252c08b42498cfa07e2123c6cb0bb507b60f68d09060509162e482448483150c3864233983601c40368b3f0c5a0962117c49901d20f94235422b832e173409342258a7e149c6138c1b11ea13aa111c0830d4107fe60e88f5060107c6283871e83cb3e24611800f08be1b9c32c401b80360cf417f41cf8a5a125a0dacc25036a004a0e5c2fd05b106d612582b28263309c55940fb83a609f207cc437079602bc2d1833481ab07c40ff409b9cd20d54213404d873a1c3a022c2e10df1008e54380228067026c5f78c27156600cc15a82b90bde05dc29f80f9150e01145cc823f139605644aa82bb0d7616345c7838307322bac09880790c62024406a89a511820932022c04d183e2efc14d82b505720a9c1618c271566026c022890d183a2fbc47284f914a2005a048c0790c6203544d2809110050136612809b01f22a1c2f78bef004a00cc15c82b502ee14fc6138ab30562011407d8597081e30745cd807d0262000c0268c1901a206bc2708a510bad03ee04d85ef17de00cc15c82b502ee14fc07c8a87004a03ec60e4131983a23942f786210cfa0a140688c1881f72a1c5f78c27156601142f788e504222e6c2a9864301f629443db817d0c56151460c80d1017103e601982b9056a05dc6138ab30d1e089204dc0e9183101363468c2717360114130804d10822e140b383e105c9014e04d8338809b165c1ee82e4806700cc0718c18806730645f78053009a0fa461382b101ce11dc168803301f2184460e40fb829208ca07cc5a3070d014e02985a307d215846138bef0c22)) (q (ReplayFast.packedGroup 6 0x30842e0822103a62e6c41c85350962164c1a5845d0a32160c29285210412195c152804718320bd409b85f28413307c41c8a8714de29b4270826116e22df42a286a9113a1a2a0eccb9b13ae182c2f4806d0809005e60f80bd150e307447286cb106600943038017095a19dc0e381d9012e261c3104205828618e205ecc1d0b7e081460c825f184e16fc61286cb183a239460c820506f20884104839b006602dc0e9804508e2064c0e781370179097e36b8221184d09660e782dd0df230ca12bc5790869081660e8c1904ae307c3c88c1d0b7e0de441c85ad01d22a1c0e984b50cd2309c5cd8ab3177e2e3c5308a5d040a093412442578442309a126c63109c2132426b4249984e188430283310d9d081660f889d016a0c4c10242239842243419d422185e6306a0e3c6770441040e6e58703038e040c190419b87f60e820a1c27707e10266105906b037a422c23285ab07aa066c04c410d984a272c08640998132417c0a1421f866213a20a1d06b0416050a0efcc2108ee087a0eac097039106ce1a98383036505ee2e685d2810f021c7568dcb1d8600bc0bf822303bd0586073817a81af111c06b406f82a2062a036c06f00da1b241a041478d92075202bcc1900ae05840a341d58d8a0752123c0e907bd078e7348c1b1cae03640f1415f88ee009a081cdf91bee057c3ac810284670ab41c383490ac5078e37a854b03c5085e0f4825683f30d3c0c741e39b96078c37a41ed87b217241b841e38a0601dc1cf8081061d077e1878076813707c404d41cd9072275c5e0865483972acc0d541c1868a08da0d9c26d00573f6c13b802a83572e7441c8bbf07c1018e031822a824f3dec2288291035500ae2318126803f417c00f802a82af055c12a41058d1211b2032c0651832308417880d1039a170427a825d0ae6041461141a786ca114c22c8c3280cb0194613412787aa049a0abc555084d049e27b847f0c72055c0de81272116069a0d5c3d50c7211fc0de81572116065c0d3c41300c5066e0d38480833317d42404195863e10b2005c00b0859062e18f842a82af42fc242412ba17e107a031d0bf04e100ae031816502ae39c406c86371d5a0a6438786cd0e5a3f9c7fe86390bea41e4761802f1ef63e443818fcf1fc63fe4135905f20ea423418886f3001610ac22d835304da118c1ea84830256062c01590e88317062c0d585cd0c35061e2048c1c82f310a460e414d8a720efa098c6c50cc504361c68c24821301b412f406b8d7a3082006c0e3001901a60358068814b029460f41018b3a072a066c133095d032e1ed8c228193095414f40c1881a0dec08e409f89de131c065811c80cb01040c9405f9f3e01ec4bf897d065101565418246808718c4221404180823094420810d03da01d44208041184a309c5ce89cb0d9623942268683150612a44a98097056e030408e877b10e10106613804300820c64420810d07d22e6c5f7813900be06642d68c1901a201545cd83e90a6609fc2b9811f0185015660f816700ca30641788c1f015a00dc06881e1097a15cc01c8055058d01960ee81f90c85016e31780c88083010460f85ad00b6308a020cc270086066408683e9173606cc3be88e30b5a14cc0208c2280bf16b415c804318460b6414b8c1e808716b40218c1f1846016e01982d88087010c5f7840f184d010e60d80430b5a04342b985bb013e3062021c0430b5a307c08684bd097e306423b82d91845010e0868c2717362fbc2d681e10b7612f425f8c1b0d96210460c82f108ee0534244805b0086308a02dc1870261015660f808d05aa0ba460c8055019a02b40d7805b03c6040408481c108660ef40324041897a12fc60c847705e2309c59f804302f202a402f80410435061e29e8c228263308c54384bd097e306423b82f119520fa40f083b102f20184054827d06b614dc3678443032904365f78c27052a066410b8295046616b420181e1021a0cac29e8c22821b0a5461381df183e100c23d813110822fbc0b385ad04a60f742bb86cb156606645cd877d11c62cfc35d831d0c420c5c33681870c662c2c08681df183e0932086c4ef033609643d7882d13c21094086832e84670ef4612421787c6190c0fcc9df13c2129c5598b9b10822cfc15a81170ab60c5a0efcc2703320a5413f86cb062d06ce36581f9167e18d412485ff098a1ebc04e8436826304c40d985ad048a308a098cc27052a2cfc3be8c25042e04c20d9cc27052a2cfc5cd88410efa238c55985a7129606cc20183ef184506ce1a6823303be19dc0d983a310f5117629f8518871f30944e58392865310341c742958806306c14a824d0652308a126c4030c2a1b2c126826518450936543824d18450a5614a840318360ca46114295984e307c2d681e108062fbc2078c191836117404f825b04ba0a54611445d8806306c30a86cb150e308c126cc2715662e6c20185ad03c200cc2b883b100fa138412644038b5a309c2018c1f0572308c16c4043983205e40548042802f243400b440397e616ec207431d97ce0c72119cc270efa2e6c4728b3f04660d342a342fb84c60e3a0accc271752056420682fa874702fc2604369861e378c06b424d81ca09e20fcc6cb03f22a1c18b8677049a0e8a103c5c5040d0a467ed8290840f12441b482068523100c1488fe688a33f6c23384631fce09dc7e283828523) (ReplayFast.packedGroup 6 0x308c7c48b9b071e3064024853300be00948498ebb041601fc835849f015a0bac6f190551dce3dcc6e581f1004615a45368fc70cbe01ac315824100ae00f4077830f00562cfc72b8255019204d4180816b1d86001438781b28057308460c82eb015a090402b804900fe41ac24f8de3184e2e6c7738f7303e21384058828f01fa23d40ca87591cae3a8c2ef85c704aa021c0a8839d1cd23dec387835906a600aa03bc49f035e0b92035cc19093e02b41758b9b0d12045c0b381dd024616e401e834302bd017e613838f183201248498ebb20d6127c61082eb1bc608847738f731b9607c432b80bd004e39a404d8ea3038205ac756870f1d860d4c366802b005e001406b828e8057309c105807f20aa3dcc7bd82331f2200ac1b0836300be3f1c1de8e5680a3005c6138c1f010100de6118c271566309c1108c21013a02e40e99093002e0e3c5cd90551dce3dcc6e581f100d6401406a906b00fe082c2998ebb1832378c17580ad093e113c26d8ea30c4e039c03785df006e005c1c78b9b0006006c0918845074a00f40ee403781b62cfc2b88e5704aa0c043878353006e168c077830f0bf2021c03b8f7b009e014201bc49f015a308417586a9006e0d0c07940ef8052077206dcc27173613145438c27173619f4023870b004a252c3ab875517c62fa417d40d5984e02741c78049183101ae6138221013a30840e9806b183102e6610865709cd027600b8c27183e020204cc52f0549011e543867d008e1414344408197360bfa02fc703024a040a028c3ed06b20e1c093401b950e18c405c824c802f006c5f78016808f01e404082868037307403f8c1d00360884613401b80be005c1ba8c2103a601445b48b7516f62d847738c1d1ee6372c0f88c2720aa010c023809d200a2a1c34e909318463e2400d8c2103a6308c27982e91832090c07382d101a9006e734809b0672062c2ef8c191bc61c841758243089e039c7518627059e0b44756839d0ae205dc387820303f607d41a986cd1cae39ec06c81831ef608cc06d8173061e063c382832501de0aec0a6864b1d7614e400d83dd04ad006e0c783d105961b7c22b848f1fa2050c31c8099025a16842cb80ad003503be27082870275036e0ce854c813b017c00b83750dae3062023cc231842005c1ba805f183a309c02180471831017e60e809d00be307a05cc1c7005902c605c84e10239027660c8c1f002e2dd45bd8b61183a309c07780b1013a307c0a68c22813b306c47a8635167e1df42fb8389060a298c04e85fe8163309c60f801716ea2dec5b08c1d0162308c00b8b611832307c5bd83751842074c227862702ba03bc60e8c2716d22dd4543860b17c62fa409d84db05ee043c318824d0d92036c67989ad02d21652087cc2701fa04742b884b102e502c660d88f50c6a2cfc3be85f707120c14058810e829b2d845bd83751842074c227862702ba0aec6138b6916ea0a74543860b17c62fa4531802d0f221dd4124866d0c62104206dc9a9134e05a44a580da8277309c32b80e701c604ea077cc1d184e306460f801716d22dd45bd8b6106ea03bc5f18be914c6088461082bb184625e44bd8c27150e074c34d844f0c4e05743c882490c62071c12081170556194a077cc23184e30741108017183230746138c2117d22f8c1ba8a87183e2da45bd81d3089e189c3c880ef0c62093415282f7077605a427e40ef983e306461081d3002e2d845bd8375089e189c0ae8791150e127c60e8c2700860f745b48b7501fa04742b885610962082436980ef054a1c5c0ba413b849a0b442b880fd984e126c08e895101f9035629e80d4821b013c1418320802f005c61140e5983e1a4444e83b280bf20e42c18c2680873094341810c803f2f2c3c8890d0cfd005e00b89cb183a010c02f8c270726007a021cc1d00860884613404381ca3074610805f184e04ec60c82eb0b76074c152804282771c7460c40e5802e017c60e8c2713962a44341858107ba18fc22285970be2306205ec65705b1017e00b8c1d183e072c6134017984e16ec00b80bd184a30742d6822103a61a7400f80431832011e2cb83dd03a60bac2f88721089e039c071814d087a1104322821880872a1c0128b9b13ae01b434483fc803f16ec2d6822103a61a7454388410066059c0c983dd18321abc24f82eb0b7202b430e850d004e09ec01e80e500860eac1244017984e307c60e8839002e30842e080bd200a08845cd81d303b2007c15d897b12f20a748498f8920d62acc5df807f171e27840a4822f0eea395c3368b0f061e30647ed8c2504ee3f1c75c8dcb03e2307460f8347032a3dcc77385df04aa0ce41e9870f06a609b4231820b20aa30840e985c1089e3a8c3138ead02ba1cd402f8f7b0706378c7c880770e06013c36f813a803f309460e80bd183e076413b8fdb002e30842e0822120aa074c5cd88391dce0d1c75c90051f8e3dcc6e58023008e41ac5598bbf00fe2e3c4ef825f0cae1b2415286691832378c0a4822f05e205747518775029e395c734809b03c60b1433686e51d5a013c5878df90e6a157422a8f890d4e007a12fc047183a02f460f81d9002e2a1c5378261183208265df8ab30f22308460e822103a62e6c41c85c1089e189c0ae824d055213142068249066215c42f083770ac212fc1fa82da808f307c60e80bd03b21e4461283dd002e))) (q (q (ReplayFast.packedGroup 6 0x1a3c35a8087039e309c25e84bf05ce05b460c849f03a2113c23b82d105920b3c06180a901d612e40a0814b089230945d48531034502166138c1d0b5a306c02b8c1d00f60024611836b01e6015401981d30d6a1a3c04981cf0a7212f460c849f03a20b440c480a90211015660e8833121a00246128ba900aa04f404287b701e210fc0c040f38012308c1b58c1d00ae01ec60d85271842074c079809302ee1ad40e784bd097e14e460c849f03a211dc168841901521ada079cc25150630745d4868318420024611836b00ae01ec60d86b5139606d2043c0090abe097412d81c503ed015e2dd8c23010e30941ee8c1f0b2e306c60e80f31832015c2f8843d088216b4004836b0066074c129809304b1042602286b681e70024611836b010e309460f8c1b0a4e30840498c191842074c11e82530b2e127c0798057015a12fc26986b6810f30742d680870012308c0868109183a00243658a830bb6262c11f410d9836308c00486b1010e30746138ba9027e1a0c4728a83047206d2043cc23183a1a0c5418c1b0012308404383dd139e309c5d481b50d61021e60d8c1d0012308c6108c1f0b82094c1b586831506149c04384bf01e63062043c2531836074c2e08597173a14744e58577010e06d206dc0db068904260198206820f3f6c13b8c230692031a017cdcb01363aec60f84e3005e05fc36c81a900a5038e610825d01c6084a012c2eb0049010e3648042820b10341cb410386060412080c3430a0d03f645584c280ef307c12983dd0b2e01da07cca8301621f0c26840f595061b1410e841681e7004407940e983361c4c06a80c90456020c84390550a1d021e4e58086817b09dc05e40db83e2055c04d40d7a11604aa06ad08b076d034e7be83588193424c20a40c7855a118a05ec35d08c902e60b78c2280b7016c60e407780ee307a00fc833003d00d62e080348033006460e40b18d9602e204ec535043d02462e2824680e3211c098401580e20422006c0150019021e20d801280f70dd42e08222806b12c401a406b984a2ea44e485008057170419a80110055016e60d8c270efa23d4004853f0542123402d821a80bf0cb40d340518d1211a2021c62909a100d61b5849280570dac29a849f0b4a085c28a8477022a017401a83910545008e11683148013002461140198cfa056a003c289000d005e6f181e31cd2395c60d8dcb0032111c0864009983a00241108c268013017c00b8c1d004600241168c270d96014200bc017183a16b200bcc1d00be008c0048337045a309c5d4802b002e04f2015cbef0875008e01580091842008c129805f045a309c31e402b9842008c60c8c1d00860024129802b184d010e1c78c26804b058460c40239842074c02f8023183a307c004860b004a321c6138ba912aa0c0c02185730ae1010e18682ae804b008c0128c268047307461380431842005c60f805f183a00241168bbf004501a60e9854c8033395c6f18dcb1cd2078c00c829280bf017c60e85ac80bf017c6138c1d0441017e004805f0ae6017c0048c8704a6096c12e835b00d2309c60e8c1f0c162a1c0e98c25045a15c414e83cb0a22144c198830317961e441e680e502da01ac0048c1d04a6307c5e58c270f220f341818c190c16047c02e860301ce045c100821103ce286c328406b83720c9c125830d055e045c0838ba5064618c404889a5123a24244db826280d33074613822100be309400bc1d307ba002412d825d06b6094c60f8c87183a08b42b285730f220e141cc8bbf039e192c14e85130a722bf4292816d1832127c2f384d5002e19ac2ea842f087a110409b83b30832191403488a10235017e60e8009045a309c5cd80471832307461385ad184a00ac60f8080808f2acc31d4025801208b460e82210b5a2e6c5438c1f0c1607345e081dd01ca0fa455e8abb080a1ca401680248057127c60e8b9b001208b4641824f015a2acc0ee85a30d520d0c283847700ba143200dcfdb04ee13da00bc2f705c204dc07c4009984e006c00b8bef183200240238c1d00be103c3658bef10821ab460f81671846307c05682eb093e00cc013802a80bf2e6c4208bef150e275c036858504762e245098130808f1b2c5438c25057e152402f8679157a00b2004cc19008e006c00b8bef183a103c3658bef10821ab40e980e90b9201141c78c1f05d60d7c1678c2317de21040b383790012064c1ec81cf026e1c1a023c01b183618d4023405f9396163425040578a720402028cb9b11ca2a444e286830c7e031c0ea40478cc2307200dc01b183900de036867280631a0c34240199bc6306400c81f88057127c0d780310bc61aa2014cc1f0f2201ec23c890907f1008e4e58b9d070a2e1a00dcc271566005c0118c27184201446118c270442308400b81d30056008c5cd80b918320bac26d80e301ce113c313803706062ef402381dd0052211400d827880a3275c5cd85c902f60eb4036857b108a211c344802d0b9e283430940378a6a12cc28c80d30a2100ae00b8023184e08845438b9b1842307c3058839039a2f0407281dd07d22af4202802d0d92308c012c62b1842074c41c857109c203d42c1811c8047309c5598017006e0144610817b184e1724802838f150e2e6c6118f890a66017c012802312f61a241d6813913c201aa011ca87184200dc00b817b184e17240288221200a) (ReplayFast.packedGroup 6 0x3660e800d0442309a006c00918460dac006853d06d900360e98019097a12fc60c84770012308c0e88189008a0b4400380931b9607c47518151183a007c1718eb901224014001800d0c160d1c5e584b107d20dac1a49055184e004c7e3806f1cd2026c3c8843f09c6378c3118699039e3e242748afd0896061429c830f02da257c58981a103ca014c02f833f0872032c08580271cae08bc27280230042103412186910ca1009e60e8347096241ac10580131f8e001c75180031b96069437880bd0dde0f540a1847f0c72064c77380b901d1008e03c852308c1007e00c84bd097e306423b8003001a2f2c25883e9184e094c3c88623003e13d4011801f184614f4004836b06d9008e60d860f0041007e001800d00320fa42588c27184630643c884bd097e11dc60e860b00120dac11080031796188c004843f0e4213a457e890d011e007a010cc1d00060ee4082801e801b003460e8221184d003660f8253003212fc25e8c23184e001c60e80030012074c60c81df003a074410882d1037204840068141150e14142b54019983a00246118c270d1e0882009cc1d0006004c2e085c90b9a272c2008bbd173a2a0c0a38ac30caa29b4423802c802730740098b9d000627045418683184e187c5598be917c6008447a80190b5210841858a63075100860048c1d0026308c1b58b9d0006011c1168081183e2acc60c8a830d06306c0e986b5016213b404e80970861004e0048c2306d6308c60e8c270026074c0998c1b0d0623d45d4838105de2a0c01081bf0c6a0a341d74021984e306c60e868311ea2ea417783070032008436284870782008c29f82a70b51008e60e88f500062a0c28d809d023a18d41464021983a00c460d4013983a309c011801300321a0c5418c190222307c01088f517520e04177869d095202fc015402380120dac61140138012306c2938c1d184e2ea460c800313822a0c34180071846074401a85150a260cc400983e9097a12fc16884e904960ffc20e8477031216cc00683950cd2072460f80af012e2f2c3c8865105490086129869d012e007631388e5089d001e613800303223072001c003000e30740408c26800f309c60e82211846008429e8c19183e16b4199804105f2127c004836b035a0d0c1bf826700c2016408c81d10a0e001c2da82cf0b11001e60f82f9014a00741e18229036e0b240034021804216b460e4021983a008c0018021177e2fbc1f18c268043307460f8c231832009400180231846309c5598c1905d6127c0218033041e2fbc42080210c22059c32f86a9004e0d0c283803c8047307401180030102309a011cc1d184e308c60c80430012308402b8ab31736082c1aa82771fb63e241a48ee71b96026c0f8816b08be008c7e38423183e01248358e6901b608dc38781ed200a41541ea8055014201fc1b9836880af309c1058e691842002402182771fb63e2461183491dce026c0f8816b08be008c7e384231832307c024906b01b608dc38781ed200a015c7348e5701b2306c75d8ee70136001475184e280af032c00d86390362015682a80091832010c0f690051f12000c065801b0c720042011cc1d184e015c110801911ea1a0c60f805502f6101c613877d0b52008c07c854e80ab01546134057984e39a472b80d91842306c6118c19008600240018c1f009241ac7c483491dce026c0f8816b08be036c11b870f1d7607b480282771fb6082c751905509c60014085810707aa004431c84f707ca1bc400b405580062acc0048c231832127c0218c211396307c05681ed03de0b5c38086a902da01b40b84043984e30741c74011837a0664008402b983a1a0c6138ab3081a10842d4402197de190a00cca830085004606a80d700c5000e60e801100060104610800904ba096c0e285c1184615cc2674011983a000c0208c2103c217040048c1905e2038c27a80e705a2308c1b584ce800716ec6138c1d1736307402a80030042308c06e822d0912307447a80190ae62efc0084021983a2e6c015800300aa307406e8c23183a23d43be86190cfa168c41c85830ac20046559800906d630743be88f5002207dc02d80208057000c02a8c19184600241b58c1d01ba23d43be8111184a0f745cd8619028217ec33e8791177e20e45598583067a00440ff862f102608942788021097a12fc2d284770426145432883310cd60c6a010c00903ee12ac16f401180120dac0c3840d023a13c407683a6800730742d68c27183e094c2cb8c1d00aa23d4004805707ba2acc611836b183200ac05682eb002201dc184828104f6000c010816d00d6050433e85fb081a16941688399160501ae0018c1d17362acc3be82ef0b362cfc246403191ea18d4018405780aa30743be8c1f04a6165c47a8c2500d61a0c5d482ef183202b4175828102f2015c61289cb184a2a0c15b80f7017603d427282de80af2ea43418a830efa23d405880f9012e169c4a986a080ab30740048c1b0a4e015c03d879118460dac04285a30b2e164c05486cb121a20cc18980b51132022402b8791010a165c2d18c1d015220cc08980af0b1e0024611836b00f6306c01981d3087e021c0e78c2705ce01540b680931832127c02284b88113088c0788be717da03341068c27160a0aa415584c301120902054c0850b1e165c0048c2306d6015c3c88c1d00f6306c61081d3087e)) (q (ReplayFast.packedGroup 6 0x1c4e58005173a21045f78366800f000461182451849001660f80010b92037c07d8c1b184609141de8c24800300040058bef000e067c60d8527000a2efc36588e50c0e1edc0a480a3184d001e0008c2306d6002c4208bef001e001c006807503ed003600789cb00160acc4208bef000e2e7460f800118460dac60d87a911c6309c0c98ab30efa00341e0801503d2172c04f400f983e308c005884117de3094613819317362acc0b38139183e30640078025020216e2002c00b000207cc00281c28017309c1108c23001616ec0bd8c19184e2e6c5598081183e1b44116825107e6102c0b3865f0035002e613800b01a23062005c001001603ec0408c1e801717040e982bd0015005660c84bf097a009416880950071003660c8c1f0b2e094c01281bb001d002e2e081d6800b0fac025400180020014612800b1396309c004849512aa306c0e9800d12f600b42c28405018a170403a8616801b003461380050012306c0e98c2514fe272c4aa849500162e740008155056200b430485ed019e2aec2e080ab0ae2308a006cc1f000a002460d8c27092a30944e5800b000215243708c190d2e1612005c001000a3094006800b184e12540048c1b059a074c00388451832182417581fc801700340028c2514fe0004613849512aa272c00485c100ea306c0e980fb0c82038430486170015003e60c80d105fa3062006c005183e309400081cb184d00260068c26800b00240028193184d00260028001001216645598c268013002400a80090b8200140008c1b001e309a00ac6971831003e0078102801300140008c1f107211b46134005984e00140468001002e02045cd8ab30012210410883c502ce04e40a480150036308a004cab31736001404680010012306406882eb0afa08b4127816702720064611401b9832034424f8019049e054a00cc5b90686089a00bc00504421a5c60c400f967e1eac3168c1905a60b02002cc1f000a02046134005983e2efc3c88839000a074c16680010b82306406882150b2a02d400786cb177e0e146138b9b09f205544f089df005a0524256860702c6217c053400f983e20e42e082cd03a6034410a8231015e113c12d825d0aca0b0c6114005983e20e460d800103e62efc613877d167e2e6c5598b8f13c2277c0a4801709ca18b41c58813018222741d980b3076900065f7800102f6003c60d80fb01a23062000c00f000a309c0008c2512aa2ea460d81d302f6308c009c4bb0ae20fa42d74005983e004c0028c228027309c0404011984a29fc2f589551752004c005cabd018900166138001184a255453f8ba9001e306c0e9817b1a062dd42f580750ae203140094001983e000461380808003308c0bd800f1836074c5f78b6916ea309c5f48be3059a0004002869b06fa0ddc0c4844f1831001660f8839000a03940e982bd0ae20b343c8862118320344227866704e608542e1818d04b60974328889902d20ddc288866f00ce08d4045848b04c6283c5028128800305ec0078c1b03a62fbc16680010d360df41bb8189089e3062000c00f1836074c0bd8bef057a003c60d81d302f62fbc1668019001e306c0e9817b16ea309c5cd807d0ae2082c8358c1f000a1e4413b8fdb20aa3dcc73483471d72002c5f78ee70bbe2da45f48be3200a096c000814504ba1444751806702ca2c3417180290e1e0d4c1a880c707aa11fc00d8a7f09b2056434a801080373f1c1c1801b0c7206f406a80c9032e020c843850f0b563f8c3778f890a3d00662278c18801f003c03f4017967e005c272862d07cd005e0288116801b1254006400f97de309c007817b044203ec0688c18801f003c60f8c270efa20e444e808116d20ecc05983b4801f307c61380731736340c59f800f0027309424a836f14fe25541e3400f984e2e6c5f78c1f167e1df40bd808115660304319881318460fdc32e824b001e004c00b80d11831003e60f808103b60f745df8791156620e460c80d1093e003c00b825d04b615642b28573031214441ad805d0662180457e80ff0cd609bc1184017967e1df41eb853b071604cc14540138a6a12c412e825b0a2201a4099838a8023307c44e879103a60b341eb8215045a097412d8269016a0d6c05785a3183200fc14d400f83d607a401d400d984a272c1e4802d04e900266138220800f272c1e74005984601946138081183e0992001c0050b8217340018c1d0b9216640a389d7006e0d5c50b8070800b00140068c1d0102309a002cc1f0012308c1b58003001a2ef460e8c2717362acc60c85410b322fa45f1800503c214f435580990d9e007460d85dd0bee1df41558007094a18bc10d4005983a309c0028220800f307433e870b01fa0bba002cc27003e372c0f88ea302a2026c1ce870f009a30740068b9b0006001c6118c19008e21145598c1f177a150400c820b20aa3aec004836b0692004c7e386990afe0bb4058809d20d603bc802830f1f1200140f28de3005e014c065810b00221bc402783030ad6008c2fc4005800e00346118003183a309c5cd8c19008e00241768c1f1f1240141b5857f20d6007c0f88ea302a2026c1ce870f009a3aec2718e69041641541a480131f8e395c06c8005001e005c069872d0041008e272817c80431bc4008c0bd0021007e0068c1d00063b9c4eb828480230f5437782050021006642389dd170d) (ReplayFast.packedGroup 3 0x183a000400185ac800300046108841000230845f780010ba23082000c0010b92308c1228c25000e074c0028c27175225540094005800e074c6118001048a309400285c910722efc1c289cb173a06ac5c3847517de309c00882bd0ae1001e60c8c1b184600041228007025e0022003cc230002091461289cb000a2efc41c852b184d001600085c9000a001c0e98c2306f2309c005800d184a2ea44aa801300ea309461385cb13960042006c2450001002e0028c2308ea0002003cc1b000a00046118379000e0ef46124007800211cc05b8c18800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048008006000000080006000000000000810008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048008006000000080006000000000000810008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048008006000000080006000000000000810008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 107, 157, 158, 175, 205, 206, 219, 231, 234, 243] 0x8048008006000000080006000000000000810008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

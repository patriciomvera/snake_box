import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc53897)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3184b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1be36c678cb)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11d80a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ef)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5563234)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12689c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x120890)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b837)) (.fork (leaf 0xee17c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc05792f0)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e18d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc3d802fe)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe1642b817) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d18f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1151c7)) (.fork (leaf 0xee1bc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1161ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1121cb)) (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467891)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x5702e)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141d9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2444788b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21842c855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227448821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x72064)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1111c7)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xca18c22825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe15c29817) (leaf 0x122814))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc6d8d3)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2444788b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61b435863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4b837)) (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c6b8d3)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0xde19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6704e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437869) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f636c5d89b)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120810)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4d62234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xee1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbdd742e6)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2af425584b30132136c0e8439b956a064429e8280869f0d9c1a74399950620821cbca7314ad0e5655782d9011e03ca1c9c2d904420b221c2c21505990e0e1668b23058d07860f08ab486fb2afc52e8b8b14b10dc6238857c86b71c045574359937e2724565435392da0d4a1abc9b3135e2b2a1aac1a712b60d4e4b881d286a31c14557434f86ca070a1a6c135026e07421a5cb250fe90d262b8833f87ba0f6c0e1433992122ada0d3cab912ae069c4ad433788ce2aec19ac91f13510cce1d883b703a10cc67aa8f6485070a0c6d7432f850636b2195c2831b550ca61418da8864b0a0c6d341ff83fe3322191c1ff198d0c860ff8cc4863b07fc661431b83fe3302106c20d19750c661068cb8862f083465b4315841a32d2189c20d1965084e1098c9c8623084c64d430d84263262185c213192d0c261098c94860f002c646430584f630d2181c27b18650c0613d8c3085f309ec61742f5823a304a12ec25d18050bb612e8c0084ef09dc5fa427d84ee2fca113cbe504fa089c5eb42eb84fa2f4a170caad11810b7e55488b485b726dc55d42d5866a22cc55e42bb957626945c089a8856b29cc33987f48567117c09342af86c21442154cabb1266271c4d142a7956a1eb45af87aa851f1b1454b886085132adc29d834507450a16397873115950a0e6d180011b490a060ef8ab484f3049c015812c84b3249c55c424b9816303411cc6751571084e64881d9192508366578cb103271d840c98ab48407327c5868ca083ff32f40ee8cbe822331f463d8c4f160a314207ec0fd18cd002e0058c7718ce047c005824304f631dc0888c25186a311c005827b023a31dc0888c7918ba317c6278c51188630cc1408c22823f30e45818c3a8223319c60d8af71839002e141811104f630dc1218c2904f2306412e8c09023e080c1068213047207fc0058f631ec22e62005c00b174d07fe0ff8bb48473092c5df421384722f32106c21317b9080e1018bec823f09645fd411184f6090c08e825d04ee312c6268c39187630d46128c27183630546018bf50222089c1068bd517ae2f445e2811f178504465f28bdf02210a0e13d8243023a31846318c4f18a209fc6238c35184e0a066098c0b15e2303213fcc51189e30e457f8c3a84fb09f45e081d5178509f61068bc484f730ac0ed8c2c8487047413c8c16823b09ec13e8243044e08345f38be917c22f545eb8bd1178a04745e1427d84ee2fda13dc25d180909e613c827704b22fe213cc25d180d09de5f7800317e109765fe81d717fd0966101824317d5080e109820317b5084e11c8213179508e612582391779092e12582591ec23d7c5cb425980162e92125c1ff1765090e101822717b1080e10982031791084e11c8213177508e611c82431ebe3d745ca424380162e8a11cc1ff1761089e101820d178d080e10982031771084e10982271eba3d6c5c9422780162e82109c1ff175d08361018bb7041a084c7ac8f57171d084e0058b9c841b07fc5d54203840608347ad8f59172108360058b9e84072eb40ffcaab1751002e5538b9a801300245ab800a83fb00245aa800a83f700245a9800a83ef00245a8800a83eb00245a2800a800f0024594800a800b001456d800683bb001456c800683b7001456b80068007001456a800680030004569800283b30004568800283af0004567800283ab0004566800283a72ab45548ac683a32aac5538ac483972aa45568ac283872a9c5558ac083832a2c00541bd945e002a0d9ca2b001506c6513800a835f277400541ad93b6002a0d5c8d5000d069e4688006834b233400341a39192001a0d0c8c7000d067e4528002833b227c001419b8ed6001a0ccc765000d065e3b18006832b1d1c001418b8e8a000a0c2c74300050606351800682ff1a7400341638d36001a0b0c699000d057e34b800682bb1a44003415b8cb2000a0acc655000d0556328800682a7193c003414f8c9a001a0a6c64b000d051630c800282471854001411f8c26000a08ec6110005046e003860f00090466003860d0009045e003860b0009045600386090009044e00386070009043e00386050009041e00186030001040e0018601000103fe00185ff000103ae00185fd000103a600185fb0001039e00185f90001039600485f50015038e2f380088193178400440c78b920022062c5570011030e234800881830d6c00240bf86b2001205ec357000902ee1aa800481730d4c00240b786a20012058c34f000902b61a58004814b0d2400240a386120022050c1a70009027e0d280048137068c00240998342001204bc19f0009024e0ce80048123066c002408d83320012044c197000902160ca80048107057c000408182ba000203fc0c9000901f6063800480f7031400240798186001203bc0c1000901ce05f800480e302f4002406f81760012036c0b9000901ae05b800480d30214000406781060002032c07b0001018e03c800080c301cc002405980e2001202bc06f0009012e0358004809301a4002402f80ce0012016c065000900ae0318004805300bc0004027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2afa2dec9f5157915ce52f8abe89cf296c55f44e194ae2afa186c573157d0c060eb865c84ef13842738ac8823f0c3408f8c8518fa31ec180811f190a044463d8c7d190e1c9c6338c6b18aa09dc61c80df18750c06557813c823f16f41808c67023e17842de85df04ee315c61e82f90aa2092c176827d0ace0bac5e78ae117a117862de8aaf18a231542ef8276823f313c62a811f04ed177e61c80d31875177610a85d985e60b3a0dac1b51565174e55d89b50d720aea1b5c36b06da070a2c7cabb0a1e143454d858e8b9b33fc3db8d008b9711ec0e145c9801217542f643d980c200bc1ec45c792f6260c56545c580b207422b3c56717c50c061808c6e8887110c79445c388863c9a2dec30118e1092e1258c0e8aa3154460f45b983e61f0c55a45b3807e01841c543b99c2a0ee470b45a99a9a20dc6a745a78a3a14fc237850e8b47399c4b98e688b43353441d8d4e816f0e2405b838a8b3f1f04108859b83a600140e845999b120bf46c345959ab635345938d4e8b2725f45654591955e03bc57d80ec8b1f0dbc4d1458b868a134a1c8c39115be0e322c3c4850b0314f41d441e583ca2ad22bbc2fd110e2ad42a3805b050115d60c688871569101655f83eb1596299c52d43a98a1e2ce4283430795760d5c24b4303957a0cb426d84ae85eb19cc33b827f955e03dc56f80f284f7296c4918ab884871a341cc421385ba0b12106c2330462070a101c405157d07fe4b98ab882fb0ea455b417b957a11dc28d84aa8263075430d411d82f605f455940fd925224940e540fb82562bd409840e19576269c5c189a28017080c2ba81ff041a0974656821306060bd4005811d048609ec6468c7b191e30e413f80fb187630e463e8c7b1816303407086d1155d03ee6098c2701fa30e463d8c1b01f503f661a8c231866312462e80fd18e50bd617a8c43060e044462c4303860e04441818c5d18ea002c647457599963352101cce919ce15d466b820319b115d612e8ca906320c8c188cccb19a509761888575060231d412e830318bd15d6645830118de319c6448c7d160e31ea180c25d18b6316413f8277844e30fa12ec22705ea3112113c3010aea15dc12e82770ace089a2bbc24b182115d62a88c208acf2f7c02e8be08acb36540038d968ac7373c0028dd08abf2aec6ee836f1bbd14c674c84651d2d14b62968531157a3be450b8efa8a5b2acc77c852d1df514c677c851f1df5110e2218f250a623c8a221c443157d15767a281fd1e8d0c167a680091e9d0c0e17a8c49060a15441218c2485eb0c0c2ae824b05e915762a88c228497302c1258aaf013a30322adcdc3068e37022abc095157226d4557455595760efc0e588dd1345154e0c381eb03c90a966a682a51a9d154660d80b51839153e63d8c7d0e7a1ce40e9454d9c1e388c7128e151c2e382459e8dfe8a97074c0ed81d08a9322c44af41a58c461e6a0d0cabd034a06844fa44e5921e13922a1c66d0fe9139648a81d2832f3b742728ede82b32ad43d3819702b2074a0cbcab508d2065c3d3454187a20f1c0e845359cce39a44c28ab88a672afc52a8b8514b90abe29d82ae8a63163c27ec4fd157914a62bb8abe8a472adc19981d1009e0eaa28ccab30a4a06da28ac7951565141655b845f00aa0e8a280c92b157513f65388593157d13ee10b82190385131628b85211591130e3818aae80bf0d340e8803d01f1017602f805d1569130655e851d08f212aa25fc4db09ba074225ec0d501ae070a25cc48f091a070a251cab707520eb4573436f91c20dbc55b44a19572256c5bf895c893f023405084ce893b255c55c449993ee2af224bc9a91575125614681d089270d4c20a84919302261c0e9446b957626ac5b789ac84df09bc576827288d31e8c55a4467957a13740ba84ae88c3143c59d850888bb2af426e817509610b7e55c81a712ae0b5416f438385ee0e0a229c33d09b611462698b130999113e4e089cd1595017e02f8641156d1136002834c88932aec54b893f0d96268a223c73f0e822b2a222c7c90f9a2b2a0efcab5156e102c2a283fb0746077c056808903a10efe49f83be88873c8c7928a751571110641e8839159510ee29d843a887f14ec28643a7874e2ada21ecd051a350a466a682911a9d10ee1a283ae886b120429d85068853257c55c44278902109629e850688471d7c41043eb94fa0faa0f3c65f07a9078655a81e716260782210c7790e9e1d2220fcf0d03ee3c3a20bc88f112204aa208ce391c9d103e75181f51d4910267978408881b12042b8440b956e15141d343f187e23ce2204c3f11e6d10162bd8b1f0ae1100e1638b1d05851006353865c87ff2aec35c8a9713510ff655987af0e961e6a1fdcab50a8a07821fcc7b10f6a2b2a1fac1f707e90fde76e84df1dbd0fd628a84d70a5e15621f9ca1d0a0d0fc679981fb1e690fbe3f687eb03950fb61f1882103820fae5408aca87d31fa43f381ca87cf1acc37e43e5845e0b0a0f3c1e715690f8e4158b7b10450f8655d86ad139e269a1efc7a316ea1e921ecc1910a7a07a21ebc3c1157d0d561aa8ab887ab24fc3f486b30cb90f4e2678b3509a10f0655d8933138e26b21dfc93d03950eae55b83ab16660e9a1d5c3ab156d0ef63f28abe877707ec2e6417d82fa1d6c55e43a185ee0b321b1c46f0a190d7e1b1835f03850e7e33b8ab8873b) (ReplayFast.packedGroup 6 0xd6a2e5c48708de120455e8a6f09c108e611c8aae88f311e42e546178686185a385caaf05c6023c2ff448b891612240e141eb83d607bc0e8470995660b8c0b681b48e0f00dc2fd47058d7a0c02381c9e113c6072a380c9e10dff22f431f46fd936e2ae237dce751cb61be671e8e468def13642d884d28deb146c1b0850c8de73afc76743299d663a3c19446ef9cd639f2376ce431cb91bae7218e568d23386c718467b85da381233ccdef1c0915966f78e0a8abf15942af46779aa6359a33acd531ad919b62a58d3c8cd734a469e46639a52350a1afc35f1a350c261848cf68cc3337467b465f861233c22ccccdd19e1158e2ad867b1cd9156e2ad86791cb1156e2ad86771c89156e19286751c650c9618a85991c390c5617685631c0d0bb62ad82ed062a0c946dc455b8ab637c2176c65d05da19b46bf465d8cb619ac6b4465b8b3e198c6aa459f8a96198469f454b8a96197c695454b86be197468e435f8636196c683431b86120c6c679430986260c2466f4031801e00340ea805506be00c21e8c3d1122624741e3854a8abb1ee4104859e83cf075c33f81e6884307644f187eb084114b651188b688872a144614227844e1a4213ec22718d609f42ae8c828627089c189852d18d9107e20f84428cfb19f42214689883e1a22374c67d0d111b9e76d8eea8dcb3b6477546e39db63ba2370ced91dd11b7675c8eca8dab3ae476446cf9d0e0cba364ce651cf11b1e7318e788d6b399473b46b19cc639da357ce391ca11aa671d8e4e8d4f384471346a59c26389a351ce111c511a867098e288d3f0c846fd42839ae60a0a34ecd7505051a6e6a58d5e8d3335246af46979a96358234acd231a69002e0058d128d27002c688469198d60c4a113c691044e3102348cc3d18ad0c1679e830486473cec18243199e7a3d02188cf3b1e81047e08f8cfa85d7047c67c400b823e002c67e425d85d6338208fc69106220c8c18c811f04ba32aa348c2eb19c91a3e1758ce2860b3cfc18243f19e620fc2221cf2108851a2678f84428b873c742e146839e36170a20fcef7083d19f677a841e8acf3bcc2b345519de2159a298ceef0aa10cbe74a832e86573a4c195440f9d22103c2988e9c881f103c754467b9caa19e672086779c5e19d670c85999c06158e2ad8dec864336fc190431d9b7a0c7218bcdbb062d157e6db83148ab70c942af85631b6a156c6e245638ac6374a2afc55f1bc10a0e6c282828617360c18542f99b020be22b2cd7d05d90c9633683250aca35ec2cc8d8a8acb15946cc466d9aca19ae6a886639a761986693865f9a321976681865b99de0c6e1848cda8627320413e43098aba196c18d8313194631fc184465b999633322aecc690a5b30f4629424b97a2092a198cbcf04950c1619883050aba3d2a182c3051ea50cc6198852d0aba3d22296c3051ea1107e20f8f0b0a5a3c0220fc41f1e29159e2b38f090a5a3bfa2b3c41f1e2515462a88f070a5a3bf22a8c41f1e210cbe19785311d410cbe2078eac86570cac2988e9e8657103c7554329865214c474d4329881e3a9a190c3210652156c6e643298ac6376a190c55f1bd10c7618e83210ab6372a190c5631bb10c762af8de6862f0c5c18e855b1b910c762b18dd6862f157c6f24315862a0c5c2ad8dc6862f158c6ea43158abe378a141c283062a16646c943158aca3682185c32f061616646c8430b8aca367a17cc32b05f216646c742f98aca3672176c32905da16646c642ed8aca366a175c2eb0642047c653831685d7332c668427d84fa0c7418a830b194909f66658cce84970be42a8824b05da09f417585668c4b18940218aae8cb33c0c29f8f048caf278c3a887dd0be903c67468e8b05b62ae2077caaf008203c4077838715d6150213dc58d0b4a09ea1a4cabf0b6a0d2232aca990a15164e16b817904e514d67338e690a6a164a329c1d70cc619722a4cab912f21522043c1d7011e021a328c5b50b1505960ec847502de05920d2cab30f66069218fc001064e11cc18f464f83b206340b2440183ae10021eac1d707a90da61b0836905522ada326c2d90709192e55f8a6f13c2295a20cc419166a106a1a8caaf0dfe2d841a841b9957626945b689ac836f2acc0db8b090371002644b80091436275455240cb83b6032a324c7a71569191e3d68ab48af315e455f45718ae22afa2bdc57b157d001e003889a8c8b1ea455a46438f562ad2320c79b156518fe00088a883ef07dc518463d93f22af22f1c903156d07f60fe85e281e703cc55746298dfa2aba313c6fb155d187637f8aae8c37076c352461992b22ae230bc001063d18564ad8ab88c27000c32b461183ea277a307c90d156d18364858ab68c17241455b4609920e2ada303c9ad157518164d28aba895712ac55e460383b20592236c1f508d918060ee877081db03b455740f781ee2aba2ffc0ef155d17f60788aae81eb03d455745fb83aa00c20f1c1e3156917e64d58aba86bb00141ae44b389662af2254c4a9157912be2578abc895b12b455e44b189622af20d4c1dd035115660fb85588bef06dc5594075800601d20ddc1bb156517d60ec8748861f001c18745f393462aea1d2c3a5156d17c63cb8ab28bdf1e4455945ed8f322aca2f5c793156517a64ff8abc8bcf07f455143ad875a2ada1d1c3a3156d179652c8abe8bc3297455f45df94aa))) (q (q (ReplayFast.packedGroup 6 0x18a204ec09d04710b56559852505a9246e41a800303a1245e15d84a28bd318f45b885e8921f000c21981d085ab01040da417b85aa05ea486c18d0991242e01e80f4921305c430184bb0961241e46f855483c72ad40f18ae503c92416171826c920705c425548fd807a0742187c139061d23de35c8137155d04ae0c1860280db04ac036812691e737fc7108deb0cf123c609a80a9025908462ff80730bf9082667f8d01041208440e848eb836a024c2fb409784da025c13848e583261332471c13902762b220b4c16911c3060c30148db911a1c8246cca1706c2142a432c5db0bae1382254c32d095120a603d807304d5206e189882e871f0e1c59c838e8f87273c36285f28ec707740e94757957229cc414465f9572206c30c46598cb23b5c37388a90ead0d7e1988ceb155e1f0c628865f156a10f441e835e81e3196407888651c4a38dc70f876284bb0cc46768ab5156633640f9825d19ea34223c0c6590f01235e32c87568cfb196433e46cf81e21b3a194c86501e20ca2298c6590a61103e078840e8d1f0cc4347455f8eca157a176c3310eca092c1768e0a862f1d9418b465b8662092c32d8d6c863b1d9418e469f8eca1a7a175c33105d52356198825c8613092c1988308823f0cc408f431586621d9412583148cf7092c19887650cf519b6198824b0cd9167e198824b0b3d156e12587650662156a192c24b06621d941928e3091a7092c198865e8cbb0cc4125865c91a3092c198865b1acd233e198824b06bd0c6e198824b06350c4e198824b06250446198824b0221152e198824b0a96350a34ac00b0d291ba632c86e8883f196420f46898cb21a222b3c6590acd154632c85508dbb219436e46d590ca1b52195c0f106550cbe0788e89065d23364328eb49197219475b48c9955e04dc01d80f6918f063c30148c585e6193235fcabb0d7e24fc2f9404b836a012c0dd48bf9566069431187b3117d230e55982dd03692306496892f039519065598641117f2dc428a43d19c2a0f4470b4823936a208a45dcd4d0546353a45bcabf0fca2a0c2ef48b585b20b12393cc7d0e4e31ea459c5db092d22b63818499039522ae17882ca91533b9c7668ed0914f3b7441a8ede86b33b7476f8a07141a0d62452c24b06620c6c21e835f0b9a33b2451c9b50d6e1812450c525113f14245a5850a913b1bf42fc489b85ba0b321dac3b3076a2b2244cc33306760eb244bc09d093903d655785fd15da03d2315c62b0c3e04c244ac5250a19224e04a828d04e921be0bc886e91232ad4178888583220792437c0410a5606fa424cab70772388a349c3f10d0610244254499957a29b4457849880170cc4349886f19d621b4424800a90df0bac005486d83e6335a432ceaf090e3ac2198cc9f023a3282125c86504961894198486595660cc4022824a90973d0c182484984ba047a423c6bf0d0e0c023c2c0d105ee1e12422c06d00d603ca420c53b0a2520f62e68cd890770d1441cc53b099100d655980350a3a05e40da4837956a1d743dc8642906b284450781d28e9303443a4482f98fa04f463d482d8d7e1b0c0e5473f8d021cfa414cab905aa208e339849c90372d8421448118a7a144a200c6870801203617b84028a3f147c55e43df87be2ad2395c4bf07a51ca639587291595202616e82c6900f147428443bb8b620eea3fdcab50f5e1d7432347f78992134419e87f3813e07423f8cab50f5e1d7415347639c6a393472f87628fdf064c15347dd8f5e074a3ebc3f71dc91f26455863e8f8f3b44770420199fe080468047c5830e13741e9427d9a9a20fc6a742278b9a33b42cc4111844e044413e47c38662010c12547ad9c3e1eae6f98e088f5333fc3e38d008f4f1d4c3d2c87505691e8e76e8a111dbd1e7e07980490bfd07ce67f81f31a011e7673384391cd11e6e7608ed08f3333fc3e08d008f2f3494696419b956a1d74321819b10551e5655a875d1052066c32147938b1a15f23c6c2f7058d12466a688411a9d06060c983470f19057e73384911cd105760af815d0c29058e0c081630c291e460bc84b08333209c0cc882082ff10a40bf849c8f1f0bbc17d874a8f1b16c426c84cc8f1708ac11681c28f13087410f81c28f0f029c065478585ba0b1a3c1ccff0f7234023c0cecd07ee1b8476a8ee50ead1d2e26c874a8ed70d342fe424395061a341218199104d1d8e36486fb0d9e3a0c36a832b0ec50e7e417876a82af0e7c33985fe82a331f463d815102ae07423b8c5f503951dbe1a184508a6f14dc564476d83a60d4c45d89688ed720d456547699cbe39ca3b3ce731d051d966d887231b6517ae29d851087cb0bcc1f241538bd6054c2f647638dc23adc3ab87619d8a1d6e76a8ee48eaf1ba42a883f10d060c4420483228ea31d642f7474b89ae2b223a4c2dd07051d1e41981d28e8b1dcc3bb81ca8e8734b46a047418a7a141a39fc833104d14de26b853709a11cde33283008e631d7441888288e5f151428345a590d61c6a27ec5a509f91c9648d891715951c3e433870f10c11c8e16a8ab88713149402083888e43219c38dc77510c11c6629f850a8e2f14fc29d85e28e2b1a0438f871c8e271dfc3be81ca8e2322b445c863e8c132ad450c87b50c91068e17882ce82b3178c30481a302b11c3e3bd8779039511ce23a847303850e2e1c58b2d071d1c36557866f0e3e) (ReplayFast.packedGroup 6 0x104a53fc5b50b8217820d1c2d703451d8655f8a7312461792354cdf31c1e15343508e370d52392c3588e5f13ae39cc37089f30ec2235a2a6ce0f0a990e5e55f8927072d29ee5598041118529de355886910c1021e11483dd015e021a53acabd02ee1374258484b9c8e398436489d70dc21ba41f8884b08121a0c2a88ee51daa253c4f98e730df629c62d18e528f2f356c2ca85a90f2d29a63ce815f000612fa533cabf0fca2a4c54084e694cb13b427781d094c71bf43028a5f924e2ae24eecab50c6627723cac5250a11066e0cd8b670f29297644387e103961d7c41547cb99fe1f2c680491d9c2a247470b4a5b8522355a52ccebb1d81246e277891a83fb16240fe4a578c8e190c02e853f0745295631987b30c91294e37e83889293252455c4a51800a074a46dca970fb6236a48dc4ed123501ce03989c4949f025407c4839907214ec4b6c09109a525264a4835489a30254268471f957225b438f474f8f66187c2f8472d81d203fc3b9874f0ebe1cb2526c191128905f655b83ad15ce05f23a9c75310621ebc3004a4b956e151c02d83a287270bf44438392948b2abc16c8a41955e04d44e2495388aa254a386cab505e20e6a261caaf09862d6438647bf9af20b946bb411f8f7e047c3b88cf4823f047c686477199fe34046768b1919d51cce7168e2b0a022ae2396c7030ee11b06396873303a51af610b8485118d17ae24085ea83e31af436081ca83db07c40f68ac8947f199c18047e380e609c63f18271019528ee66c86611566342468581f319d616624accabb129a256455c4a3785ae1e2416241a3842a068a51ac6ab10c128c64de8a2f9cde39c42d18e530dd528b616c84bd058928ae55987af0eaa17b2514cab9144f249c55d471f9162197a261caaf0cde1c7c261469b924e1a6a512cd4d053e353a49cc46512ed23361628b010595232e55e869b94da1b7234bcabf0b1a209a30ec69b0d2e35346a78d45164e34e20b0c61d02c218a2456c2d910f7088416746dd957e13845bd85728dab176c54b82c48c9f05c432746cf8d9e1b72197c32f0db90c5e19786d485f30be418b42eb85d634323dfc11f1a1d1b7646586dc8f77232c763432187f639ac740431d863a1d941908dfc8a6b0c746fc440f863a37da1fdc40f11990cae742832a85d32ae40af87bf0f7614d2172c2e515660ba443d8aae83bf0fec0ef42c985b21e2416448a3915a2af20bdc8af02f5059e55f87db0c9504ae0b3812a8f871f0c55d486f85c621ba3ecc8a315751c0649c87008e0b1f6433487048e0f0d9c38344eb9226150448e8762832f3b7476f819709d5198634786609447199c34583d4943b2aec4da86ad092d286e2ed84e6926b1f4c49a4129825e2c040944a1194e6139a505ca8309cd28262418485038528063ed84e093ff1214243848308de12040e18abd157e075453683e90bc927f65368abe93f71c0c2f249f98d721aee44387e50b49036655d85f908d60b1c35d80d9155d27de1a789f58a3614224f9ce83065527c631d846893cb034406f8335155d277e55a888702b127763d9864488fb11f423f81c2926b19a449a4335957626d419a49db81b603740e149d9825a2b9409749d78d9e1b524eacdeb1be5274e1e583cf1591274618d88cf087a07cc67549c9936a125a138c06b00de09c24e2caaf012a09fa4e1c8dd11be1f824dfce6f137b233473f840e936f281c76f444599fe111468047e380f201fc138407380e601ec13847dd8f661f723f0c7e30fc2072a268c021003e006424a84d0935b00dc0e149ab98fa31ec0a149a99d763b0476b86e70dd20fc442584090d0622a645485508bcf29dc2f347678ece0caa1e7ce15079e385a4d3c8af0c7d0f2e70b83cb1c29269670a8b3d1c2d1bbe3778328929b24ac55c4827957e0c345a18578904b253455a4739827a1ce4557481b904e2dcc41240d381a61aec61d811118ce1c9c0688c4f0625034e5578c5101a630ec40d49a38d6619943e98934933f2aec55c892b0ba502f605e81d084e709b403b8272933b34e42d489979a82355a267c53d099e2cd44a14995955e314440d48498d3e35bc353830b08220c743588df70d9e383436a8e230dc238dc3748e4b07e2397c4258e7308123a0c341832b0aa21d8646587608a9b153442445538aa62ad24c1c9831575264e03681ea93232aec1548b6b0781262e01d898583de06fa4c1c60716d617ca411ca7310451e1e4118ab889a30d343c3449585161252076caaf00820b8c07640b1899202c4268497d956a1ebc3ae8642926b24d43458300908735346a785a110862b2a4b7c00d06ce00dc4b74139827204ec13b834c8b2b35742ca8d391a8125de55b8361051125d655b817d16620e9a4b9c0dd0bf525be0e184bd0bf525ae31c877712cf1884098427988ca273c13c495f83b20d3a4aec27d0922074a275c4eb1591256e55d892712b326d4302495782da06fa483cab305ba17da107cabb120e17ca105c20b041e2b224aac0cd019e070a4a9c44b159116ce05b85b303a125467398ee51d063b54195894f91963b124a6c5450501252e0b88abc929319bc0e946f58a8a1bd24a2c53d0991250e29e84d092831b3436581ca9277049c57d8128926f199c45781ca8817016c20545e98bd22af21fdcab7156a01442a283a700c20fea498cab902ba194a11cc8690ce6)) (q (ReplayFast.packedGroup 6 0x25725b1cc4f155e3364559843d06621e0c2a749a98f122bd22c1c5830af91b2648786ee8cb33aec7298e5f0d92275c55e8e470df6396c4f98ebb0cb2253c76e8edf0f4626a42778b61921e26fa5afc0a9087210525aec16d118d1f4e2ae8d008cd319a43e94b5b9c3e2bf233fc041120d194e33f865296b3166421e4b5788ca11aa2cac40f05f216521b7c36f15752d567238e5a8fa71f4c42348c581a2231254fce671cd22c3421b842f041513d627a8ede81e3383435084111bd6394c6f985951c12399c73480f1130e385470686a1082237ac7298df30b2a38243ce8a9f01e1235e72983d1121e388c3588af713ae392c3708e5f11ad2d4e21e8d2e96a310f43354b4f95d2355c21e88bb04112d267338e690f3a1d8a2e1c5310813170c20446918cf22a843484b479bea38223b1c9870ec52d1672d8b419c3e2bf47234b3f853e2cf6002895c8f7333fc680820903b61ee2574cd2f15d1235e4a888d695d334e44ce8d4115d12cee72d89be967335ac17c4b35887a34bc6a04b339cbe1b2437d89d713e61b844a78ed51dca1544349414b82962b22598c59d15911eb63d68afc8cbb19742af4b2f8cda1892595cabd0a560c923adc6e1129e13de3ad88d689eb13d427b81d088fb2afc23e869696532ad444387f095df3b745778ede8f5f1ebc3aa85f094ab295455a4b278482091c25547078152276231bc053019e1c1a0f8c1f1039618dc09845fb806e00c2173c0370bf507f6173845503f9177606882d90bb9240e55e858d120519ee33d83b90d210c961928abc8b5f16bc592c5830af12c8e33c86908fa31f443e981ca9643296455e4b1f955e0e4413f80bf0699092e125855b1ca6168c3774b1d82e2180a58dc931163510b60548141085a032a3e4c8b90f911c9670a87251c2d2c6e0d381d28beb1d7c2fa44af895e2af258cc6b907c92c1e6758b0715690d6e4e785f8829f053c1ad4b1584461f9416b82c48f5b380455b8deb07721eb2589c20d0ae12c1e4698b068cdf0d4c33784a0962318e409846ff915e1bfa455c21511552c363ce81d11617399c2198e689613089457a4b07887a20f4198490f9cce39a43ce890f02bd10063338400960b1c7c4a44b03915e12723dcc7b90f82074a57fc16d0d791c064578700853f353414f8d4e95eb05b43014837906e25f40dd4ad183b6074a560c189035129660bc873293a3069c0b181d2806700cc57a49959cce10bc734484b8fa61002424c8af0f0d1efe48981d28f032aec48f89c70bf11a0e1258e3c809331ec4d5804903a1161634184088aff15fc2c28ac88ecb247c4e58a1c8e6713f453684aa896712cc56846a9958226522cac7330b2a1aa232cc5951095158e399859510910fee2ca87bb0cb21e0452c433189662b044e843298e6612cc56083fa84971ccc56084b30f7e0ca43b2824b0662158c73e49a98b2a26a2078c7330b2a03c21afcac109660d7a452c4b31582229246bc59511ad1a46399869085db12cc56087bf05d9196e56084b30cb51abe39986ae88231ccc208430995820c2233dcac1096619ea336cac1096619b22cfcac10966167a2adc73309662b043df855a91a72b04469465d958212cc32e48d1958212cc46848cf958212cc467431b95820c6a088cac1022110f6259843c8a9712cc560854a8d2b12cc34a400b8966002c6918d3687e316541f844098b2a102257ec7331c692bee2598d2095f312cc68f4af78e6638da57ac0470bf51d1e418874695e705bc301432582f21634255431589661ccc56083150d222b8419246938b2a1a243494af1852234e2577ca6503b620d2576c19310752bae55f8203044a0cfa574cd591a4a19aa573ca6d1571132e53284ca949b16fc5264ae589662b04469843d10da233a500c29b159119d633a82f884eb2afc5378a0080af14ac0da402b8056015c0f0409b813609d2571cabf124e2842570cdff134a38022cacf2b0b823cb2205cd470b290a8e2058ab6853f0a8c14f81d095bb088434b4adb9572247c4da8614896734541118d16895f12cc58784ae95b3253c76a4ad791ba237c0e54961936a2582312c6770abd0116312804515652b562fc81230c512b4e35b88df12d52b4656085cd156608244d589d0959f0bcc16e80d10bae0b3a449c17911252b3623b858d0f21224e171889295972b04633882f06352b1e293850a958b2adc22f805b156e15141b083a29587230455c431395820c4c4ca4ac1987230ec06f4a5b9a5e350452d4ab1881e38323c8cabd0a3a1e42556c4770d2d1c9e2eb8aac86270c4c088872718cd2ab6292850a9557027430c49379572197c49b84a0921b122c1a2890c95530b5c11082c480b31c8c4114049809201641c64981957a0cb41818b0f09651d8e21989810ec52a9e05a83d4954b38542a08e1695470be46ab8d6a9543385454fc4eb1c2d2a7630981d2870b0b5c1c24a93955e03d407b86fd112d2a2e05481d09047208c55c4a89957219cc5444165831e05921fdc7bf07f60cc43b2824b0ac63a0217cc7bf05f1157e3df855e86171efc185469d8f7e1a72141c7bf05050c563df83148cf71efc33d43258f7e0c923b5caaf11d61daa544cab914e612723b1c76303a12a1e11082d91199195e3af8656925724ac55c48498f7e34cc30e8d4505061e5c4244a8588de147428644d583221352209c41d00e2) (ReplayFast.packedGroup 6 0x14ec55b8dff01c62abc62789b506260aec2cc86b30d6e1ab457c8c671a6612cc6a2861d14b61e5c1858b39063a14d470686a1056a2af475e846707ee3b346f58df30a9a38243578b3316b62bf470a8e1707a219e41e3827d0f06012459742b5957e1c0c34d40e38a7637fc55b852f00ca39ec55d85db0ba23bb427c850301c6011455982dd14a60aec1c88389008229ec225890711d62a7c5d28e3d1bd6037c6b18f17157e394c66c88d519d633d455a8d39023e002c559869b1d9a278c4f0882d18ce04442cc8af91a66351430e879707e22dac2078e0d0d4210440bc897b169e34943ea8ab302f23aec08e8d631a72336446a811f048a226c17781970ac6385c1e885411062291436d82b4969f37ac69c8d2d1a822d3c59c8df30a9a382457d86770cb12e960bc8abc80cb2acc03288a106ce0d9403c43878f1228b203cc2d70f122332032c045157e14ec55b8abb152e174c5578ba5157e2aec54b85d3155e1f945598a6d0d36139c4f189e10b82250415d82dd0082149416d8a5305aa0e1c1b7836706ca17cc2c8807900ca05b40e14ba5957a2acc28e817914f52e7e6ad879711762e7a5d1c7030db92e864ae8003053d0c66340882a860b0c641824b97815204ba5c7c94f169b391c32d4acf957626d45678780961326d41ad4731910e1f3c3984149829231f2219c5a90ce9082e219820a960339bc195470581a21c12490c27d0a9d235e29a8e0c8e631d744188730828f34e46928ceb19b2313c1898599155e051c55a444798fa111c63d4147896619ac0a3447d95522c045c7435b8d5a0d6a20cc4fd14da209a05ec20d05ba0b3a03cc46515762a5c2e98ab305ba23ac2fb859100c202f419e81d100d601e420c4323819a2e5a022cab3008a149402083230e120d3c04343239566175c2928b4b0a11099e06f8a40808b011455d42398f9e1d1c3fa422983260a1a022cb4b155e26d419186b9169a3bb455985250bae2e843028a9708fa08e40228267008a2acc2928229069d11f655786b9136a181454b8361156e11ac4e78c67138e37fc73d836719b2235408f800b1a4a34c430e8f19189e0c4c3308deb156614f45758ab519d6004c1128921161205a42cc847d1a7212ec71e8af909663aec6a28edd1d9a2cac335879706161a7c46b4ba19566175c3ca4267956608945d142298452209c1338ba0974705b44138ba184c206d246bc40f11ad0c8e55985d717421234247832297432acc3ca8ab306ca0d9c10682d711990c8e4ed8aa886230c4419148d79c1a1a8420880f111ae09f433a46779bd62d6c57e8e151c2e19dc33c4b9f84122da25ccc9db0bb12d9e333849c95d716d45758348969b0dbc55985d711411cc64158b670e6125be4ce8b38861b2d3418641478c4a09f445d896f18fa31ec2a78147000a0a7a382c2dd0e092dd6088859896cb388c57d43fb87a20fea5a7cb75169e355c21e800516c92c967618ed11dce154420f831117320c8a1fdce0d1c461abc35883fa8b5716ac5924b9d8f9e29da1fdce0915f62d6c72f83fa841710e4217820a97373b0c7688ee70aa2107c18c8305173310242988ee11dc60fdc75d86f294631bb451847138d9625043898656972f02bc0974b5d912e09b2599cb1916652cae6928d2d0cc62dd257bcab305c6099c16a4a9d9cc239ca500c0b313b1157e692859f0c4a2bc42af4949822e043c4a4497b9a9a353c1528a0088e32af42388b2a92df336455986250abe12443e9c7d319fd246e76e891b1dbd24363178648835f004c007890c835b25e40d6897b035e2a72396c1070fce1cb2327c475043a193a34ec011001e25ba18ec69d06390a0e141831c8d3f1a7434f43f185061a7a18cc3f106310c461f883108d5f2bdc3574b1995ee393257dcaf71c950bae1758afa823f047c57d430b9ae20c2a57ccd0b15f1158e005856294af0a9c52b4921842e2d723d7c7af15651bfe49086fe8b5f16bc55f4acf81be2c62117c22f159d236e36288da95d3121c2ed850e9273273c49c469b8d362afa334c9290cd1212e332884a8bf7033c2fd47658eca2aea566cacd1579021e06680868257121409542e1868e0b8252dca5b15d116566b78d6b061616524ddc08f04d91b0663e8c7b0d820542468c58d0619179e4dd85e68abf23442af44f589ea3b725cac88717271f3c43047679aae19d232dce610ecd0be632d82f8847308e45574b918d661adc0e54b8f85ae088416544f78dc213da5c5c43d0cc5097612e8af8947728ec57c4b898b8e186a57ece2115f92e1e2d48d56883b0f0c0e840bd817a10723c2c3130f0a313a5c2c4fd09392e0e63e814718f52d8e55d89af1382181a105c20b03a11c1617b82ce82971a1c382414998f605240a546c1800a1b0233dc54f0cf5018e03185fe8f731eec76a42d385a60b3a33bc913078e157c3dc8b510ced12ce6278cd916c610f400284b296ff37ac55b8e0107722c8a3dfc78307a118a670a8e17123a1efa0a7c14f0c511d261898749189d269625e821291e72bf44d288f296fb38245ad438585e60e125bcc2ef0f120b3a5bacae90522355a5b8ce671cd22dbe21784371591015e559804100ad2b7656e8abe96db041407a43fb9ce6391c4f98e5b065e26fc1fd4b6b9ade0c2a3b1cedd14ca3b7a354c4390ec5104e3548598817b104c03080bc96d3342457c4b658f32)))) (q (q (ReplayFast.packedGroup 6 0x2f7e09e871c8cff2acc292867e95372a6c51d4bdd956621ac3ba88be94572acc3ba8a2a97b72afc54b8a0b926622de5058b8d116d2eae3818abe942f29bc2f2462194da2eaa21bcabb152e10da0f8c6ab03e218842aa41f195762f2456b893d03e10d6e55d836f06c20d6c55b451f942e147a5ecc5270a1126965b485cd14751236246848f0ada26925accceb156a2acc66b85cd16b125b64b684c897af14bc29c88e292432c84490862497ab1fa4423412d827611640964bd38736079401687f697a31bf45e74839868a20e21cecabd03a20cb41ce4bcf955e00f409b85fc979b2e1c59c435183a212fc1a84bcb9ce226f25e4cabb15ae1f0a5e3c6fd05752f1601981d082c305843ee4a1d924e28725e1c19105fe0a1a5e0c459159110de55d89270ba5082e21b820a977f15141b0889490472ae44938822972f04d45cb4bbd823a1d640dd4b378a7a2252260cabd02f213021d2cb3707492eee2eb879483db07b455a4a9b8d1e2ad46768cf515352ee66968d470f2d07e63db81f915692ede2eb8a1a976b12fc560c1d1092a2b023e3c7c715752e1e189868f19ea2da4697854b170e0be25d8c927157515ee2a8857a97572afc54b892709c110ce2cf84328e0f04d438344f3811e13ca5d4cc67105e234a4a2cabd08de12fc3c8469388de14f4287457b8d121a4c2c2891306210e9e4a689270b6a15ea104c4811289080667f8d0104122acc2e68ab504020e9a5c9c7e50bbd22d611188b4806b2acc171803495e30bcc3c582c295170aec30388dd128119d66288aaf18ce20bc2af42f986261a3c67a8b690b3210f45958d250b3e0be45788674922f149442041af8d8a06ba03ec36100f92416057836a80fb01f4237807d0a8a146c28647e382ee1374256428988be0a22278cabf14da13c2137c26f0fc5211644685a489e705e448244f18e061382151c4f109e6238a056c2a3015a0e8a138c09504e106be4448b9280fb06bc5d88abf00fa016c55d89b50d72249c15d8ba905110ec644487e5146901f655e8bb100fa0ec42438baa8763117c2a2805b035e2abc1a283af07620edc55f87e514da2aec49384e70b820bdc41c8a8b127501f655e8bb1035e01f4243869b157501f65d88abf1576249c3628aaf157a29b40d785450fca282c273872f05b20b0428683450b8220e448b845f00fa0ccc1d7805a80fb21144e2807d0829245e16d837f122d2ec62eb848117612ece20886b09763151428345e7942a179a46ccabb123e174a2e7c8d9114507f62e781fc83db07b40f241e983d607a22f6c8670eb217b20d7cabb152e2afc24081ae86db19c411c41af95762a5c489854517620db40d74bb19226151428341af957e06bc575466f8f4619bc45345b78b6e15e25d7c33b03a12eb63558c5097572aec55f8a970d351f8e24a87e303a12e8e55f8a6d174528d64358a3494172afc3f28a0a928706444a143a783f20742028c051074d2ea623283fe94232afc3ed8a10926b26f45a28e6e8b2b1a7c2ca4099813209aa3e3c9cf15ae0382150c6cb1269078e76683f70f8d0246048809f03c50a76150829d03a12e9e25c85128b5712042d54a9b844e21b45b4446d827611b2320ceed0aa10d460c3894282ab188c1a881550c8126de4db8edc8fc702543f1462b8c56072a0d4c2550351265e4cb8b3883fb14840fe42278cc22da41138af88517175c0688a9a835f16d40d7426f851609ba5d2c34d04fd2e7e1db897484df05dc1374a9b85ee22b248ec9271575244e54d8aba8d4737fc55b86a70d46385470b891d1c1a244c207895d16fb355c1854b4f9066150a52cc31314b1012629e804896972afc54b8ae295972abc6288aca967b388c3574b339c7a1baa597c6250b52157a590c55f0cda16a43124a5b956614744034a598cc22da2403cab305ae201a33fc67f1565289e2eb8a27157d294e55982e305a9241e23b89f68467084c11882330965201e0bc81ba8fa7124445d87d28dff2acc28e817911851506087815e809315042eb8b4b0a82012455d85b5124e1404101454180922afc4938aba856b1e5c15a879916d112ce1a78794856b356c59e8b9e84fb038c69c8e0916b619dc13e83d081c72adc70083b916f901260248045157d012655d80491566038c022890681c712cc0248045155e2aec5118a83136a2acc29d8b4b156e271c15a8abb156e2acc55789b5153213e43c0854114da2a0c55d89b501c61e0437f85e50d6e0fa22a0c0df157a201c1b28367146d0ad619a83c10d6e237427c82b50a4a0fa45908a1a89f30dbc45044b39576012455984b3008a241c55f44b380922acc25985410bae13e2483ca970fca2a0c45b84e7090e29b455e851d14b113e655f8a83157614ec5a5850309f22adc52983c111be23741f48a1b0ac729b459045418ac601142598ab3009215022b1c045157d15065418b4b01a22c542738a6d157a147452c44ff95322afa259cab3008a2afc5a5852515662aec54c80d10a120d9c1b28a3681c72aec4da8a230f02019635b870280930114032804901c62abc55f84b30a762ada259cabb1532174a071cab300ca038c27c8abd02f229ea071c045009201942818ab30a762adc55f8abb1532294c34d82bb13c627844a0404980ca39ec55d85db1ac63bb427c84ff0a06011478b8e5319b223546758cf5156a34e408f800b1566) (q (ReplayFast.packedGroup 6 0x224a01fcab303de00fc28c419b95422d6a034cab503360d1c16082bd0a7a01a40688aaf01be2aec54b895f157101a655f840d090216d4104806907b6141c0c687f28337066c06e80db1411270e3328878892f2aec55c86fd124e125a393c3610e4d0ebe19983ae92bf2aec49389c89257287455d461f881a2afa0cdc19b156a0b0415e82b70556187c55b895f157e209c27e80d1081a2aec55783db12562ae44da80d917ce13e44c2cab9157610cc55e80df01a2276c55781d917ba174c4da898515ae21643338b1a92bf066c160895f0a12149455980d1155e2ad406f8abb152e1aea4afc61f156e066c55a80df06de270c38b863901b62aec2248a9712be15524e1c2c10751151e2a38abe8c3f0b0429d83a888c324a4200419b858214f41d44155957605544e38ab71572034455789b5123e066c30f8433157a0b0423089c3157210cc55e82bd0c3e0b0420c49c393862c124f2cab70682292a4e1c52500fa2f7455a415595722aec0688aaf136a247c0cd861f08662af416082bd056e037c15589e501b22174426836f0f2a055420c8b048c1f1064582454786c210d20a6c14d0c1d066e55c8547156e2aec4e38a0b0c3e0b0406f83a90a7e270c4f2885d10aa14f40cd49c3957621644e180e08a8f187c2198abd058203442a34281956a016c140454793e22aba140cab5031a151c1404a0b941603445574a0b8c3e10cc55e82c101be282c5158abb152e0da45ec88a1130928ae30f82c1156a14f41d44a0b9416187c1608abf157228ac160861f15722afc5058433157a2b3c5f384f9130928ae55a874106de2b3a505cab70c3e10cc55e82c113e3118429383a90a4a151455a898594562aca30fc481157e187c54b8aba8c3f2aec2198abd14162afa028cab70666151c028861e91c32afc54b89330b95012e0bc804a8fe700a40e14057956605e402b443388de0b0415e8abb08662a5c34b443381be0af416087f306de034455c8aaf157626d44ad86050a0210ca463c9f1156905ae0b588e09023146c40847f3858227d229bc03f130909ce13987f289d305c446344e3890214da09cc13909c613a4471479189fa1e425cdcad7138e178a373c6e717352dde1b7872a8beb1d142fa4af38bae2c72568c361156e0dbc3e143638a360d8a306cb770bdd06ce2f181b30c1902ae55a81910a7a02ac5e9443f890e10fa260cabd064e1302561cad7157525fe0bf842912fe074a328c53b090219421b8c5b506e1262e5f68ab288fb175c23e433b8042008c55b836106660cec29d817c881b16d420649558d0a25c44b44749823e0bac46a868f19d61d2466b492d86d6141a449c7a915a208022e2c09d15860c021c5c2110b8a0e2a420c5270a7e143a2e4c23115e5164e38182748a6f14941b0884087b31cb40e542958d9a1b2c3818713127a09d2096cabf125a13c2053c0a7025a1474349429388de14f43e2845306a20d340d1c04d01f504b655d86b9155e1b1415c82ad014e11bc29e80df0f8a04b455c80a708de147442b84530b822f52096c34d01f6013452081d0814f029c55c8abd10ae217c0d1812d1575068e55f8a6d09c2278c4f08941157504b635c828b155d029e0968aaf0516029a096c6b91575029e55c8abf124e2aea03ac4630b9100ee10a8bfd157a147434982f115761ae4557803b17fa2af40c8853d0c5a2ae455d86b9155e1b1406f80a710be068c55f8a2917fa2af415688930baa1744237819105e2284403a8293025a2aba149c5c1052a0a4c29b4075944e175c55f8abb0bb60a1c3f285c115c614cc5db84fd171a164c55e403b83de013409b803b07b201d2449c46f0a3a14f44498179131625540f58bb497fb068c42b885f15761b2c3668bf91571068e06f85d703452fee0e1847915e52fe655f892709e12fde0968ac897eb0dbc2928041016d2fce3db82a697ab289c2eb8abf0bb614cc5db848709fa2e342b180bb0f21226624a8bc28e572adc22f8345149518b6237872a8c3f22640e841318c3e18b40984b8797de0f42294c2230a5115b616c8789059914a62b685de861b2afc186852895bb2afc23b85d715b9050e0a180ca90f70b5c43d4b1d8a7a12042874b17890a141a583c473163925560c885bf0161221655a853d110922961898b06866322941988ab291a32abc4aa8a408fc72af453a8b2d0fc510ce4688abe84f7163413d8abe824f017431d82f3024d0bae1758cff023e235466c8cd7162e340217cc43305f105560aa8ab296f30b445bc48cf919e2e1a5e6c8cf179919be3378ab895172a2c55d4aeb95d62afa144c289156d1f8e3f18abc908b1aac42245ab8b562afa133c6b904cd2e764448b9c929304644a44a1f8a7e287a43cc93f17a9179e43c85e683ff07fc73349a5934a2a6a113c22714752fc600e801904012fbe011801f04012fb602087088e6f24fc39b4beb808617fa3f9c4b10fe606ea1d1c33d099900be1d6802f07452fa628d850c945721ac515442589c2121c2124b93955e21ac0a74a2f97262afa195ca2f06552c1e5838b5897cf0dbc5ec4be586de146c28441ff9cd207fa2f0c7db14de17823f9c04b0fe50e663f382fd05ee0bcc1cc875f15690b0e0c681c280ff0bcc3c582c280e301fc038828697c70794016828097c32aec36289cf01c122de45b8abe863f0d0c18f43a5956e151c02d83a51495) (ReplayFast.packedGroup 6 0x2ae2147cabf15761f3c43382d911121b144e781af00d2125c3bc877b0aaa0efc34385c5109612ec02e839a84b30a3c55d8ab50076236c54b8d3313f20962147cabf0bae1772117cd33045d09661af822f9a5e102a0efcd25015a15142f888c500762afc06cc28b045e1fdc66b88d480771f3c433803b152e2aea01dcabb01b204cc1138a9b19ae00ec1c5413395761f3c43381110626151c6338c5111120a3c4e787790ef60efc425855481b3219c55a87f70eea2e542a3868e815b2aec55b813301b202b446a811f0016077c05688d5023e096455984b90bae0a2c3fb85451a661d4c34f41df9a4a34c430e869f1772089c088831318ce31440ef811f1a4a34c42bb8bb883bf2afc54b87e50e4e1fdc42282f706c2077a393cabf0fca0b64559805706c2149455e878b1571193669c85a9046115de1458ab519d61fdc67a8ab3056a08bc69c8d44897304cc55f8a9704b22acc43387cf105e02b446a811f156e12e40d78c670222089c2a28d330d3e102c0f48d2f1a722d6419882f30322314441285770d72169225ccab706c204cc3ba872b1569096609987cf156e12e42928361157e2a5c29d850d0b96096225ccab7153e0d845dd8087097104ce05688d5023e358c1f885f1118902b655b836119b22adc056868f023e002c099864d156e04cc03e8ab88c9b2ad43fb8d330c3a1a7c5dc840b1a4a34bc3268abb152e236c4fc835e8c9b2afc66b85d709c515160058d330c3907a66998d450f2d04ce056868f023e002c66b8cd9156e2a7c6b183f10be2187469987f7042a0b7417882cd01aa28245df40ad99ae0b740208ab701a214940568ab715761c9c55f854701a20c4c6288cd902662a5c35d4133956a0bdc0ef40ad8c9a0bac67582f700b6151422f813312ea02b419981eb03d202140df41df956e2ad402d845f0266077a393ccd70a761c9a326cd6307e203442f882f30c992b3e2408826953f015434e45f19a72002c34c861d0b52349469842078be22aca102ca9f040a081c5b84617924e2aea2d6c53f0a7a11a2245c48b0c2d160e2d685828b3f167c5974a7788ca2762527c47f1205292e35c8aba946b2abc02084970bfd28ae1b785f885532aec54b82a89453121c240869a92e32c4c55f45e381a220320a6c14d0bc523ce338883312e2186a3e0c48707510e6e3ba839a83df3b7476f8a0f09da33fc6808bf103de2bbc55987c103e707cc55a40e381c623cc5ad4a1d94522afa455ca97153222aa2fac1cb0e9a17d2505c5d70a0d15f62eb84810af927c62eb85dc8cf32d6c57e8ae10cf1277631289c997e21f2c59f488d864e12aa306c77d14ed10063f484008be318342f84785823e0bac46a868f19d61e1466b478b887e1882247c48f15e905963c5816503851fae3f5888d1469267654183e90bbd264e52a8b7313b9261618885db06091ce663e8c7b13561ce455047518a4e146c2928abd156621d43a840658d660192412cab500b620924c0cabf12462842463ce01156e0ee435348a5865a0742449cab90089213e09a8a4e8e2b223c38a41338626313c09947158c76273c38a47f7956a33ac2e6854c8f032ee45b547538f2e35142ee8d388a2b289c2e9442590aa213c55f8a73084a249c55d416182c2145228fc1a702c61f72157c51f055d1c6e09181450be10b4e17782d28d7f14bc29c8ac88d4b2af423784668d4329b402b8abc8d2f273c35f4489914a19aa1a4c01700222afc244834881b30d8429d80d90582141a2bac1930aea11a21afcc67155e20bc1af466f8d421a945708e0c8c8b0c4c2cc45b78a4a2c722cac5250a1909161a68139067a1142099c135015204ca11fc23f048a06d20e6c1cd1325153667a8b688a8f04441898c6709ef1ab4628438b910e1c6a0f2cbe30fee079205bc5fd016e0e2a25dcaaf17be03ca213c53f0a7a2ad43ba8648881b14fc29d88c7156d0fee32488130c890b964c0849485532aec4a082a8857b2ae448f842884b726d43c042319a8a356a078cb83167d034e3ae8752819318bc38e40299cf62afc2eb8029090227d475d8e3d1bd6358c3a4800b0a12149455985cd057a14f46758cd711aa33d45b48d330c3a0fc455d80d316b234bc2058b6b081e14ec6ff8e0d0d42104455b80df01922ce46f9854d15f62ae478c8eed157a03c42d186b513ae3824290853901a2037455789b50f02088455c8aaf136a247c2d18e3d157e12042eb8eed1d9a3c64466834905ca076456b8667029e16ac168866f13a613dc5ad8b8e81932afc24085d70442032446640f19ca638343508deb1c7a2ae47668df301e23b7476f87a309de243c1fd40c99a5e2afc595899d04c216da014cabb057a00a41b78ab9046237ac06489b5155e0342118c029157e12042eb8aea81932aec06980df1cf614ec55b8e3d15721e047298abf0bae12041188827119a032400b8749001614f4675868f19ea2694699861d0a7214bc7768ecd1e32358c34b826104b601e41688ebb1a4a180c5ac8b71177212ec5958edd0b290af655f85d709020ea215bcabb152e256a155c36f084d082655d8a97086e2ddc4ad40d981ba036c504406984122afc24082bd0582082441384fd157e01a415b82ab01a2103455783db15722aec28089b50a8e036455b8be709f22612104c20901a22aba3f9c4870a11082655d8a9701be257c55c41ef8f96))) (q (q (ReplayFast.packedGroup 6 0x14f4316481186de11942f947f986de1bf430247ed8c9a34945dc45459be6151220dc4151686106a264c53f09911fae3ba8b288f7b19145a886251bfe2adc5918739062915966fa85648dcf0cfc1b843258a3a0c922b8c7bb1daa1b9a280c501124e15c23cbc4870a7a0ea204cc0a101311e36068878c89ab14f426a478b9406074a3c2cedd141a3b7a314c62907722ada3c0cb3d0e4e15523a9c2690fee33623a4c5cd16ea2d422d2cceb0b4915de5b285770e4f2b8470447158fba191a382ce17077223b455b404b95660b5c02546f1957224bc5b3438d865a0e32357c46f0a760d845f4445796a620f424543ad956e0ecc22b83ac8caf185c4a6861e805b2244016870c85cb1df432b428d851a12fc17245e18b2e2cc20d1c13703450c4e55e846f095d030606085e084d30c4c5b48af90ee21912130c26104d217fa355c45d07391a5e312820116a11a3e5c58aa30a5219be14885b883ff26f40ff8e6e8cd7235423f8cd7189e0b8c1d0466396d221b408846618cfe024c16a4621956e0d1456246199576250415d86fd0ba62abc2928a53008217dc0b98591012a16ca306cab914f218622facab505ee20922f8c85510b220822f6c5ed1565178613b80bf08d917663228b508b9303f42e942b380b60aca2e2c6b3147d16e669c8b508963149428444ad89622cb4256406796a6265a031c06700c504460888b6915f21dc45ba45a5897233d457c87f719b22dd22cccab319ae173452c41f389162d4c66c85cd03e6335a056c69501590c2625c83088aef389457d45759c4a2c622aace250d5d152e7118b188a6b14d433745478a6a383a207c40f0cdd15162078e0e8617356418545299ab22ce228acd451ab90bae1758d3089ff0bac699400b85d6002a08fc11f1a6113c608f8d3289d3047c00543318662198a271c3310cd5122e1988d2e86270c4c330447f86261a3a088c1110cc1039e07385c4852b0a5455f447b802a122a21eca97145110364ce8abe839f1f442fa41cd839e0732200c46f10210ec64bf8ab88737004c58342f9919e0be21afca9713f10b3e3ba887f10c6218215ac9130a290a3e4c98ab4850706342ba416b88f605aa12dc25b1575097634b8aba84b3188455f42578bc22afa10bc21709d101d617d807484a711fc2e4423f955a2afa096c103025908be34288f2845b03741b38032845724bc2004227890e14a20f8c069139e2aea0f4cc67105e152a0efcdeb0075071e5d68c6682b337ac01d40ad8c3a02b2099c487166d036623c89f6815b1e04141403b8076336446a811f156602b40ac83f10d3e358c0ef803b156605641f8869f008202b406c8525047e071c0f48ab314a609942928041047e03646b187cf05ba221c0f88a3b02220c4c6338c5101a22aec35582cf152e04cc086860d15ae298c07c41f181b2336446a811f1a661d4a0f4cabf15661494020823f15ee2b3a0efcd251a622ee412e8a3b14a607a40ef8d391a8a356c15a8d4d19ea08d43828cea83d30c4c62889130a2a2ae20efc0d105ba1764115822d069e22820e3cab3156a1c1206ccd6315762acc16e8057157a244c66c88d5023e175c55f81e91ac6294c12982b9057e02cc2df828703e2358c15f82b915660b7402b8abd1576175c55f80b314a6094c3e789130b7e0a1c020851919b2235408f80d9052a071c51d8ceb045e166421e8d010b721ef41138a7d15022ae455d8bb103bd089e2eb8d6316962ae20f8c191156907a669c81e904ba28ec14a8111073604cc633877f0efa273c2aa41df86ae0aea0acc03b19b2235408f800b156602b42a285f10c3a097451d8d311a4a03441798215113603660888c67111e0c4c62886ab0f9e1774489839b0c1a1dfc2eb8abb157e273c0998554807700ec0568abb02b203643c2874909fd056608f868f062631440888c6705d633ac67681df02b20a2c55f41df823e1a3c0888c671576273c1898c510e922afc4958ab882b321143ba8abb139e1fac3f681f082670c4c62881111386319a06cc11f0d1e0c4c628811118ce0bac67583b105162afa01dc0ad0016036469280ad03be0fc434f8d63026634940ef83f11ac602b434f825905162afc1af803b045e219c0ac82f105162aec16c8abf11560a3c2ee882f18ce1dd46768ae518a2145455c41598bba17442ea80d115760b641458abf115608543e78159157e29cc55c41598dba139c24385c1102e02cc4a18861178604e435c825704fd04ce69c813303d10366698861d07e21a7c5dc8d63044e2aec6b185d701b234e46a28d5b1a9e138c63388890d8a15dc14588d50d1e2ad466b83130eea31440ac85a509021fe420683a8844f2aec55f8a970a8e2aec55f8a970fca0b6463388890d8a273c068849707623144189868f044e2a6c3fb8cd700822ae407a8be1148218ec5d88bdf11be2fd434384f103d621bc55e454782221a3c4d28a9b13f23144184882e87632aec4e786c5152e0ec43bc877b0aaa0efc43c86f107fd138e2eb81110d1e089c3fb85b719ad12e6088868e873704441898c67173a3142099c4b915760a2c55f8a9702660e6a25ccab50fee1dd446a868f19ae04441898c6718a22e740ac8abf11b62aea0acc913156a1dd463386ab01a218ec44384e3115a1204450812107522aec1b789390a7e1c540ac439b90ce089c54d8cd70eea029c5ca435f9762) (ReplayFast.packedGroup 6 0x1252247cec1091d17b66f5840e8b9311ec72d89d708ea171637089f30b7b0db456c858f860a3b94298458593ae27cc2abc6e115b2154e1b68ee5062214c62a883248653156c7388328864339bc19044e98de63b8a265c7bb0dc512b63dd8ed6892b253c371448f929e3b5a245ce611ce911ee72f86c688eb397c73a442189d21a621dfc6950d310e6e274861c8017002c30e436d9e2e1ba2198cf170d110c9678b858486133c6437442e59e321612160c09d06010ade54b8abe8567186455942ad8b82132a146c28d15790a5600789a880f7043c03d40ff8b922aea073c0ff01cd03160628abc84eb0c9455e42578d661cda122c3db08f50896007839a842f1fac55a4209925217120fdca4f157907b62568abc83c3059c19841af844a123a0cdc475042d04b6075812c82cf09a4245414b85ee22b208cc30916d103a620886b4818f066c72340c59162283c2de40ab97362ada051cc5108fd028655f8a83130101ee08c836c80ef2aec0168bdb0bae1342034c9d303f61c92016c02d09022afc3ed848715762a5c1cb8ab8807f2adc3058b81067100b6016853d075100b62eb82b9057e2afc55d80e90b7e01a401f88db149a02ac29e8191067a0a1c0168494807f0ab401f80e90b7e0afc15c8a4d03220cf40598495050d01a603b80e90166155c2eb85db0b7e2aec16085d10baa0afc15c829500d2250c4428aaf1786031c06280a317ed01de156803f156603a405985bf058217442ea82bf057229344a1853d03222f0c19e80c70142074403d8077140209fc22c825703d903a62ab85d7157e2aec2ed82e510ce03a40d7877b0ef20efc2c9814b157103a669c85a90aae176c2eb8abb05ca0a54676800b0d32219c55f8deb14de1f6c73d8f1705820ae413a8c67056612e467a866309e2193434f80e90aae176c2eb8abb05ca0a5455f853d0fb60b042e885d505720ab405385250aa62ae451388ab0f9608243fc8245155d03a666b88cf00d22abc628882f0bda35045be8ab91c7a103c5138259169601f4208816714ce278c53e8eed1bfe250415d89af13661114336876703c101a62eb8abf14de1f6c55d85db0d7201a407480ff020e0ada034cabb0d720b042eb8abf0bb60a5415c82b30eb2219c53787db11da2edc0b380690e6e199429840698e1e072c56b806885cb2acc29280a70bae2afc2ab853d0fb62aec16085d10baa0ab42ed86211572289c21b88ab0f961fe45578661048b010412285fc84af21a429280a70bae2afc2ab853d14de1f6c55d82c1055a176c5ca82e5112a1dfc1b78257077e144c2c981cd0e6e19945de8530852b219c55f87db052a0e2a15bc4210e1e204c12b42758a7a0ea455c82b70866155c2ed85d70572289c55f8abb04ea28440b389e30b8214f44a0851b00fa163c55b8465139e1c1c14942b7955e2aec35c85570f9e2ae415b8ab9136a176c2eb8a27157e0e5c4f78a88856f2f9415b8adc91db24fc54b8ad711d9155e2ab8ab885672adc3958281120a0aca476c6b90fb624fc49e83bf0e1e01a6034877b12cd155e55d8abd0a7a155c1b7851b0a19155e1d482b9055a23b43ed88f3152e2b8c2e0807d156e10dc55e853d0f8a114c47a892708661f0c149834d0e0e2d5c2ab827e91eb2abc35c851b056e0dbc28648f385162af447685d717ca2abc35c82b691db2b7455e48cf98ce2b2c5ba86b9071633b226ac46f0b7e0cf426d84d490a326dc3c2828510a122ae2e085b5169507863d581e0913737ac3d5486198a2234a3e5c43d0a191ea63d487cb10c11bee72986fb0e4e397a39ece530d8e397c71e857a8e4f152c39385748cb331f439e8c7a83c3218c7298e5f0d8e3b3475d89d70cb22d6c75d8abd10f621f457781e08e5331f463d8b830e7a2d2230dcabd0b1a222c1ce45c78b8e1ca430d41e196920782015c04d005603ea0a5c92f029522466fa8e0901c5222e55e858d14e920fe6a7883f1a9921fe0118021154921f608781130c51046e08c811b0c5121ee00c801b1549218e6f5857a8f1707dc502878a90c3294410048519dba3b7c4db88a7141a1ca218cc83306311d6e4f98f190eb5110e2218a208f9b2e2c42247a18cf2391a3a3ccf50cc517b6245886d16a5150e3a385428bd32af453c88af0bd116de2d48b7c8a87150c0e9458196b615d22bdcdf3080915de5a98b8a884b24440fb406980d22aea202c5470aed0aae5048b3683c31b842bd406980d22afc21285d7055501a62c0842506de01a43d082fd00ba1cac0f088f510fa222c4288405124e2ae2202c53d0d722a5c1b78ab30b961d0428688b30a4e146c2028abd0f9a17b22c0c4250bae0aaa202c9b913621012212c425157114c640287f48a2711944c144d189021602212c6b9084a134448984810a7a0ea2268c07d156e0ad435c8959056e088430f4425957e2a5c4ad4069957213441b7807d156e23d403e8ab705fa0ad4034887b0849134655c86b909a22afc54b895a89a3175c2db440988123bb4298441b869e144a12bcabf04ae139c49f870281732adc1a2845f0749029605280b9083501c603884d090ab0d3c258484b89c618946f58b23170e0c52189cabd097e0c4a22bcceb156a169446984568c2f185c53041ff83fe3b021d8c3b107f115ee4a8857a908b0a4455148259a4a1a3a1c6c51b071920862d18e531cb5164e2c98abe902f)) (q (ReplayFast.packedGroup 6 0x279c75d8edf0aad15c60a38ab7156a2abc55d8ab315a61cb40f185db039600042b8841f1a7115c655c8aaf157626d4493814714da2ad4559872d156e2b4c0e588af02fe3b343818ad70e2233ac6928dff1ac638f42068e5319ae313c23f811f0ea62ee45b58d2d0c8a173434788630652319c05685ed082211ec0f18eed1cf6176c2988e471cb6156c6f5845c8ab720fc45d8a251236243c409445d93e60cbc7298c4f155e1ef43758bcb0f9623d43d1854f0641107e05985bf04990c867298dff156e1bbc34f868283c72ae40a38ab7156a2abc0f1840d1575078e1908d391ca62ae40a38a6d189e11fc692811f0ea6358c0568bb916d617b471e84111bfe2adc6968ceb156a2abc55d8e7b124e26d415d86b30d5a1adc6338703174611f45598cd70b9a1cb41ec86450d1e14c456b88af1dda218c72389830c7e1c44766849d02fe11ec1948e5b11f623a436886d30fba27cc70b8c7d0c260cbc6f5895d0ab6092c0f1857086432ae40a38ab7155e2aec49389b50576037c35986b71746175c1f2427d9d82163a078c0f10fa5078e6338320828f2ae45578abb136a249c55b81e3028e24bc35689cf09f217e20a3c1e308fa319c55e81790a3a11bc55c8aaf189e11fc692811f0ea6358c0568bb916d617b471e84111bfe2adc6968ceb156a0c0c77688ab1cf6176c2e885d5127a0e1469c81471a4a313c3a98d2d03c62abc55b8ab91156176c49e83851a72350473d8eed157a14742378179060611f463383f71d7a11fc08f8d63015a2ee45b585ed1c7a10446ff8ceb156a17343fc8863083e38f4627847f1a4a047c3a98bb91ac62dac4318abb155e2ae44da8ab703c6249c45585db05761adc73d847d18ce2af428e83f708de3af405685ed082237fc6758ab50b462a0c1e086b51bd6237476689d71be60fa4370827b08ba130439488ed11a61eec13e8b4c883f394c6f58df31c12170c7238ecd0b91051e66c8a5b0096051c3228205053e1f4c43188911c8e2a7420f86ed1bd61efa2e1cc671a4a2d6c33b887b10fa2cfa078c8d31546196407841e395722aec0f18aaf136a2adc4978abd08de249c28d835b0a11107e4f98ebd0d6a26fc18b860a83c738f4627847f1a4a047c3a98bb91ac62dac6968ab5156617346758cd70c8a1a3c4318ab9015a17b42088e7b157a146c7768c6707ee11bc75e8e3d1bfe34946278ecd03c63bb455e83f71d7a38f42d186b513ae1b842e18e47153a27cc56c8ee50aa2107c4c2888b0bae0c92445cabd0a363bb41fb846f1d7a225434a41e39ca611ec4eb86e1065227cc0f18ad90f3a3b942a8841f130a0c942c682210bae186c1b8822d07b60f7444581c28653319c6278aaf0ed211d472d8e470652224244ac58d04420dc41ee8907111724241d445c398ce37fc6928c4f0e7238246f58df283c72af428d83f708de3af46928ecd15b23b942a8841f130a0c942e1888b03c61ca4760859f11291ca655e851b13562e0c452831286531ca42cf432186420ca45c18b488e7337fc39c8ab691533b04256888306da0c444548324927b037c4af8abb1702256a39cc89116b61ce42cf49399706167a497c5db1576273c495424d85e6085412640658576019434d492984562b5a490cc4f0c8a34e46928b511bfe2abc3de883f092218a459187eb924204543f547bb9dda3b341b68ad90f751cde55e8ebd07ee1cda206ca23081a2acc396890587b22b5c38048fd90c618722dec9f30b7919de6ff8deb0ea634b46a08aa31be6382455b8ceb156a2d6c33b873911a50026540800891eb3b0c25686e891e73b0c2564895912a26fa476c2d7042a0bcc57f89db05991efe67587bf17de1ef23dfcdff156e33ac55a8b230f7e1ef2467c01f0ec510364558a9908fa264446f88dd081922ae450836706ca01e2298cdff189e19145a885311c1237ac6f9424d919a100c4ed86bd031e0934143453191222d6c312887d02362572206ca99126610341f48b8d0ef501de4f9832f137e1ee43e586e507ee0db475d898500ee14c244ac89116a9163e25684cb8996163a3ebc6ef0dd11f363e987d70f9a20f40f048859bd60c52441cecd0dc90f6656983d88dd33b3437448698a9e138a409c9bf0f951f5e42287d28c173af455e8ec1095a1f5c2a883250c162612348c9bf17961e7434886ea8ff31a3c55188d317060a7a3f5cd250c4a03c42cf47d39a72350455187d30d1d1d4e23f87528f9727cc19784cb0f720db43ddcee50a6226120e7cad3039d192e55f893d0c951dee55f89331506286a3bccabf15061de23b0cabf15061d822dececd032e16f23bcc92309cd1d6e76883051dce14c21aec3c306b91cde7608ee503c60cc42b3870f864a2612140c2f705011c1e6f9873d0df61612379c74b095d198e35a89bf13ae3b043728ed11dce198a374c6e51649001e44180068dc703d44e288fc8d8f14f424085d707511aae06883a08d3f1e7455046898d1209a2315c82d0c5507fe5a48768814327543c040779d9a3b9c76881fe805b01dc55e8ab9005a146c55d8af3157e2a5c0504699957a14ac35545c58d6a2a7418b85c48b7b1b842de458f86da163a34ac6b5153a161230cc9131dda1862344c86d0a99198e18486188c43396c43e8b408233044443681188c3b1ac43b489d70eb5186630c83108aa71b942a946198aa20b92305c41f07ee) (ReplayFast.packedGroup 6 0x10b4327853d08de37fc6f987c50a1a2ac43c0836f069e2644303821f015e394c39e8279074238f44eb8b0d05a215ec0dd8769079616f222ec275157a146c2ed8692885b335c6b18c6704ea2af4627812f063634e45c185bf0166085426a8898881b394c3b440518032006c02843d5956e1abc55e43a588de1bd20ddc8630375008e01181f915810c4e55e851b062501b655b805b074a01b45d7431b9a4a335c1348d2d1566078418d8aa3117634943478aa3065312443d443159cb621ec5a0412f9a4a319c0888d2d1a82313c0978aa30a52001414f8b8309c50ad616b83a0825f04446968c4f155e35045518529107e21a2037c5d7101901ae414812f00de01ac135428389fa297c36e427d823e0e6a0ffc1ff13e509d655e86af014109ce29d8a84837737cc3b48e0913e62d6c5aa81ba84bf1c9c37c85c88237319c08d40f19a4a313c3a98d2d1a72350407842518b9a1a3c1af8d62849f02fc257424d8abe2dfa114cabd08ee2acc13a8acd017614740bc858d04420b5c139411b828e046a10dc1c10c4906be027843a823734946278aaf164606bc08d81dd144a19ea078c52901e20702101c6250ac906be6928b2310fe21ec552829f035d07066758329156906ee35a89bf13ae09f20d7c9ab0629063e55e821f0f1211cc44640ff81fe2ae20a4cd250f3a2c2c07f8696828f3494627864516a21fac55740ff907e289448740a1828e2afc2eb81af15722aec48f8aaf136a3bb40a38abf01fe08840a48ab50b5612046ff8c4f08fe349408f87531772358c5b58d2d19d611f466b86451566173434788d7015a17b405085a315ba16d41a48419104e3aec73d8e3d12921624431818f119a0ea435a8d3905a2093c12f89d716a21afc6a6842d0c4a246c4488e47153a27cc24a830906220b942a88ee51d9a2b620d7cab5028e2afc07f8221035e37fc627847f1a4a047c3a98bb91ac62dac6968ceb19ae191455985cd0d1e235c05685ed014239ec56e8ebb1ca63bb42da83490902209c71e858910c6063c46683a91a720b44127852f0a722d446a68b710c4a1da444889f31c8e396c4df8ec1095a3b3433141af828e2afc07f8aa900522ad20c7c0b3049905260a38abf044208fc55e40ff95722adc55780ff081a2ad40a48ab301fe2adc10b8ab907aa2abc5ee8147157e120455f85b51576088428089b50c1d052655b852501fe2abc55c840d15761ae44da89c7123e28ac44f412789121d9a078cd25189e1d4c6968d391a8233ac55a80f1155d03fe5578ab715722ad4093877d0efe217407f412795722adc55782b507aa051c55f8ab9156e349462787531a5a11fc08f8bb9073633ac55a8aaf090216d455d8e7b040625344cf8e3d08c63b340938d391a82088411f85ab0af2106475d8589031e076442c83a90a5e14e40a4821b09020ea429f885903b22a5454789b50b6a292c55a85250f2a0b5c0d7816d145620dc0c984c7050611944e082a70c6618e449b849316be02d441585f102c607042ae83f90375086e5598cd717ba173410b864502be0c2c18e85ed0822086c6338b0908c22b5a10dceed1ca637fc17c88d710c614c430e865d0922229a0c7c147155e2ad455f84810b6a080c1ee8ab7044208fc75d8d25189e1d4c69681271a72350455c83d51d9a3bb471e8e7b1ca611fc08f8bb9073633ac575834f09622acc66b8bdd0b9a085c322830b02be2d4418e85ed082208b45778b3f08b9049e0a38abf090216d410d80b30af2049c0c786bd04a20bcc1434127828e2afc2da8481043615e42c48ab7156a02cc2d7846304060f741ed834f14160bcc5cc8127049e08a42d645319ca611ec4eb8eed1bea224437d8e4713e6396c56c88830cc60c240af86190f463b92231c8871569049e059834f13b62e64284812705a2145c2318bc0895303f4329445d8ece23f220fcabb0d72096a206c91311b10f966ff8ab716d62ac44318b65154620fc1e843d5957a2b740a3cab9156e2abc21b814686172df4337830a86532acc66b85cd0bb10c864488e46848b394c37d847b0b09078e25f84a8828f051c0f185db1155051e0a38ab9156e2ad45578ab30e5a155c71e8c4f08fe349408f87531772358c5b58d2d19d6335c3228ab5156617343478863015a17b42088aaf156e2ae40a38abb081a394c23d8a6d15a6249c4da872d126e078c7768e7b0bb637fc633832913e60cbc1ea841f0cce079c3788aa70e4637ac6f98e090e72391c72d83210b6a0f9412680dd06ca0912190c9210dd62f2c76683210f7220fc51286c90dd1107e0f18ceb1a4a37fc55c8d631c7a2abc55a8ab7028e2aec559840d1ca6335c627847f023e1d4c5dc8b6b1a5a19142e6868f10c60ca405685ed082211ec73d89f3065e319c5368ad3124e26d439689371dda176c0e58001115e3b340bf841f1a7214c47238e5b1bd6248419086eb107e28945e5890f08b9155e55d892712522c2222ec7b90fad0c8669c8ecd1ca634946278aaf12421bac5e587b90dd21bbc1908e670cb22e0c35443d599d634946ff8ab91ac638f45578ab5156e051c55d8ab3081a394c66b8c4f08fe047c3a98bb916d634b432285cd0d1e218c19480ad0bda104423d8e7b13e60cbc63381e31dda26d449385db14da15c433381e707aa1fa437881a71bd63b346f98e090e72391c72d855b08ba34e440f85e513de))))) (q (q (q (ReplayFast.packedGroup 6 0x1b655f8a830faa268c1f34051957e1f5450b403980562ae401c8ab7155e01fc03280d880732ae455f86af157a29b429d836100562abc3b28abb136a248c3bc86dd00ca288c3f3848713c22e8c5c8850d0fb2048c0a283370a4a149c55980510f5e00e469c880b101e0d1405c8a570f662c1201cc02b15762ae455789b50d5e2af455f8a6d12461b744f087790fce2e445118ba30fb2048c0a2833506c214ec243850d0a4a149c55985e70eca019419b805100da17341dc8e011ac6313c23f80391a4a09f46f583f10d4e047c66b826917722dac5588b3d1d763bb473d85a31d9a04bc3d68df30e4e1714724808b0d5e2ae45578abd00ca0d84395408b99d6046a036cab3155e3b7476f8359141e21cc0b0405186c22ad42fa82f700a227940c3818d00d901fe55f8a730faa1de2037c8dd0e0101b64ed806c80972aec56b899080732afc54187d5065100be08c875280572ae4557802b157626d455f8927005e2adc21b806f157a00e428d846f00b219cc5398a890faa01fc2ed85d10baa24f44328bb70576067453e8b9100961d7c0c2818b03b22aec493803914e62abc4da86730c2a1f5402c88750f4a0d2c41889d10a3e1ffc0018623034a0a9c1898627026602a404584390285012e5598385009214341b78b63157a146c55986a50c2a069c02588070626082c0ed898905be14b44c6407f95722aec55f806f0072249c5578abd00b211bc0178ab7086e01fc627847f00de2af409f875309e20e6c6758ab9157e00ac55d8927007229cc55789b50ce6069c02c846f0a360fdc75e802f156e10dc6b18e7b1dda38f47298ecd0b9a12bc26f80d30a9e29a4284836506b6319c22b840b16d60c742f684110d6216143b4886312de2f3406d8cd680ff2acc45083a906ca036c024406f955e2ae455f802f156e10dc03285db00fe2afc0158ab915762abc0178ab700ca176c5368437136a249c455806f06ca0b4454487d50eb20e94457837d0f4a073c402825680df0e5c050806f05a101fe4558ab280df120c3a0402f80562ae473d8abb1dda38f47298ecd157e313c23f8aaf07720d1422f853b06c21abc55e8ebb00de176c34d8065090e27844f18e01017200bc2ca8b911bd633ac3a98ab319ae1aec32284f10b9a358c5a9839b07e2102c3538b6b08222ac45b2847b074a20940a0406f8d5e3aec55e83610a76117c1a28ab9155e00ac55d89b5157e249c73d8eed1c7a3b34627847f11422acc66b8599072e0d7c2788d251ac634b45dc80ad16d601bc5578ab900562afc3578abd06c22284559872d0aae319c55d892714da26d45698937189e11fc2cc84f1072e34945dc835f1ac62dac05685cd19ae14ec58b8ebb08be0d1473d8eed1c7a3b3444f8507158e145c2908487090600c44ed806b001a075c057840319d601fc5bc83d911462b5c17d8d3901e22dbc3888755028e14d420a854f1bea104425b8547080a3b74071406f817200bc4638ceb082219141288e531c02218c23d88d71bd61eb46f9806e82831eb46f98141119e097a1d2caaf13c627845c88a6d136a249c3398a890faa21d43ac89e70f4a053c06989d0872f29b45598aaf0ce61f5443a8759034e2d3c3d287dd106227443118751113d09161b0891680630d8429d845f162e142c4ed81c300aa00c41c0843a82cb0d8429288a1087e219206dc8a1048a0d9c06d816485a301ac050424591420d9c5784201803e006c0c3881680572afc5578ab5005602e421b8ab880b7117c02d8361075d079624281e4805700ac55a80b901b22abc55c853d00ca176c03584830751019655d89b5157e249c0324091956a061c04883d283cb063410e8af480d7161c03541419ca61bec723825f074a396c3d18b6081c7394c23d8585048a1da4071879d161603fc10082ec827f14f423783a880572ad429e802b0bb60ea4241858700d501be37d8e470e0e0f54168402b957e1f5455a8abf155e14f405c8ab900560794557402b957a11bc28d806f0d262aec28685d10baa289c49e8ae306de0d9402c85c10a2600ac05489d9027e050437941e5825a2afc55d8397124e26d44f18b91057500ae55a846f08a614f417b81e506a206344ed802b1569100655f8a970c950b464f9832f05a10f9e55f8a6f0e060df2168c8a903c60b421eace5b0ec61e744df425f9ca6097a194cabf0652177a1d2c9f305a20cbc1fb8ebb1d8212b4441836d1d9a1d6a1c1ca090e810ca65c684e684f321fc13c42d193e60cbc3dc85530bb6132a165c74d03490b1e6338bf112710ad60b38d4085073b341fb86e10e6d09d63428833103507ae557866507cd078e1fb8eba831f22ec19440dd9a4a335c69c84e3156627742af40d980722b7455e403987aa2abc01c8ab904ea2af4037cabb136a249c1ad892f080101ae4ed880c80a70f943b44039955e0f5401c8437157100e6557827507aa01bc06e8abd05ae03640bc852b0a6e2aec55c89b5124e0aec06f82b5043a087c0998283031e00e402981bf12e60dbc289806b03c607aa099c34f0265037655e82d701b20e0c49e8ab881b30bdc2ed82cb058e087410f80dd01b109e643d829d13a506ee0b8821d0c0501be13a82f7155e0f5455d8ab9124e26d466b845d0576037c20185d10baa01bc73d8abd0a363bb4627847f1a4a09f46f58d6307e2047c1348bb916d6103c75e83f7074a) (q (ReplayFast.packedGroup 6 0xf8c40d42b5856a20f459a43198632124c39f450b891220ba109c5db0446216410944c983261322280c53b0b1513c629d892c89d314ec1a2817c89c7019c3d544df956a223c3f841ff866e394c26180b910f607fa26ac53f07bd132e2618dff0f55131e420828e8987394c2c081b5017227cc23a8e3d1689034e26f80d314d112de628821a896316946758ab51566335c2e68b75166912b616c8789119909263b489f30173275c11c402d81721b1c55f87d5157229cc55d892709622edc2e084ad0bb6172c2e885d505b200b403282f701a218dc1d0856d04921dbc09c827e896300b42f144ad805a12a655e82d90a7a0d8c1b3836501a21e241d042ad95762afc3ea82ac892b2a74410848a888f27cc3ce8446855b19a455f892714de176c432864b13c611da0edc1db0632064c15643e387c6124e2e08aec890b09740e5874516210946128826918ce0504628447b957e2a0c0284477905a1f1a239c45d0d66012a238c47713e908e656c8495047105262bd818d13ae1b840f081490621118e2bd818d13ae1b840f0830502930c94105814915b111764da89270575115e3c183d1161a24d211cc20b04721c3a126c9f31676109211fc1f30dca093411f8304834b1ee437281e1034a0c12223c9bf084910e61058324885b38f41908e5b091627cc3678411084b1ee437281e106220696192820b048a078c3cd40c79bfe2ac43d58863034a275c37081e106220c941058ad9018e27ca20ac6250695104671e83211cb6045a11fc325047e102e77081e309d1101655189c906f90fc655b804f173d0f6e3f084a903950ed643183b487ab240447c85f8876b06343b482ca875f27cc1d5cad904150e9e72d8e3d0641002e175800a874b095c27f439784a213fa063c76908ea399c734879d1cb6261c063402382ee007c00d84bf00450e161e8893486fb15dc42285b90a510dc643f887b053d0c2649189550ed90bb63128308822f38f408b414993e61da423a814905d90db63928b4086b737fc5a3816086b334e43a1434b8aca1e8219bc18514e2069219ac3211cb5045e19b811706690c866ff8320866f38f455c89bf0a820cd66ff8691156d0cc648c81f6863f0d842ca40fd81fa0502184c9bf05db15943d08e5a82c337ac0b0414f9bd6053a16fcdeb0f410b2e4f9832f0dc207a4165898485a315dc18542cb95b2082c17242959a4a048c18d428387b60c7a140c2f90b3e37d417640238036007c011427d85022ad212fc0170529095e23f86890ea509462d284b90e8d09367738330848b3b9c320423f9dce159a11ccee50661082e772864083e73b0c76841eb9bea151a0f4ceed06110786776836c839f3bb433e41b5967a11ea0d2c55508f50636208847a83172cf435841878aaa1ac20c2c5550d69059e5a9840a82c319e42ba414f8cf239220a3cb5b1c9105165f58aae8247048c3e640a181422aea0a1c283157901ae2eb806a82832c2455d413383d2319c4178166825f1f7c12b4123805e07ca078c02f19da234c0f980f11569046e18e85ec82332dac05685ec81e32e2c43681e08143271c56b85f280632ae453c8b02805700c455b802b0142120429d83a881b33b7c48d89e702fd02862eb802a806303c4015848115722abc55d89b501b200c4015847d1566046455a8aaf15762b4c11080f109022ae420c8657023602841b0843481b32af42c683a7157a146c015858d01b208842408aaf047e0dc43ab83dd1206241a08dcaaf157226d4559867310ea1d6401c87d10fea20c44e88623117e07ac3a2403182322ad4078802b02462abc07881190056088408d886b15761ae455c89b5086e120432b84190692187c1ee8031014219cc3ac8b93034e08e2091cabd024608845578abb06be08fa091cabd0a3612045598bbb05ae11c40bc83790369046e55c8abb005612041d486571125046607884d1005503c62eb802a80d712041224039957229e44928848805700ac55d806b01b22f6c01c40c983a6280c212406b807200ac55f8aaf00d6176c55c867314e6260455d86b9066a258c56d4077876a0eaa035c06b157501b6292889e80d72afc01c8a9700562abc35c83690fb623843a08795156a0d7c55940398072176c035806d014214f41d4848305a101b65578077156621d40158abf157624cc0358ab7138e2ae433989b5019229cc01c85db0faa1d8404589a300da2af409f8ab510460d540ce814f1722036e3a282ca81932aec55786b715a9022e3ea88310f4d01de01c85db115501ae03b806b157501de3578abc80d72ae455f802b0b460ee401c85db1ac6313c23f8aaf151a2a4477686af06c214ec75d88a11566335c04582691a4a13c469680ad17722dac06d85cd1cf60324633806b19d61914412853501c6380446b8b3d1c7a358c62782691a4a34b4322882508fe13c45dc8b6b10c61ad401c85db00563b3455787ad1c8e2a7434a80770f0a26dc37684470499038e3968a231209032673d8abf0072176c1b088a11566036c2e6872d1ac6313c23f8cd704d213c4015853b011634945dc8b6b015a34b45578ab90d5e3aec7768a91151a26d42d183b91d9a1a344e586ad111e130c2ab8e01118e37ac5588b3d00d633ac32288250f5a152c71e8e470d2a214406488a681b700e42ed8ab500d5022e55f89331506176c3e0805080d70d84397848300d5) (ReplayFast.packedGroup 6 0xc8c4f388231489036e26185650f562c84700806518a100e60148159005a33ac63383970c9a2dac2d48d39157229cc55d89270faa05942588aa30a6a335c29d8ab50b9a01541b0882f162e37ac2a280db0aca1eac5908e0118a200e41ec81d7141213c206dc6af1d7639ec7298e3d07722d940c689d71d9a015455c8029168207fc72d83230916111a041c0490d5e2af2031c04900b30d8429d848114150126068802915722adc02c80db15660b740208525022e230c03188c50091018e06d8ab305ba015c55e40499566149455d892714e61f5403f847b0ef61b544f189e10fe62ba427c8083069e012412d837700c5036e46280da82a71bac377812e81b700b455a85cd157201642d18dff156e33ac633839701a220bc0148abb124e29cc71e8d6302b239ec69c864d0b521f545418b6b04ea2edc2f688ab19ae12c4551886301d2036c55c805900521f5455d892714e62a0c5db8a8681b71d8406d8c51148a2c845508321153a27cc1978ecd084a26fc3768deb1645036e55c892714e6208c43a8ad3136a19cc511808b033a0d5406d81ca825f23cc0f986e5048a073c4c2840b08110166462805882573b341f140599ca62adc0168ceb18ce0e5c068882f00522ae471e8d6302b239ec69c864d0b522dac2f680591566336416e80410a4a17dc08b812b1d9a04bc2ed85d50ba201941028c5117660ad455188630ed227cc19781a5137e396c1908b2103de02e437f8eba825f01644558ab28257016455985250082230c0bc8abc822f175c05e405980521f5455b8abb1572249c539802d156a040402c8759022e208c032803910ea26d433983d901161e9445885db151a2a442a184a1025e147c45586330c4620043fe81ad0bde0f7c0d8839e822f358c080805905b22ae4766802d156a00a42e6815919d6319c1cb864d16d617b43ea85a91a72394c068882f1576249c5398e3d1cf6314452282b51546218c0c681530bb617542e88865176e2a0453e81171642335c020852501a604ac10281bf04ca05cc4648b0c822f38f473d83211cb6122c4f9832f034a37ac08b41539c7a358c67583970c9a2dac4318ecd156a173469c8e53105e22ac66b8b211bd610b2095c7d515762ae476687591bfe2adc4938a731c7a39ec3b489f3065e06944df8e5b01723aec4f7810b0ce220cc0bf8deb0fea26cc3d5887106d9042e6ff8ab71c7a2a845a08deb0f55034e3b18bd101b10166080802d156a173401481591ac633ac63383970c9a2dac2f685a91a72394c6ff8ab715762ae44938e3d1cf62af475e83f708de146c766810b18a2016404584af09ba034c1e88bb3017227cc3b48b651bd62ac2085c3f71ca637fc4178c671c7a2ae46b18ceb056a2a8c43188d7031a07fc05c8b4713e62c843b48cd7115621bc2ea85d1040904062eb8a86817b1234119405580aa1a72050cab319ae1d22014cabf13e22afc2eb802906c210d2014c029157e12042eb80a1156602f43ac8867005a2ad43ba8ab702020a3c420815282032ae405080bd020200b455a80290e622b7475d8ab71bd62acc4338a790eb201ec31481df1bfe1a9c55d89c71d9a247c2d181550b5234e46758cd711aa1fdc27f82310b9a221c71e8e7b06a6229c0e9871f1162314415e860d0c8a1bf404e8b350b6e2ac45b280e905962a745a087ab0ece14c4362863b0d1a0b6425d4101957e175c01480a1017a34e40ef802d1ca62b7408083610869040655f85d71566219c55c8a790eb201ec2d48ceb19ae23543fb84ff04622ad42e68abb156e37fc10b86290d4e040455f84810bae2ad45598775051e21040a9410183a60404458822116fa195c59a8787082504063148ebb1d9a2ae471e8e7b114e057c5d982cb0ed22d946f58ab0817b2b7455e40a582de2ad2050c5410a4a2afc2eb804105ba00a455c8abb005a2ad406880a50e620a8448f848100d6227c2878ab706de14fc4e3841f08d61bf42fe8157027a08bc05e885d0efa216c05040bd93be18cc1a981d311621832052c0d10a82149455f85d700820b740148abb005a1204035889f0b6a143c55b836706ca25c429f820d129a0cfc09580a5109a21744c58ab914f22ad4443875912fa295403d81d3000a22c41a68787152502961b38abf067e076455d894d01a2175c1b280bd0a7e2ae42a0852500820b74014802d133e0294292802d156a1dd44c540a5814a2ae453c8ab5110e1f3c43387210eb225f452a894100f6074c2268030814b01241bb85fd0ed6040408580a48a832b7455e42f5956a1ecc486403195720bd42fe86fd0061096e55d8b9104b514de04788c887c32aec3a985a518a2319c4da83e088eb1a2c3b643159ca638f455c876908ea0c545a4453198ce20bc336407798ce049409082fb05de01da09dc2451d9a1e6a094c05d0c7604ec094452d98a20702141c34f0b6500a655f85d7005a2ad4014828304422afa141c2d90589094e1b282828467175c119416f84a605bc0c981bf0f6e190a213c8e5054d0ba655a879d121e057c174801b0c660a9c21381930c5907fe0ff887d098514ae71e857b0f56144e71e8ab90ed211d4310815e89272dd41be400790e21ec439a8006882f1da420b42b598ce16946758ab517520ad220bc9f307c72af475e83f701710c8e22f80d10faa00b455a8763123604dc0278833082e0c8c0948a09016a))) (q (q (ReplayFast.packedGroup 6 0xd8c15f82b90a7e0fec02e869d127602bc5fd407f80fe0f041b78bba80cf00b455d8029000e008c55b8ab9022e03443ed8a97124e172c21b804105ba08440334117956a1f6c4438a970e421b2c366821710ce1dd44938a730eb2022c2c9870300f6237438885d703a6169c14741158052001c55d8a971572249c55b84370046149402082dd005a2ad436288db139e07c4568851911d6125c10885b2817b273c02cca970d8a2b4424b80b68047008c02c80230052001c55b8ab9086e02f4062cabd0a3612042eb80d105b22914043861b179e27d44fb837703f502f60148abb1572249c5398ab7004612040038ab310ce00b455a87750fb62a5c3ac8887042e022c03d89e111ba22bc3e48a7f0c7e1f740e98347054e1324147402380522aec0168ab5000e2acc3ed80230d5e2af4200808a8047001c0148abb152e2ae4493802d19d6335c46a8ab5156617342a684ff11b6319c5ba816710ce3b343ed81591cf62adc21b8c51026616dc2f680bd022a02f4729802902b200b46758cd711aa2ad455985cd0a9a13fc55d800711b6319c5ba816715722adc21b8c51026616dc2f68dff152e249c50887751cf6031455e8887042e207415387b302be38f45d9812b13e61da401183d116ca37ac55841159a7216a41c585310d9a1b2c3b38ba3157a3af41fb8deb0091031655d802d156a001c0148ab30fb6100404540bd80522aec0038ab9152e01fa045c8670fb62a5c389838a80cf2f3c130869880a314ac0898314807313541d44007800e2acc292898b000e2acc01c85db11420d941b384bd146d00e60038ab300522aec55c80db00a2001c559803900522aec55c892714e6019c2eb80bd01a1019e36e802915722adc55d89e313c219a423b4051800e2acc55e82dd00ad00c671e8b6515720cdc5a084c30172168c32d40098f460552003c8c5007200a455d8ab9124e29cc71e8d6302b200b455a87d50cd2223c003875900120d8401885db0bae21945db8ba3090e10fc2e087770c6a146c29383190a0220ec06281930e2900c61dc8ab50e5a1d644478abb0cd21f542e689271cf633ac0288361156a1cb43ac888f157619a43ea85a91a7217344938a731cf633ac31d89cf0aae3b3462886af0a7605943a983a51d76335c3268deb0c8a2dac59a840f154615ec21a803109be182408b815f01d2055c34086710e7e20cc3fa8a8114fa21c443b85c680a33804353816f02e6036c66b86af11aa3aec3fb8deb09fe19345b58ab116ca014427f864d16d62ac476687d50b5234e4121808b0f4631440ff864509c5014602886af1d7614ec76683610e5a223c33487d5124e0174317863502be1c0c0e583e701d211ec2f48e53068a25d403383b703b501460ce87b3022a191c02887590cd21f5407589e10bd2192c24c83e7037a2a3454889991342067a028c82d03961c6c5098a15055e121c2e58051152226640cf4115956a1cb43ac888f0cd21f54493811505ea18ac07589e1115e17a432588a308f618fc0de8a9105c2110c50f419d9d763b343ac87d514e6057c0ce80e90d0219c439f88330fea2a0c540887110ee394c3b489f3017226dc4288b888013001c01c8ab9156e00242eb82ac80130024068419f94fa2064142871c833b3aec76687590faa249c539815f03a603a40338e5313961a34541876106a6121c4b482af034105ce53987d50cd21d640b78361156a1cb444789270d5e05942f584810a4e228c31a87fb02e61d3c3ea831903a505ce062865082df2ad439686af0a7600c20abc0671ca61a34541876c822f2b5c49382f50c5623fc4f089a680cf057c453824880631ddc2e74009805205646b1802d19d62ae401c8ab5000e1cb455b855718a20e943268b6b0bda1d4c7668abb0cd22b5c4e787d50b5234e42e689271cf6019c75d8deb0202045c26f803119ae191459a8aa3001205566ff87ab1c7a218c55b8ab91ca6031c295818d1dba3b7c4f9832f09de10944878384806300a455d8ab9124e0b740208809021a00c42fe882d1139045e0038759157600a455c80390cd200b455a872d0eee1d1445180010a4e227c1b384ac810714fc1d4406788de146c284836706ca0b643c488cc80131a3454182750e0218ac3b64007957a1abc0168ceb0052358c55c8a7300722ad42e68d390b521f5475e8abd1d9a0fdc0038cd711aa1fdc27f864d16d605642f6800915762adc4e78ab91cf6176c2eb877b125631446f5864500ce0122031cdeb0091002655e846f0a3614241b383650959001e068802900820b7455e8039005a2ad44478ab70c7611bc55d89cf0faa2ae44938a731156176c4328bb7001224ac53e8007148a21bc3db83fb0c8e14fc0c98a8504be18b429b834e809337fc5588e3d1572218c3d581fe800f2aec55b89cf0c7619a43b9874515ae067c3038b6303661bf44d98357073e001c2fe403980c62ae401c804906c200a455d892714e61f545418bb7010600e40148a830faa2aec55c892714e62edc02483610869020e02884870a76141a031c0490d5e2af201cc04900522aec55c81171ac601240318083118a00e208bcab301b7249c53987d502c900e60168ab50b9a0ee46758c67072e20bc0148abb1572249c53981591cf634e432685a90faa2dac76686af02ca3aec66b84b1154614d401c85db10ca37ac2a280db00aa03440148abb1dbe) (ReplayFast.packedGroup 6 0x146c0398ab50b9a33ac3fb8a4500b20e742bb803d017a2ea202cc02b000e349421b8c5108fe047c2e08abb124e13f4519815914da2af403987f717722ad467581750eea221c28d87e301a20b640c78b7d175204ac4e7803d00b1063e2e08abb124e13f4519815914da2af421b8073156a173401580071a4a314423f811f04ae2ee4185817482f734945be818f061501ce28d802b01a2001c16c853d027e143415c82bf15a201cc14941758056001c692843718a211fc08f825717720e6c18e85ed14da2af455d89271466056427e87e31bfe2a0c5358e7b00ce394c7668a81156a085c443877505d20f445d983e313e61da45b28deb156105ce69284b9023e16945dc8ceb156a2acc66b85cd16ea0b420b7c98b069d02064eb808082b3019c243846f119504ae23785c11a9e22ec59f829f100612fc319833d0b5a134a08ac12b0229055e1348743000e3492063cb4915de031a0aac421073616a4692811e82a73aec231414b812a04d4079413395660b8c0208525131623ac14181b682570cf422984db084d0456237862d06a21fba040c8630ed227cc0d28ad9137e1b9472d81e10642022c2cf832503de082a033c02b00ce175c04080d1156a088416c84f9156604543ba82c4822b04ac55b80671576020455a8a7d150200ac5418a491486175c068822105b204740038d2519d60bac27c8cd711aa2acc2e6854d177238f455c8deb0076237446f8b811cf637fc7298ecd16f61fc4099875f103a200c40c81cb1a72353c104874316fa31444178a450d4607043b388630a5606344f9832f022a2ae411085d715761ed43d883571516056208ac14b151625041ed86fd02a62ad455d888f0c760a9c3af8819022a11da0a9caa118ce0be471e8ab91bfe207440188191a72353c180865d128e2c8c2088e6902a5052e01582210bae0562099c12b156e019c55d8081156a29f4540802b1492290c2eb80d104420b6408e84f915662ae45c082a70f6a1ec41ab813307fe2a2c39680c48267175c01580d104420b64162411d85fa221c1664115858212ea040c5d709a1019e015812b156e290c5248abb00ce1f0c4e785f304420b6406f85d70589019e040812b148629242e085d7022a00ac00381fd0902175c6928c670972047c541882f010239ec6f5803b025637fc55b8a431492394c76685c104420b64068828b0afa1e4c2c18ab91c7a2ad467583e11d7617345dc89f1020234e41d488ad042e174c3a1852f0a722f5c1778c51148a1a8c13f895313a62dc45d4848904aa2f3c5d9830b1a9a1d8c4eb87670dc21eac2958b4100cd04560158ab71566149402082e308fa07f4240808704420344461857d0b062ae438482630ba6045420d408182ae04cc2b585610ad215bc015812b156e290c51c8a4714922a0453e85c102b2052c01582d91576099c429885b133e2ae45b183dd156a047401588ad05b22ae40b78adf010208b409b833f152607644a088af129605ea040c02b000e22b40b7844b15be263c17d82ef03fa0b641338ab902e607640b4894103a20cf413b8080823b181c37e89b3179e05541fc82a70ebe25040ba819302d206ec30181d1157a047419e88af0c7a29944724175867e00dc0b9c8ad156a0b64133885310b62ae41ee833f069e1a741f9805d020a11a4549875f0e462504457831282df0bec177802b000e07f416c826715722f3c0b7898f08ca00ac0ec81691282074419e80c1010105be19f81678d3a00dc5b64081899a0204136817b112d056616c82c482af00ac080812b156e2aec5218a490be62ae422e82bb005601ec0998b630ad615a42b78a8114fa2dec2e08a4505b22f3c0a58ab913660f740158ab5110e05543ba83f9059e0a9c1ab81931432182402e88ef018a1a74509833f03ee05a450383a303a1055616c8ab30cfe198416a804102da1494141413381a200aa095c3610bae10d208bcb4707721602050cceb01422ad208acbd704fd019e72d806681b7073c204808a818f1da437089f303c22b6421c808b8622176c182407f9bd637fc3d58c67156e38f4208859f058e115a028c7ab1ca6014203dc2db057500267298ab71c7a37ac00480c680cf2c0456c820b039e0c142048ee10f3639ec4df404585de0c3a016cb4707722d02014c5650061008e28b852f0a21001e01180291576001c06d8ab8800f008c2928029000e1f6c55d8a97156e2ae449385cb00ce29ec016802300ce010437f402d957a00b42eb83a9008900b60688007005210dc55d8927005a2ad402082dd0fb62a5c200871305761bf413285fe80cf00a400387db15762a5c55c89270b9629cc55b802d156a221c3ba88670e42085c36686cb00f600b455a80070eea045406880290fb62aec54b8ab9124e172c55b88870046149402082dd022e019c37e844b00fe14945dd85d704a60d9c2d383a9041a0294297853905a615fc373407f942201fc0ba8467037e0c9c1bb81f9011204ac15384650ebe2a2a03fcab9000e00b455b821700522aec54b80230fb6249c2e580670dfa01fc4878dff02b20f443538115086e38f47298bb3022e3af41fb8ab5110e33ac62883a50ea62ea42e681670eea16a47668e7b142202e44f9876916ca022c55a882f056a34e440e8bf310dd022e5be8deb156101ee55e875901161cb42c9870300f6228c46e87110bae131c0e9412b9142)) (q (ReplayFast.packedGroup 6 0x61c0ff87691d7627cc357832f034a26fc1d340c99ca6053c72d849513e60cbc0d28bcb1665030643e810f00e6019c0328c51156a1cb455d8b7b025a01fc4168c670056001c692882f0122231469c84891ac633ac1758753015a2ee45b585cd17520df429a80df148a249c0ac805909c239ec5418e531d9a2c2c064833d156a18cc01585c11a9a353c14d88030ffe0f7c29f87c100ea134c2e880c108b209da064c62503d6062c05e84c30b023aec3b486af13e60cbc0d289bf1cb6042a05ecb47050237fc0b28cd680ff01cc033806518a21d4c5bd812d1576249c02c84e1156a1cb42e68ceb0122358c015800705b2349403d80d1118a2f3c69c874300fe02f4064837d154614a45d4829f03822fd412e40c9957601cc55a872d124e019c5bd805909c204b403f80bd10fa019401580d100f6001c16c8bcf148a1d8c04888c51a72358c6928ceb05d631443a98bb916d602b415d8deb081e26cc4d781591cf62a0c76685c10a8a03240eb8ab50c662a0453e83f900562dec2e089ed13d612fc077853f01e2075c16c85c10326206447281bb05820d0c4d685fe81e30f7c440833107d503be25f83630c5a134c1a7833d03060742064cebb09861eac0648dff1a9a353c14f853b0a020d8422f843f053601d429080c0817b1c0c56b8745026101fe039806700ca00ac55a872d16f604b40688abb124e01ec00382d9179e29143b18d2518a21d4c04888c51a721d0c6b18ceb05d62ee45b580ad057637ac20789af150229f44d983f902b201642708e7b15063b342e08b3f01922a8c2a2807f0ca61c0c10787450c720fec29f8a190e0a0fac2618881022a3aea03fc0911ac600ac0038d2519d60bac039806700ca31443a98bb916d62aec4938deb156a1cb45bd80d100f60b645e78b3f118a34e43a18aa30a8a2a0c5a48a45015a103c0ac80591d9a170407880bd107e07744538d63000e349467582eb18a21d4c5dc8b6b015a2aec4938deb081e01ec0968ab51cf60b64729882f118a29145e78d39154213ac5a481d10e862a8c2a2818b0192130c2c08ebb0ed21abc28d832d13e60e44077838f065e06941b78cd70086121403f40bd954202f2078c073114e02446b1802b000e349467582eb00ce0194628875317722dac0568abb124e0aec6f5840f135e2a0453e8ab513660fe403d815916f601642708e7b05b22a0c76685c11c2e02ec42180d1118a29145e78d3916921d0c5518545017a1d743aa84410c0227ac41a8ebb0a02132a064c7530e862a8c3d585651bfe18940b281c0817b394c0c58e7b1d9a074c00281d1107237fc3d585810ed227cc19781a5137e396c08540bb9432284c3c5409180e62aec4938067150229f45bd8259152e278c4f08941057626bc4d980c9086e2a0c01580d11576249c54b807300ce2dec12c89e313c2250403d82d901222aec54b892700e6019c5bd825913c627844a082bb13662a0453e89af088a00ac6f5803b000e349421b8c5108fe047c03d8a8301a239ec16c8ecd0b822f844e78889179221e40ad865305821e7c51a84bb19ae017431d863111f2239c134870d156a33b459f88a71bfe385c5dc8d39027e1914353874316a23aec0bd80bc81232f3c5228763057626cc5408a7d135e1114628843d1cf6170403e813f0c6e1e5c75d85d101221dd416783f907d6286450981270176010c3d7820713d207dc488891903a605d41ed40bb8a7a01d401582d901ea17fc09c808f0ede0b0c26740919bfe14f401580071a4a11fc08f8c67105e00bc5dc8deb00763b3467680f101222ea43518aa503a205ec19e8ab108a2130c05d80bf0f560e3c07f82f881932ad410b88870eea0b3c1fc83eb1432284c304828f0c720f6c064417591be2c42093c02b0082079459b870b069d03fe0208cd6817b1d9c02440739576249c5408a7d16f6170455e80ff152e10dc09f8ab5110e1dd4039863b139e1b1430482cf060d01ce07f85c115062aec4938abd152e10dc09f8ab50eea221c2e68ceb0056001c6928c5108fe047c05e8c510056034428d846f05b21d4c12b82690a7a114c0398ced19ae14345878041014e06fc5688811039902f65dc839b1cf6019c7668c67175220bc2bb817b063a17b405e8ab50b9a33ac28d800705b2349417c8cd7008205e40df87b7054e20744018d391a9e049a09fc02b01a2146c237853d027e143415c8ad10526291207fcabb124e00ac2548ab519d6173407f85a50ea615346338c5111aa273c4da86ad0282335c45984f881ff358c01580071a4a12a467582eb157a1abc5dc811916d60fdc75e8e7b00ce3b345418deb01fe28940248aa30e8634e446240ff9ac600ac0038d25095233ac1758abd0d5e2ee408c8e7b00ce3b3454180fe817b2af43578deb07ee3af402440599576249c73d802b000e34940338ecd150613f45198a6d02b201646b180bd0fc612a467582eb02ea26d462887531772046407f41758056001c6928abb124e016453684a919d60bac519815909fa1f8c05e8d631cf6019c7668a83057604ac5dc811901ff37ac6b180071a4a231469c874301fd04ae55d83e10b4a1d4c4cd8c671256314207fcb6b157a0fdc75e8e531c7a01241f28aa3031a03fc20b40bd94da1abc55e405994da2af43578e3d086e314423f802b01a229b455e8abb124e28cc0ac84fd000e0b6469285c10fc6) (ReplayFast.packedGroup 6 0x1941a7834318a2291459b836312da00bc069831b1d76016c5dc811916d6018a001c0911ac600ac0038d2500fe176c4628d39000601d4001802b00e6024455a872d00fe231469c882f0bb617346758d6300b2001c692855718a21d4c3a1837d1546234c06c802b14fa2a0455d892700e62ad4396807f151a353c40188050ffe03442d082910bb6024402c82d916f6273c31d855707be2f3c50c8b3f050a0fb43d9871d122a20b43098043003101d663388ab014212c429440038056024403f88c51a72176c0018075019222aa03ac02b1576024403f88c51a7220bc2ed8ceb1ac6001c16c8d2516f6319c06888ab119a03740508403043a087c628862505de0bec1a78d4f054a227c40284c50412112c0418074800701fc2ed802b000e349467582eb00e62ad439680911ac639ec16c80671d9a2a0c0018c510aae319c06888ab0b4a05cc05681eb0a6a02f4015800700e62ad4396800318a2155c633807f0bb6024445581731a4a358c67582eb0b4a02b429a81eb19ae2dd455d89b5124e39ec0338a831ca63b34319808303ce1acc45383d51bfe0d6c5a383371bd6030205ec0bd06ce015401b80330806227c6ff82ef05f6146c2908b471d7603c43b181970896213a064c02b000e02446b18073156a1cb403f88c51a72176c02c8d250c76155c0648c5100ea086a05ec02b00fe176c0488073156a2aec16c80bd00fe176c55d8b7b03ae0824504881510320f7c29f83a8817b0f6400087891199020e015805d0d3a01cc55a80d1157601fc2ed809105b20f6400087890589000e0158073157620bc0038d2519d60bac55a80911ac6016449382d90ea6000c5dc80ad16d614d40f580bd00fe01cc55a872d1cf600ac16c806715063b34633855701a229145e7876301de00ac06882d9179e291455a863b111e2aec4e785db16f6170423784bf01060f7c0c9881911ca18b41a3871713422b5c07384ba81df3aec0788deb0ac902f605e88bb144a034403a8633167e257400e8bcf116203dc02f40bd8122358c01580071a4a33ac175875317722dac0f580ad0a6a01fc2ed8ab50b9a016455d89271cf6019c5418e531d9a2dec46980bd02c20cdc07f807f0bb601cc55a85cd19d6024473d802b000e34940338a831ca63b3476e8edf03c61e8c27789d707a2243c3b489f3084a26fc72d81471ac622ac07740ff9bd6030207bc9b5112d01d60158a7d15022aec4938073156a01fc546883f1a9e200c40287ff01a2353414d85a109220a9414885db00b20b645bd85c107be14fc50c807507da0d5c22781f509ca131407b8ab512f21f740e981ad0c46051411b86d481ef184409e80f70a7e1cec38c839507520d9c50440f7967e25745e788b10dbe2582078c16103fd03be66b8884800702446b1802b000e349467582eb0ea62ee45b580ad0a6a01fc2ed8073156a1cb42e680591576249c73d80671506394c7668b7b1c7a000c76e8edf03c61e8c50784ed09de05445d083d1121e2ecc4eb80d90912189405e88631682144c1264003805638f40488d63000e349467582eb0ea62ee45b580ad0a6a01fc2ed8e7b00ce2a0c7298ecd000622ac0e080ef19d600ac003807f0bb602444558cd70c8a23144178e3d1ac63494175875317722dac056853500e62ad439680591cf6019c5418e531d9a21f431980c918ce03740f58b65036a37ac06040ef967e2d243128bb310c61da44f9832f0172109475d89bf0d5e0cd206ccc670c760322060ce3d01820522064c02b01a22b7c55d892705b22dec4e7888f0aae0064416889d15ae211c343809d17be03da00cc0d105b200044578a930212043434e82c88007006c0158019000638f40488d63000e349467582eb0ea62ee45b580ad0a6a01fc2ed8073156a1cb402c8e7b1576019c5418e531d9a0344455813710c6335c0e0818d0c8a03642ab82c7019237ac21640d9805638f45418e53031a2b7c493800705b2019c7668a93116237ac4ae81490c4a0302064c33306c2117c0d740c19d761abc216407f8056001c6928ceb05d601cc55a872d0b9a02446b180591576249c73d82d900ce2a0c7298ecd16f61384096806518a21d4c5dc80ad16d601fc06f882d17522314522837d1a7214d4060803d179e04dc16d8a931c7a03644f78deb02a50306039806700ca314455a872d15762dec096807f105a319c01580071a4a20bc04888c51a7212246b18ceb05d61d4c0568bb916d617345d4837d0a6a037c522892702b2016473d8a831d9a17043b180ef022621f4060844b08aa03246a68d4f054a0a7c14d86bf067a01d407840c99c7a001c4628d39105e358c6928e530c4a07ac05e8b6509862d040da85131d76396c06489f3110a0cbc66b81a5115621bc4df85d50409030602c80730122358c6758ab50b9a00ac0038d2505d6019c0328c510ea62ee45b58abb00fe037c3968b7b025a20b4633882f17520df44628d39015a14d42448a450ec603bc039806700ca2aec03f80df0056001c55a872d16f604b44168a450ec631446338d25105e02444628d390912358c67582eb0ea602b45dc8b6b0b9a2ea41be8535124e056402c8e7b1506394c76685c110fa03040e8829f107218946ff81eb017a0d6c0da80c91bd62c8a078c27709a503be033806518a22aec4938e7b0056001c6928a831ca63b345bd8b3f169218940f580bd02c2)))) (q (q (ReplayFast.packedGroup 6 0x1d7c05d85891572120420c865712620f6c56b81d512d60cfc1d4860317ae098c13f40bb83a6229c45881a70a920364214864906a606ac31d86391ca602ec63381cb1086169433382310e8631445be848902361d9c1da40ef956a1dd415383df0c7203640e9893102c6057452e40e7857625040ec875f03860f7c02e869c81bb14fc1d440d9957222c42a483b081930b6411080d10bae0b12060cab3010a0d3c2eb88a0817b15ec5b283710ecd029e3db864681472aac27e8ae70af1026e2bb817a80ef065421140598a7e141a01ccabf00b628ba014cabf00ee27842438029156e087402c8ab914da076405380bd01463aec3278225156a064c04d808d0c76223c2ed80390109026e55f8077000e087402c8029156e029c55c8a6d13c202f40518ebb044a064c3278ceb156a066c04d805b090e05a47668abb124e358c71e82d9105e034446686d5143601943f483e918a218e45d48295000e349425c811f0b4a2ee45b5886318a22ad410e82d901a2047455d8abf0daa20bc6758dff1cf602145208745154a1fec32387b30f6e057c43780e901ba0c8424a89f3065e06944df86ed1bd62c8a05ec0071a4a2adc04d84b9023e358c10e82d901a20e842d280ad97720462053cedf157e3b74276821d090e05a455c8abb124e29b416c80d1069a1b54032827f012a034a051c0071a4a2ae455f8a6d00b208740148ab700ee278404d84b9023e121c0b48ecd1bfe2aec73d8d6305b2028c0038085043a01dc243816900522adc55c80591ac6029c00380591ac6349441f8aa3015a335c0f28aff0b4a0d62056cd63107e2a8c0038d2502221d0c69c88c4814f029c0f287970bb60194628882f0635029e55d8abf000e08740ec82d91a4a2ad467585a50b9a0df405385570d822182053cba901a2314436a8064814703441d086d50b4a01945dc8a4116d62a9446b80311bd61eaa046cabf00b62aec493808d09cd026e55f805b1576249c10e81d905b2319c06888cd0daa286c046c7e908ed01de10e8ab900ed00a655f853b0052023203bcabb157e0b6406886d50d3500a629d8abf1572001c10e80591576249c73d8d6314da003c00981d905b234946f5808506c20ee4292851b0a4200ec66b8ebb11aa047c7668a0902d22c5c2ed85d501a2231413e83a1059a34e42e68ceb0fee0bbc02d869b0e862ee450d89e116d61fa42078029157601cc5518c67054a11dc03b40298a8a00a455d812108ee0a22014c09b00ca291433a80d30051026e06883b906c22afc55c8a6d05b2380419d87ab00623b7c0cb89e70896116c1d9846d0a4610bc32f8a4081272afc53688c113f5024655f87e500b6249c54b832880b32afc55c8bb100b21f9455f4059957e2ae455d8a9704b20164194408d86c210fc55c8a6d123a023402d85730caa2aea046c00f0026175c5d34085956614944c540838126026a040c4870a760ea203fc08d010a09aa033c0070055016e033805b16f62aec02c8ab904b22af400186af156d016e55d80590006019c02d807f157a1a6c55c407f8d5e2ada02dc07f043e176c001805b156e14ec1a285051412141a03fc05b00062adc29d85db00fe120c283407f80b6000c55b853b0bb62c5c516802a80eb0344162407382222ad467585cd0925016e0018361156d016600180590b822adc24388390a760d8402d8345094600ac1b0853b0a1a0b641bf838100c70344427405b956e0d8429d81d107e1016619d800380b22ae455d89cf00c6176c015800315660b6402b8abd0082019c5bd869b025a278c23b882d03ae125c068884f02650166015805918ce20bc02d8d630056001c692800319b2235408f85a517722dac6758b75156a018c2ea8a83156619fc2e882050bb60b6402b8ebb157a39ec55d80671ca63b345bd8ab91c7a249c350806502ca314408c81231766020202dc02b00c6176c00182d900ae2af402d80630056176c00182d900ae2af41b380731571016e02d836500e62ae202dc02b00062acc16c8057157a294c0b680411576019c5bd81c303ae023c55c8bf900ca237c02d407380062aec01582d900ce2dec493869b025a278c15940638056000c55982d900ae2af429280411576019c5bd84f9114205bc1b3836503ae035410f808f146e1b5455c8bf900ca016e3668a630b210166015800300b2087c55981e5069e0aac31b405980062acc55d802b05b2034402183a1014e2ae40018ab31576249c0ac845d05760b6c093400380062ae2021c5db152e178a00ccabb139e2a5c2248bc8800700ac04880031a722312001c003012200ac2f18043157601640398091000600644e78d63124e00ac00382d91a4a019c5408a7d16f6176c432812d02b201944f18477105a3144423868704ba0aec03d809d06de26bc4d98b37088a335c134815706fa2a8c3228d4f19da1ffc31d80d10975010e001809100e600ac00382d91a4a019c3c685db00860194051811e8087016403980910006006429e8d631576249c73d802b00ce2a0c7298ecd16f6176c432812d02b201944f18477105a31446f58653108e097415d803b128e0dbc71e8e69166e0d8c66b8ebb02ae14545b5840f0af62ecc3b489f30172246c0688a44803314f46b18abb124e39ec015800705b234940338a831d9a2dec2e08c67105e03443c683a10c6e12e42ed8865043a087c3c4811f02b2) (q (ReplayFast.packedGroup 6 0x3140454007800e00aa062c325018a0b92051c0a3157d00e601c8abe80b7016c55f414786122afa0a2c0c503d1012e0258abe81c7038c55f413f86be2afa09ec22b157d04e61138abe826f031456e41358fca2afa099c563157d04c63998abe825f1cb455f412d94462afa093c3e9157d048e4f08abe82370da455f4119947a2afa08ac7e7157d044e3f48abe8223249c55f410f93c62afa05dc36f17c202ea085c02b000e2af410f84f281ab0b6404780d50bfd042609a81370739040639184a716b903fe3ba8056818b031455c40f7800e00aa062c02b018a0402046ca410119031607b8ab7086e2abc0438003018903de1b08abb152e175c2388abd14da016c3f280810c2d03c600f801b157a0c9c18940ef865a0f1c1c840e787de2afa070c6b91189037609b890a81b31bb419540d795662ad42e68ceb19ae03046b186c50d72319c628882f05f103065598ab50b9a335c46a87f719d601cc1be8c6709ee1912046cabd179e1f8c0604085893a26d4549406b85b2129425383270f1226ec0e1402f98ce20bc017401980560b6400c85db19fe2aec0428abd15ba015c54b85cd01ae2ad4046802b05b2021455e80570b9a2ad400c8abb15ba2a5c1b3806a811b11e41d489f7038a06ea042c02b0032176c04680850b9a161c55a408d80322aec0468abf152e035c2ed834f01b201ac1c140d98032176c55a85cd11422aca06bc02b0032176c0098004811b00ac55d82d90032176c110808d01aa0f7436a861e811b00642ed800306c210d2035c02b0032176c67f80d705ce072420140658daa2afa021c043157d0066015800700322ad42e6806b00ca08a4001808680cb006455a85cd15660b5c06e80d915762ae45138abf00d62adc536806511ba237c01c40659572023403240dd80ae2af2046cabb01222312032cabf157229b40f780071a4a1dc41758019156a173466c80d9144e01ac55b8251177239ec55d8dff0f321e0c0af8bf11a722cfc02d869b012201943a184e7032a27846b18c511d9a2df40468aa30232319c46b882f0a1618941ad8b47030a037455980410dfd037675d80b913e62a74425814e81b32afc00c8ab50b9a2acc06c80d11629036655f8019156a17345598ab905ae0364350805b09cd036e27e894481b32afc55c8927157501ae00c8ab50b9a2acc55c806b0442087410f8abf06d624740648273157901ae00c8ab50b9a2acc03580dd00322ad42e68ab31572036406d8abf14da15cc243853b063d037600c8ab50b9a2acc16b80571579036e55d8ab9144e249c4a6861e81b3006455a85cd156601ac02d8abe8193088455f822300b60ca205ec9cf105a0382052c42b065a0d72034c933157d006655c802b157601a41458abf129a0b6406880190742088c02d832909510066034828b129a02f400c82bf05162afc03e8ab7014a29b406440bd81462afa00cc0690516253405e848700321a6c06b80d508f22af205ec53d075102ee1b08ab680d301a405e80bb0bae134205ecabf0bae088418640bb817602f403e805e817b02f453680bb00d22adc064cabd08de2fbc5f880d100be10dc52280c18a360e7205ec0bb124e028c02f403980b600e205dc0bb0446249c02d8329095102ee111892700b60ca455e8227043e087415f89f680d313f405d822304422afc49380688177017c0528abf05150296145892709fa028e3f2806980b6139a02fc2d90d5500e61f484e680332afc02d85df007222d200bc7750589005600880151412176c00b8015096500160068015070d000e01585d7090203740038ab701922ae4002843705b2034455d8a9701820a2c55a872d0bae088432b848108321f940018a6113c2250403d8bcf0eea0a3c59f821702be37ac01d8a4101a60b3c6928ceb05d631443a98bb907263b3471e882f1bfe39ec2ee88ad1a720bec177874316fa1a8c558801906de2e0446f84f9158611c41ed81c11d761d9c05e810b01d212544eb89f30dc22b6410580db1dc21e6c4df8e5b08ea394a00ccabb152e2ae46f580071a4a33ac175843718a21d4c5dc874316fa2ac44a082bb136607f455a87751c7a173416c85d71cf60aa400c80e11ca6319c4e68bb3091201a43b380bd0f5601445a089f31cb60cbc4df86e10f7204bc10586ef01b61bac7708b230f36197475d8cd70a36241c02080a4800b0a2c55b80c10192085c11085d71572120455d8ab50eea0b64068861f0b56209c2c488ad05de037414780bb115e0ea400289b50dfa2f3c0a584810832195c2da8bd70d7e09fc5498459014600dc354833f08da05a420e40059576175c55c82210cae120420c88af156e237406882d901ba22b4177846b02fe10a444b8465139e074c00288b903560ce41d4805d0d7e1a745cb844b067e05a402f40bb8bae03441108349115a120441385890b56187c1458ab70182032410b8ab5072616d43ba8ab905b22aec14780bb0dfa26d40a58bcf01b212041108abb00ba18e434e833f03b205a44a083db0b3503661ef819301b205a430181d104c602c45eb827e81b3059c0e140bb8bae08841a489f105162adc06080c901a22ad41c98ab91576195c76680e71572001c1458ab7042e2ad43ba828f02be34e456e8ebb0bae088424088270b56187c068839308322aec32b8e3d1a4a33ac175800b05b220bc73d885f151e2a5442c80ef0326) (ReplayFast.packedGroup 6 0x9fc29080f503a2091c11b844b12a609dc21883ba812b010402d89ff08de01bc55e4091801e00341a74047829a051a013c093157a11bc02c80ab157500960158091004e009402380d100820b6402d8abb0006100c166806900ce176c1118abd027209ec28d809500562ae40688765148a0e7204ac09b03a2025405488f100c6101c28680cb0a5e0a7414c895281372af428d838d065a093a048c69d0055023631b802a80fb00ac16c821d058901c6020805b019204e425740698056010416c82cd0806176c0644067805603442ea82fb08050136111806480832aec0888ab8807b001c00c8b6b0136058c6b1400b9bd61592001c003157a024455c400380162ae4088816f0006006c00f805b030a024406d813a800700ac005804102de2ae4088803d0ba6019c1a680710056000c005803d00820b8c55a80ff08de147402680fd12ae1edc44382a7032606ea026c00b157204440b7803d0ba6019c3668069009a0d3c06781c30002130407384fd00b604ea038c15b086603d2034c0911571019e55c809103790136005816f1572044401e85d3012200ac047846f02f20b8c28e830300ce29d427e804c80cf00ac0668ba4809b04d402d813a807b2adc1b0846f0016147455b853b0a19002e026802b1572000c55a8ab3001605bc08880a309fa10cc09f82d908de00f403d808c809b1abc55b403d81222ae2005cab9012200ac0018ceb01ee349400582eb19ae235455a8ab30b9a15345dc816301360c7406b85351cf62ae4088816f10ae0134015800301ee349406b80670d5e00f2033c02b05b211bc362882f00062ad455985cd01ee349467582eb19ae23542a68bb902c6026c63386b918a2035c6f5851b04ce38f44318171168204dc43d8aa51a720a340c4821505e602cc2df8286809b38f4431816b00b600ba01ecdff113500be0d6815c8007000c55e80911571000e0b78ab900b606140c384870a3614f428682011572016c0c2816f022204ec27e8187090e024428d836f0212000c37e837702ce12ac05780ea800705bc55c811100fa2adc2e9800308660372001c02b00ce349401e8d3902de000c55c811100fa2adc2e98c5115a200bc3a1847f023e2ee40488201030a016c0c38487027613f428d810907ee06f476681551cf63af414f81d116fa025418e85ed01da335c71e8acb1bd6058406a40038056061402d816f00d20684237827b009a0dbc1b0811b156e037c35c80030dfa0b64046404d88de146c29e850c807b0614015816f016200f406f80e10d9a1b2c31b818f009a086427d8a091572069455e80f10a360c9c1a68071164e09fa038c23b047a12aa026c16f016e00ac2df8191007a0bfc03880b108de1b1406f835111ee013407d40b7957a06ac0d6403d80560b6455c803d01222af201ec02b034e2adc0b7851b05e210cc55c811100f606fc01e802b003604440b781a30ba602ec05b41bf80562ae40b7811100ce02c410a81ab04de13f409d41a780fa2ae2058c53d032206f42df80b1090e069c55c41bd8042007455e832d062506e62fd802a836f0b7c4318170836723cc0d94079802a01e2001c00307ad024600180908147000c0514029800600a2049c003012500e6001803880b7000c02d412b800604ac55f40c78006031a004c00300122ae2021c0030085012600180488063000c018406f800601bc55f41b580062aec22e8abe8173000c05c4149800605220d9c003047d06c60018238835f000c55d8473157d051e00181468097000c02540e38006038a0d6c0030651050e00181428357000c02d413f800604fa09ec0030279069e00182588273000c09c41a580062fe20d0c003116d04d60018134833f000c1cc8abe833b000c5d14133800604ca098c003026104be001812e8337000c50d412d800604b20cbc0030d3501960018064832b000c4c88abe831f000c50e418d80062eaa0c3c0030a65049e001812681cf000c07341238006048a08dc00302350466001811880d3000c0344115800604520c2c0030779044e00181128223000c088410f8006043a0c1c00313f905fe00185e482f7000c2ef416f80060ada09dc00309cd01b62ed806c826f34941a5816f1681021e55980fd10a9000e00183610bae10d2001c02b026e000c043408b891e220c09d808a82eb13a455b4137826e2af20b8c495157105160338d250289052e0a58ab282df0dc432e40e98af603a20b6c581066d05ae0c68a7101d1059e0dc860508d6037c53b41659ca61042067caaf05c6004406788d1178903567298dff10c601440c680d482bb27cc3678ebd157a3b341fb815c82c719140e38b74828b335c55982690c8a05120b0c76700322d420afc17103d901fe03f809907a503f655982e302da0b52075c171069d01ce55d88dd01d6041c55a85cd19d601cc1be8c670c8a03f462840d593ae03520aec6e102b9035637080d482bb0eac04541458e86101206ac3af011501d616c807480270354557400580260012045c08b028a07820adcbc7157502160428ab8828f016c0a34109821200aa0acc6e3155d01ae003806a82af11dc55d40fd81fa2aea031c2d900c5037606e8aae82a70b64330404585b201120a8c21d02d5045e08b835a805b00b419040bd817a2aea0a7c0071a4a047c175866b19d5026e692809a8297335c03940c599d62ad446982948117))) (q (q (ReplayFast.packedGroup 6 0xf42ed8ab9069a01941fb8deb000e349467582eb02561fb469c8743001a2aec0018d6300b211bc01a8e3d07ca0c9c01d8dff059a0bec17785d100661a9c28d804100b6066c0d684fd00a2143429786b3156a2b4c02d80411c7a05ac0018d63000e349467582eb02561fb45b58ab11cf63b340178061020e012c5b8840c80c300ac020805b035a3af40038d250396076401881c30f56042c06b405180560d3406882d904fe0564047844b03861e3c0af40358056005c28d839101a22ae401285db069a01942e88abb00060b6401e82cd05f60bbc55a811d008e010402d806115a61acc01384af00da00ac00b851b000e2ae42ed8ab5004a011c55d839100c22b4c01384af1d7a03441a680650d5a319c3598deb00b237fc0018d631a4a33ac175812b0fda2dac5588d390e8600ec16c803d059a0bec17785d100661a9c73d810700961d2c729844b132a0f240c58389053e38f44eb806f01420f94312805102ca27cc01a406d8e8a049c0e5817b0ebe01dc286874b016a16b4061812880c300ac55c80171576000c6b180071a4a33ac17585db004a03441a6806502561fb45b58d390e8637ac01d80591bfe0b6401e82cd05f60bbc2e880330d4e39ec28d882f18a229140ac81d108960f340308e3d12f621bc1f28aa319ae07040b587ab0c4a2d0459181b7146227cc197806d19d6000c6b180071a4a006469c86c318ce3b3412581b280db009c3c784ae80cb00ac02082d9036a01ec0ac403d805601646ff80251cf6001c6928ceb05d62ad455c800d002e2aec0018d63008e146c6f580d100820b6402d8d390446087410f878908f20d3c000832700ca176c0cd80c900e204c40998ebd048208d466b8b1f1a9a23540da82310fee1acc5c886db0db200f406080ad0e8a3b341fe8ab10f560fdc1e8803080cb005c006821d043e11e41a7851b0a1101663578016804b005c3578ab6802f2aec015801700b23aec55e8ab901a2000c02e8ab500da3b34004802500ca018a036c02b000e349455e800300ba33ac1758d63002e37fc02c8ebb1bd6003455c80d118a2291412b8aa5015a0052032c02b022a044c56b804115a62acc10987d880c700ac06882d900ca009a012c02b0006060c068804105b2016c0cd82c48013001c6928ceb05d62ad40018d630306010402d8223043a087c064819b069e01b45598cd715a6038c46a80250fee11843f680ad18ce2dac0a58e7b001100560018d63000e349402e8ceb05d6314412b87ed16d62ac40c1804100b634e403982230f1203240bf80151d9a05143d58e7b00c501ce001805d0306010402d8ecd00ea176c5db81971cf601cc08a81130246055c63340758006013a039c02b0006358c0038d2519d60bac62882570fda2dac5588183105e03143d5806380560344522804105b2034c018404f80ea00aa00bc02b00b22af46f5803b001a2ae406880071a4a0b6400c8abb1cf6000c0088d6300ba2acc66b8ab519d604bc46a82eb0fee1fb45b5840f00c60b34037854500e6013c0158ab9001a2af402c8abb0022000c02e8d39000e34945598ab5025e37ac75d80d105b2018c166807318ce028466b8ceb16ea01bc08e803b1ac60bac46a87f70fda2dac2078e7b15a6038c0138e530bb63b3400b87f11c7a243c2bd80e902921da44eb8edd1dbe27cc50784ed01162e84176404f948a19d4199856500560344522845f07720d8475d8ecd0876013c3b1803080e700ac22f8abb06c22ae4068804105b20434090843b066627140a0813d15ad01be5598cd711aa1fdc6758ab51576000c6b180071a4a34e40398145029631446338ad3027a072a031cab9157a060c020805b0446066c040817e80b300ac55e8abb156e0d8455c80d1009a016421f838106660dfc031404d8056060c02082d900b605fc026819680bb00ac06882f700d1016655b836102e900461b08525002210fc0cb4057800a27da023c02b05b2015a01cc24700c900d62478142806700ac00382d907960f3c43f8aa504f217841a682708023176c0018078801b00ac006834d00561a74082801100062aea008c02b01a20b640338403059a01a42ed85d1157a0a8c28d832d00e100360158ab901a2001c69282d91a7200447298abb1cf6000c6b1800d157a18dc0dc8367045a146c6758ab7161a38f4175800f1bd600ec0de81d1053e271411881b516d604ac207874317660f943b4815c801f176c44f400d80562aec0018e7b03aa034402082d900b6060c034802700ca088c0bf8ecd0056003c2ed800d090e13c40038d2505ee33ac17580031ac60d9c34e89f500da048475d8c670b4a05cc0a580ad0011009e0c18041033a040c01c40118022015401540258082016c0c18093021e05fa008c02b156e023455a81d51572034402082d9004a0bf455d80110d1625941b38033006a00ac0068ab7012a003c0ea80d105b2016c2ed806504461a744fb808700ba2af40978026806b067455e81bd0d3a00d40e8805d138a06bc1b1875f09a9004655c800d156e2aec04a809100562adc012819f1576075455c80d1008200cc00885db035e29140e881bd030601bc01c401180562adc012819f1576271c00182fd0022003c0ea8ab900b628b402c82230332026c09681cb15ae22f4023409b80562aec0018025001e004451680d100660bec17782d9113e141c2978037148a) (ReplayFast.packedGroup 6 0x17b40008e3d1156335c46a87f70e862a8c431816b1bfe235c2cb8ebb01ca3b3473d801710fa00c46f587aa800b002429085d10a1200141a74009805600340688ab9009a121c01d800300d20bbc087812300ba2ad40a98067000213f4020800705b2016c005802b01a2000c03482ef00ce274c0068ab902a6000429f853b0a5e2f5c4a9800f001200ac00680d115720134243803b000601a417e810f0246017455a815300020b640bb849b00261ddc31c8ad308d21924079819303f206a2009c0270396176c0eb89f680133aec6ff80031ac6001c0068a251a72349402e8ceb05d608c45b583bf063a17b455a8ab91d9a004c569800900c5004e55c8deb0029002e1d485db0562066c0138e7b02262b4c0ab8c6700163aec24d851b06c60d3c047827f0106238c2ac837306ea004a005c02b0006358c003800d144a34e4692805d19d60bac1188b6b105e314406284890c4a07ac1df831d0a6a274c00d801f0ec63b34005401d957a3af427a85970b3a1abc0a8846f1bfe00742ed819b1cf6088c08a8113029e0b3402f8ad704620bbc1f08b6b13a61d0c0568aa311ae00c46f587aa803b015c01540178006358c003800d144a34e4692805d19ae23543fb874315462ad400d801f0ec62ae476689d70172031c4f98e53002e038c25b4019805600040038e3d0b2e3aec00680e51a72349451283bf19d60bac11880031ac62dac18e8ab515723b3400c88df15a631443a98743154614d473d886302d602e44f980170c4a2d440e08ba91156176c05e401782e200bc190400b801600c2007c02b05b2075401b8027007203e2000c02b15720344000848708de013455e4001805600340a9802b1a72001c692800d144a0efc001800f157a017467582eb0462358c5b5831d156a006c00f87631d763b340148ab9105e04bc01e8d39000e34940068a25077e000c0078abd00ba33ac17582311ac62dac18e8ab50036007c3b18ebb1d9a00a455c85db1156335c46a87f70e862a8c29a800115a6314473d81c11c7a1894431816b017227cc0b88deb0695000601580031ac6001c0068a251a7234940078abd00ba33ac175823116d60efc18e85db1156335c46a87f70e862a8c29a801d01a201f41a78023156a04bc00d801f0ec63aec7668ab900820b6401f8521000200ac0018d63000e00345128d391a4a017467582eb04622dac1df831d0a6a335c00d801f0ec62ae4068882f003217ec34e804d00ce01a46ff8121031a0bbc6338b71014238f43128863168e00b40b581b7062e06c458080d91cb62214729812d18a100060e18021000239ec04c8127039638f404e88471bd6319c2bd80a102d6189405c8565002d008601585210006358c003800d144a34e4692800f157a017467582eb04622dac1df831d0a6a0074068807d069e008c455801b003e1d8c75d8ecd1572070c00083431cf6049c0e58e3d004214ec29c886300d205ac17780b916e227cc0b887690642394c312812d0a5900860018d63000e00345128d391a4a003c55e805d19d60bac1188b6b077e0c7429a801b003e1d8c75d8ecd008200cc1e9896d013a02242d885bb108e37ac01089d318ce151401a8030807f00ac001800d0bb60074068807d069e227a01ec197004e048c46f8ad318a238f46f58257081e1d0c551857b02d639ec05e80b918ce27cc244841502e100ee10e8168806b0284101400f8056003400e8ab902ee13740a880350a360d3c25a806b03aa003c0134035801a13740bb81ec80532adc01a802b001a2ae40688029090e0132014c02b156e0d1429d801d00520dac1d6802e806b1abc55e403380560b64003807e803b00ac00382d9043e0072017c02b06c20d1429d88390a1a127c2d885bb098a011404f808907a5009676686af1d7606c2010c02b052e011200ec08f012d005e0db89f2801b00ac068804100b6003400b851b1576000c00e82f70086017c2b6813906ca14f4286401d9576007401e8003009d0076015803d004a2ad455c80171576011c068804105b2176c2e8802f0a0600741a680210306009c0cb8ad313de05641bd8a92804300ac00b802501a20b6401e85db15721744017836f0a0600741a6806507ee37ac02c8dff1576000c6b180071a4a33ac17583e10fda2dac5588d390e8611bc01d82cd05f60bbc01986a71cf63b3401084d709b2254c0ac81951ca62dc40c58e3d00a60572010c02b1d7a00ec353851b0082001c69282d9095e1c8c1bc8377006203e43d5809d01ae1e44042401d8056011c55a80d105b204742378abb00060b3417d82ef037a009c31c877709b6008400e8ab5067a1bdc31680a51592064c1e280a707e900be0158ab9002e011c0128ab501a20b6401e811d0bb611bc2e88abb00060b3417d82ef00b2146c017832d01de0e441e183c5017e2b2425780270a1a18e43bb853f0b5a060401f402f80562ae400b8047004a034416c803d0bb611bc6f5803b00b237fc55d8003059a0bec17785d100661a9c020834d00ca00d439183f7005e014401580410226045456b80031ac6001c6928ceb05d604ac3f68b6b1a721d0c73d8ab5136a2b4c36b8b910096009c24e8ebd1d9a04643e48ba115460122028c27f02b2027416d8b8500562ae406882d9069a001c0ac82db002e0c9c0068abb00060b34020805103060402017c02b002e011c01280d105b2)) (q (ReplayFast.packedGroup 3 0x1c51280d11a4a0b6469c8011000a18940508c670a760024166821f0f1228241a0817d076600ba004c001024a04844bb4005805600340008ab700060ee469c80071a4a28941df805d19d60bac1188d6316d60c744638e0100aa00445598cd711aa1fdc3a18aa311ae2d1c0b681170036007c3b18e3d005a05c473d89f30d9e0092000c02b15723b3400084fd0006358c003800d144a007c00d80d10082349416c805b1a72019c00e802b1572000c00680d1009a121c01d800500562ae40018d63000e00345128d391a4a017467582eb04622dac1df831d01a201340a9801b003e1d8c2438123021e006401385db0102) (ReplayFast.packedGroup 1 0x55d80010056000c46240019576000455b80050d5e2af2002cab90056000c02e8001156e0d8402a800d1ac6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000008000000000000000000880049020000820040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000008000000000000000000880049020000820040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000008000000000000000000880049020000820040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 59, 77, 84, 87, 90, 103, 107, 183, 204, 230, 234] 0x44000001000008000000000000000000880049020000820040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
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

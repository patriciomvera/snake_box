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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c5ba87a488772acc3c98b750f2110de0c8853d03d110c62088abe885f24fc3f486b30cb9107e2678b3509a1104655d8933138e26b2207c93d0435102e3f28abe8813096c2e6417d82fa1d6c55e440785ee0b32202c575157d0d8e237850c86bf0d8c1af820e88072af425584b30176136c11343f3956a064429e8284873b0d9c1ce43ef84861f743a6874887d729cc52b43e7955e0b6404780f287c3085416643df859a2c8c16343cd884e108c11343c183c22ad21dfcabf14ba2e2c52c43bd955e026c16c80f2877711c42be43ab8e022aba1d0c9bf13922b2a1cfc9b3135e2b2a1cec365041d0e6e09a8137044d0e662b8839787ba0f6c107439592122ada1c1caaf089e0244077409f955e113c04f80ee86fb119c55d8371923e26a21adc3b1076e089a1accf551ec90aa61548dae86af0aa46d64355855236aa1a9c2a91b510d461548da684c7098c664434f84c6331a1a6c26319890d2e1318cc28693098c660427784ee32ea19cc27719710cde13b8cb6866b09dc65a432384ee32ca13dc27b19390c8613d8c9a863b09ec64c431b84f6325a18cc27b19290c5e0058c8c862b0abc61a4313855e30ca188c2af18610c3e1578c2e861b06946094295852a300a185c29518010a9e1538bf485630a9c5f9427d97ca0ac413e8bd686130ac45e94307936e2aea182cabb134a2e044d4430394e619cc3fa430188be049a176cabb1266271c4d142e1956a1eb45af87aa85ab1b1454b886085a72abc02180ee85772adc29d834507450ade397873115950aa66d180011b490a160ef8ab4850709044a08091010d09fe6058c0d014109ee6488243192509de6578cb103271d840c98ab484df327c5868ca084c732f41258cbe822331f463d8c4f160a314207ec0fd18cd002e0058c7718ce069c0058281055e31dc0888c25186a311c00582af034a31dc0888c7918ba317c6278c51188630cc15b8c22834f30e45818c3a8223319c60d8af71839002e15d8111055e30dc1408c290552306414a8c09034e09bc13b827b04fe098c0058f631ec22e62005c00b174d098e1318bb484ff0a0c5df427b84fe2f3213bc27b17b909be1378bec834f0a145fd4111855e0a040d28295054e312c6268c39187630d46128c27183630546018bf5022209f413b8bd517ae2f445e281a7178504465f28bdf02210aee1578281034a31846318c4f18a20ad46238c35184e0ade6098c0b15e2303215acc51189e30e457f8c3a85630ac45e0823d17850ac613b8bc4855f30ac1238c2c850306941548c16834b0abc158828104fa09dc5f38be917c22f545eb8bd1178a06945e142b1854e2fda157c29518090aa615482a7050a2fe2154c295180d0a9e5f7800317e10a565fe824117fd0a16137828117d509be13d826f17b509ee13f827b179509fe141827f17790a0e14182851ec23d7c5cb428580162e92141c26317650a06137827d17b109be13d826f179109ee13f827b177509fe13f82811ebe3d745ca428180162e8a13fc263176109f61378277178d09be13d826f177109ee13d827d1eba3d6c5c9427d80162e8213dc263175d09de1378bb704ee09ec7ac8f57171d09ee0058b9c84ef098c5d5426f84de09dc7ad8f59172109de0058b9e84df2eb4131caab1751002e5538b9a801300245ab800a84bf00245aa800a84b700245a9800a84ab00245a8800a849f00245a2800a800f0024594800a800b001456d80068497001456c8006848f001456b80068007001456a8006800300045698002848700045688002848300045678002847b0004566800284772ab45548ac6844f2aac5538ac484372aa45568ac2841f2a9c5558ac084172a2c005420793ba002a0eec9db0015076e46c800683b3232400341d7914a000a0eac8a30005074e3b1800683971d1c00141c58d32001a0e1c695000d070632a8006835f186400141ad8c2e000a0d5c6150005069e3098002834b184400141a3800e183c00241a1800e1834002419f800e182c002419d800e1824002419b800e181c0024199800e181400241978006180c000419580061804000418b800617fc0004189800617f40004181800617ec000417f800617e40004163801217cc0054161801217c4005415f801217bc005415d8bc200220adc5cb001105662e4800882af171c00441518b8a0022092c557001104762a7800882270d6c002410b86b20012081c355000904061a9800481ff0d4400240eb869e0012073c34d000903961a5800481c70d2400240d9863a0002064c3170001031e18a8000818b0c2400440c3860e0022060c1a7000902fe0d28004817b068c00240bb8342001205cc19f000902de0ce8004813b066c002408583320012041c197000902060ca800480ff058c000407d82c2000203dc15d000101e6064800480ef031c0024073818a0012038c0c3000901be060800480db02fc002406b817a0012034c0bb0009019e05c800480cb02dc002406380fe0002030c073000901660378004809701ac002402f80d20012016c067000900ae03280048053018c0024027805e0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2aea1aec00506b912ce2598abc895312a455e44af895e2af2256c4ad157912c62588abc8353092c0d441bd837a2aca348c1b7156501d60018074836706cc55941bb83762aca347c2430e911a264d18aba874b0e9455b46838f2e2aca33ec791156519ee3cc8ab28cf31e4c559467784be2a8a1d6c3ad156d0e8e1d18ab68cab296455f45ed94ba2afa2b9ca55157d139e52f8abe89c3296c55f431d94ae2afa188c573157d0a9e120865c801300242f641a789c2139c56440d3863a034c6428c7d18f6069c0698c85022231ec63e8c870e4e319c6358c55054e30e406f8c3a834f2abc09e40d38caa0c4463381a70cee195406982a718ae30f4187860704fe0c2c158863d06122f3c5708bd08cef19545578c5118aa034c15341a7989e31540d382a681a730e40698c3a8ceb0854338c2f3059d155673385551cd106d60da8ab28cdf2aec4da86b9060919b61b5836d041d190655d850f0a1a2a6c320466b99fe1edc680465f88f6083a32dc0090baa17b221bc061005a10da31ec63d17c50c461888c6e88d711ac794465988d63c9a32ac31118e109fe13f8c0e8c0f181c60f4653807e01841c543b99c2a0ee470b46519a9a20dc6a7464f9cce25cc734464d9a9a20ec6a740ff871203fc1c5464b86de2692324c7c1042208ec00282268c8f362417e8d868c8b356c6a68b271a9d190e55780ef15f603b2320c36f134518fe1a284d28c370e4456f838c893f0cc41fc4425890a108629e830c83cb079455a43a985fa221c55a854700b60a1218bc18d110e2ad2189cabf08ce2b2c5338a5a861b143c59c8506856b2af419885a109550abe55e832d09b612ba140caaf01ee2b7c079427b85ba0b1213bc49f157d09be559817b05c606d2131c3a9156d05f611e861a82f705ec0be8ab2834b24a4492821a81fb04ac57a813081f710942108ac881c32aec4d38b831345002e137863f04c609dc14a8cad04f60c4c186800b034a0a041578c8d18f6323c61c82b501f630ec61c8c7d18f6302c60680e10da22aba07dcc13184e03f461c8c7b183603ea07ecc35184630cc6248c5d01fa31ca186c30d18860c5c0888c5886270c5c088831318ba31d40058c8e8c7f332c66a426f99d2339c31f8cd704de336231fc29519520ce41a783219996334a14ac3210c7e0c4463a82950626317a31fcc8b062231bc6338c8918fa2c1c63d4311852a316c62c82b5054f09f461f429584fa0c34622427d862218fc3208295054e18f413e464184fe304231fc607184118f65ef805d17c118ae6ca80071b2d18a66e780051ba1189e55d8ddd06de377a296ce9908ca3a5a28fc52d0a3e2af477c8a171df514b65598ef90a5a3bea28fcef90a3e3bea235c46b1e4a164c791446b957a11aa30ccf4504be3d1a18acf4d00123d3a189c30d18920c54303828118490c36189861904fe0c3230cc6071845185e6e183471b81185614682710131184e55d840f043623744d14611957a11bc201460f956a14f430583cd0c1b061c0f581e48c172ad40f7804d07810a966a682a51a9d182655f8461081e2952303cc1b016a3072302cc7b18fa1cf439c823a8c07024c043460187a60c9420041e1957e297452f893d08c1077e55a81df010607822ffc23b048e089a2fec479065212d22fdcabf14de1f5452e45f9867e0dac18f45f5921e17d22fbc66d0fe917d648a823a89cb1aa4310861a83a73b742728ede83832ad43d381d3038208ea0e9cab50b06074c3d345f387a20f1c11345f1957e29545c28a5c8bdf164c55e45778aee2afa2f5cab30a4a06da2f4c7951565179e55b845f0bcb01541d1459394e2164c55f45e18e4208ea2efc2170432083a2eec5170a422b222e6c5250a11172e3818aae8b932bcc13945c7851605cc13a45c581e603e443580411565017e1cd8227007a03e202ec05f00ba2ad22e1cabd0a3a11e425545bd89b6137411345b981aa035c10745b7891e123410745af956e0ea41d68ae686df23841b78ab68b57021406084ce8b5326a455d45a7851a089a2cec86b10da2abc227858f813603ba2c4c981130e08ea2c2cabb13562dbc4d645838f462ad21efc2f707bd15fe19e84db0aeb134c58984cc8adf27044e68aca80bf017c3208ab68ad72aec54b893f0d96268a2b4c73f0e822b2a2b3c7c90f9a2b2a2b1cab5156e13542a284930746077c07285618106089a207c93f081d157e55d86b3127e26922acc83d10722b2a2a8c53b0aa1155e29d850c8aab25dc4ba823a874f0e9c55b45539a0a346a148cd4d0522353a2a8c345075d153e240854d8a76141a2a5c4810a9314f4283446794fa119a2a0c65f085d079e55a81e716260f02299c533159114de3bc85298e9e1d22288cf0d04aa3c3a280cb21058910a673384291cd113fe4478891025513f671c8e4e89f73a8c1278ea4896f3cbc25b44f7890215c227acb410af1137e5c5845a89ab2adc2a283a684b7096c79c44b784b63cda251c6ad0dfd127e2bd8b1f0ae10b0e1638b1d0585126e353865c89332aec35c8a97135112561fe8b2f07fd124e55a8545078112463d887b5159511f612a847c88ff3b7426f8ede88fb145426b852f0ab111ae79185a31e49096e799825b1e6911a63f687eb0435082e22e88210416119e5408aca88c31fa43f3821a83cf079c55a445d90562dec411445b95761ab44e789a6887f) (ReplayFast.packedGroup 6 0x29c065480185ba0b1a3feccff0f7234023e2c4d90f891fce41787f28ff71a3c10d47f7868615d23f9c83515951fbe72f8e728113022434b47c99b620ccc6d944418882089a3e2c4d715910f7e16e83de8f8720cc11d47bf8ee61ddc10d47bd9a5a35023ddc53d0a0d1ec641988268f5b199415347ab957e08842c883108f53049456447a78a8a141a2f7c86b0f3116962d285ee8f4b246c48b8aca8f47219c3c688608f3b149402083888f37219c3ccc77510c11e5e29f850a8bc714fc29d85e28f2b1a0438f871c8f271dfc3be821a8f2322b445c86ba8d472ad450c87b50d9d076617882ce8383178c35181d903811e363bd8779043511ce23a8473041d1e2e0b68593831a1a6a0fdc5930b1613820fac1f503f60f323c4c48708de120455e878794de0c723c2cab303de00fc0db478395e60ffa32fc5910b260c7223cc4790cbd163e55782e30b1d1e0655e81790a560cc415a8b4709510c7e192831e8ee32abc171808f01dd1dbe194831e891707ac0f783cc8913122c244820e8edb07ac0f782268b47026c1fc45938b26168c55e476b95660b8c3b4c16d03691d9e01b86948ecb1af4153476393c2278c10d476193c222f435d475b9ce610a23a9c2a304d51d2e26c85b109a51d2655780f715de03c23a3c51b06c214323a2c09701e51d0e7218e5c8e0b386c71847018616381237fcdef1c0918ae6f78e0a8c4f18ac31346fd9aa6359a37dcd531ad91bde2a08d3c8c9334a469e46479a52350a1afc35f1a350c6618c8cf68c7b337467b4629863233c230bccdd19e10d4619a86471c390cd618586291c0d0c2e30b830b066a0d446dc46178c2e37c2185c61906161c046bf46198c0e1bfc6b446078bfe1bf46aa45ff8a821bec69f45418a821bdc695454186be18f468e435f86921864683434986320d24679431986460c6466f4031801e003411e805506be00c2043c24101aa0244116808687a30f44489891d078e17fa29bc7b90412192228fc2410cfe1502288c24313c61fac29b427d84fa1c12158c27d18d60ac43038c82864709f4191851f18d911ae288846a8a5b14b423547419db23baa39fcedb1dd11cde76c8ee88e6b3ae476547339d723b22398ce8706a91cbe7318e788e5b399473b472b9cc639da394ce391ca11c8e7088e268e37384c71347199c2238a238bce131c511c561a68dfa855335cc15447139aea0aa2388cd4b1abd1c3e6a48d5e8e17352c6b047099a4634d2005c00b1a251c1e0058d108e0b31ac191427d8e0a09f46204705987a315a18acf3d06290d3e79d831486733cf47a043219e763d02069c0d319f50c260698cf88017034c0058cfc852b0c2467040d38e0a0c841a7833901a60a54655470586123392381c30919c50c5679f831484b73cc412d446b9e3e11aa32ccf1b0cb1144677b85108a5b3bd428843579de20d5a1aace9506a90d4e749835289f73a4427d852d1d3913ee27d8ea88c8f380c314c6171bd90d366df834c869736f41a543379b760cda313cdb70669185e1a886270c5236d430b8dc48c5318a46e946278c4e3782154cd8505510c6e6c1831a861f3604187462b9afa0c2a1a8c70106a218ac6bd86471b1518ae3158d988e03359437fcd510dfb34ec37dcd270def346431ecd030c3333bc1a4c31919b50c8e64082b08633181c30c83490646328c63f83188c33332c666460798d2147e61e8c5284ff2f4413f4359979e09fa18ac359062a18647a54315862a3d4a1acc3590a3e18647a4451f862a3d42288c5111e16147c78045118a223c521abc3571e12147c77f43578a223c4a1aac3550a5a3a821aac4fb1d590d4e1a9852d1d3d0d4e27d8eaa869b0d341a986171b990d4e3148dda869b189c6f4434b86960d3430b8dca869b18a46ec434b8c4e379a19bc3370696185c6e4434b8c52375a19bc6271bc90cd619a83370c2e371a19bc6291ba90cd63138de285530aa419a86471b250cd63158da086370d5c18d86471b210c6e3158d9e861f0d5418786471b1d0c3e3158d9c86170d4c18586471b190c2e3158d9a86130c241a680d3194e0cda184cccb19a10ac6158834b066a0c6c65242b19996333a13fc30f0c0e09fc18582b1061218f2312c62500862aba377cf030a7e3c12371c9e30ea21f7434746e19d1611447464399957e16d41cc46639532142a32ec2410cc619722fcc241011e021a2e4c0010bf10596121847502de0592056c241019a02b404345c7851605cc2e485c689cb08f42724529848614a236cc243031a059224dc241093510be120842e86d30d841b482ed156d0f8616c83e08daf2afc53789e114ad1b5620c8b350835180e06d8241015e0f5c10f86028263016401581308da7019c03b84168da3107457a841683732aec4d28b6d135906de55981b7161206e2065c24701951b3e3d38ab48d931eb455a45798af22afa2b8c571157d15ee2bd8abe800f001c44d46c78f522ad235dc0011151095612a8a308bc7240c55b425f84be178a079c0f3155d1abe37e8aae8d531bfc557431f80020c7a32bc0030cad1a9e12789de8d4b241455b46a3920e2ada350c9ad15751a7e4d28aba8d3b269c55d44ab89562af234dc24302c911b6127846c8d33092c3b846978482021a076c0ed155d03de07b8aae81df03bc55740f181e22aba07ac0f5155d1a5611e803083c7078c55a46939356))) (q (ReplayFast.packedGroup 6 0xf2e70b83cb1c29272670a8b3d1c2d15e655f8311168615e24bec97d1569271609e8739155d20964138b73104924d635986650fa624d207ac0f5155d053e3e2814f02aa16f24e1c26d00de09ca4dfcd390ca235046ab49bd8a7a133c59a8970871f2abc628838e8c1b183455a49b7936e2aea208c0670ed90bb655d82ed16d610424dbc6a116d61a22053c39b014d169e14585a681db2abc02082e301d913462c8857c81d7132407584d0926b24d434582a6908735346a7864d10862b2a4d6caaf01a204343a4499b801a0d9c01b899a935700dc1c449a9957a16841978610934f04e409d81a7073519166ae8645134b34e46a049a3956e0d8415d499f956e098c59883a68edf0cfc1e9876e933b037434a499b841e16e434a49998c721ddc4cbc62102f92656121839c9327214c40d823a89d713ac564498f9576249c4da869e89cb1ddc272498d82da06fa4c5c0db1315252e55982dd0d210e3655d894b0d110e2e1c68b2b0715127e22889b5093d262e057869693130334067820e930b112c564465381fe194c11349838d6a3b124bfc3450da125f62a2828492ef0cac113497596560ff24b9c53d099125c629e84d092df1b34365821a92db049c57d812892d72a0c530496991ba18a24b2c40115de0fea4b1c32f044d257e1278aca89ab016c26a4947956a251c4aecab7156a01442a283a700c2124a4adc86b02da2aca4a8cab30a4a25424acc8a50006089a2d7c3050b5d255e0018433044d254602081b4929f0634264494d807a22f24a5c8df0c25078e55a81e315ca07924a4c16d05c609b24a3c05b0ac52516227879c928700f4113494185fa20a2498c6b9026e2aba495c1830d351e0e0ba84dd096904ae04c83fc80cf04ac03381268e3f1b3420742119bfe38846f586fe841333fc68082090422089a300c3d3064a1e0c30045e18e3e1782492c331157924860da80b70d21246e13680b904e113360c984cc922f04e409d8ac882d305a4486c1830d350c7e1e98343063d19e6559851b157a1d6450b8678921722343cd49098bb6175c18e4907957a146c15a4905956605e4424c03903690e3e191889e870f0e1c59c838e8e071c0c1fb4731813623942d08703967e0fe2314c9cf0d8a1a221afc24b04750d661ac8ceb155e21246288629156a154c454835e852b0d646768ab5156633640f9829519ea3422370c6e10e6113ee37084fa8c4f0d64381430b8f92189a13fc3590f9209fc1858e0a866f1f2419b460786b209fc3038d6c86971f241a547158f921c52184c3590611240e1ac8294863309fc1ac831881a70d64069433586b21f2413f83348e0309fc1ac87c90e011bde1ac827f0ded17fe1ac827f0bfd0d4613f83590f920d44718490184fe0d64314461986b209fc30c48b784fe0d643038d668e130d6413f835e86930d6413f834886470d6413f832282230d6413f81108a830d6413f85411a851bbe00587088a5b1bbc296446b8dde11aa1abc6ef06ad1cd645b87348e6722dc39943538dc20d4a1aac6e11d120d5247fc8b71d691ad645b8eb68d631ac435a821a91f7063c34d48f985e60f8235fcabb0d7e24fc34448f78686104a025c1b5009606ea479c8c108da2b22478cab305ba06d207ac0f515ba03ca477c53d031a0a12475c4350203040411343d19c2a0f4470b48e9806e03ba473cd4d0546353a21ac42d086a2b22472c09b0b420fda471cabf0fca2a0c2b948e185b20b12393cc7d0e4e31ea13ece3f085209f246dc14f029a177246cc763043622bc50048d78bb616a246ac2f10595234e7738ecd1da12346559862110ea19e2467cedd114a3b7a1d0cedd1dbe281c50683a0919b09fc1ac83490aa60d7c3358cec919726d435b869e91931494463c5091696142a462c4510d25230e16e82cc91830ecc1da8ac8917f0d6c19d83ac917b2abc0788aed01e922ee292850c8b1f2abc020844f0b1d22d655a82f1116706440f248238b42208a383c25b0cb212dc45a400b86b21c1c45d8ceb117222cc00548bb8612002a45cc1f319ad22de75784871d610d6664f817b194109fe45b827f0c4a0d6245bcab306b2011413f48b59e860c52459c29501a522b635f8687054d200606882f7100122ae033806501e5144e29d8512915319ac66c48a7868a0fa629d84c887c70fa41f180ee914b2844507823a914711242298ac887bf03441ef46c38d8618d40be48a1867a108c368489f98fa04f463d489d8d7e1b0c10d489b80aa00d601a869491332a0c2e0841c8f631a043d840498066012434a48978a7a144a24dc6870935225617b82c2912700e434a443f887e2ad2052c5bd083d0226052808891230b7416348858992134419e80bf044d220e55a87af0eba0b8243bc19305c121b63d7823a9047026c411420199fe0804680485d830e137420f48539a9a20fc6a742b18cd633b430b427d9c8e396c737411184fa0444158484d812e1db2424c359008609fa423ce1f108337cc70447c799fe1f1c680483d90ea0c0a41dcedd14223b7a017c0f3005e03ba24ac097084e12520f9ccff03e6340221cce67087239a241ccec11da120de67f87c11a0120be6a0882d9a4a34b2411c17904d9206e6a688411a9d20360c983471019162673385891cd120460bc84b0901f0bbc17d87c4901b16c426c84cc901708ac116820e900f087410f820e814f) (q (ReplayFast.packedGroup 6 0x2b0419a870515ae0d42383c64508d61c1a57dc2911a712be6530824711492bde2d2809b0e052bc60c988a695df2afc13b8225072d2bb66ac8d250c911f7e2df87de95d72b4456089010aa622e43844ae985362b22573c5b10b7628f237dc6fb061d2b9655f8a6f14152b8e559816f15c314ac0da4a4b89c22e345254add8686105a014c02900b2079a56dc0bf017606f256ccabf124e286a532c17914c92b5e6ff89c91c01191679585c11e5913566a3864483ef135455b41f583ea07dc07d4ad58f26223443042a385460a7c1134ad3844215e2568cd150446345a567c5250a1112be2598b0f095d26ae4c18ed492c3237446f821a8dfb113c4d54625936a2582058c6fd0615011631280451565021e05883d7010d14c61b088c1159214c41d649998d6e237c4cc441d88362be420e4acd85e60b7406885d7059d2b1e046898a958b0bcc06888c2955b113c5564ac39582319c44f8348871f2adc22f805b156e15141b083a286472b04191838e958330e461d80de95730ba47064811957a14744084ab186b60a6446047278bae253a191c32302221c9c633494f8a4a142a244c489068a253a1e4c2d704420b120a2c145079211b2556c3310e61260655e832d055e2c3c259435f886626041af4aa9957a089c1978402950f2abc09b8a8692c7258c1e68aa9044d2aae21380a90da92aa62de835c8be738542f98e16954f02cc2094aa5861e355c6b54aa39c2a289470b4aa18cae08ea54fc3d3041d2a7619288068827104c59f8414952b2abc07b809a952709f427d4419879a228420c8a8f8152089a187c735061d0c2e39a830a86371cd418d47138e6a1c4a154c73505510cd639a83348e031cd438043518e6a0d42545c227079a0cac1ff435f86be089a426c083010206ea2c3c40107fa0cac42645818b02161c51e4a8984420b643884a87955e00ec3a44a858ebe1b8a4b5c93312d529fe237851d0a1929ee20e806b082529e62da85c10bd9076616b81d894ef0f6418243eb957e249c1f54a7582f20b5c403809304d929c655f8a97126615ca535cab3008223c22fcc6ab10d221821eec22907ba02bc2fc4a69957a05dc26e84b094cf193c729482d9ab61914328882c92830b1c280894094cb16841364a638b4a29bc1364a6189da13bc11349f5956a18cc4fa4a5f8a4a14223e5ccff0f96340248ece15123a385a4acc4ef12b1297631987b30d9d296e002823a92172a5c3ed890a92b313b44ac4a59812a03e21f4c3e90a76295e04e84d28ee702ec25940a7812a029a3a7c18103161dcc3a7875f0ff525ce2928ab28fbf06444b94289851e0a245644263956e0eb457382628fbb1f743ef821a94ab2adc2a3805b0745294655782d9130b2abc09a89d888ab11544c24a4b87b215ca524cab505e20fca39acd7905ca35da069c73501a6291c67a40d381a63432523ccff1a0233b458c8cea948b38b471583d88ff71d8c3fd455b8b4a156c2f64a43842e121447d4a4181360b8c1368b1b04d528fe559804305c606f2360caaf089e010432146bd8d7a1b0410d4a3d83e207b45644a3b8cce0a9a51cc2270b4e0264032c5cb00e201940654a3799b218f45598d091a1607cc67586168a0314041634a3585ae201c1624a339576037c207868883b308540ec4a318d562182517c2d90b720b12516c04502f928ae4938aba8b1b09cc579827483ff249c2c641f783ee07fc1e64a299a9a0a7c6a74a2787fe2bcc20049a38b3e097a4aec46513451c461628b0105951c2e55e858d94da1f222bccabf0b1a15e2354c7110e1635346a78d45164e34e20e2c6a9038a1aba49cc2d91257088416747c9957e0c745bd84e68e67176c54b82c48dc305c436c46b58dc21ad21aac3550d690cde1aa8732861f0c3c19b43098612343239ac0d31a1d1ad635a8734869b1ad4763434b86961f241a68dfc90f70d2c6fc42e9869637da172c2e515660ba443d8aae91b329b446c456392ba158a164c2d9100e0b223b7c66d041e11e43b745a38b42168a33cc5250cf1232e55f87db0dad059e0b3892a8c5318a455d489b819e226a3ecc8cb15751d8649c87608ecb1f6433487648ecf0d9c3b3403580a600d231ac36509060c7a272c63509c9289648985f3123a0d7a275cedd1dbe074c2754593890a164a330c7d30cc219fc15342f98a860be432d4a238fae1d343bc868e8c7b189c31e468b8cce10be345842e94432abc09a83bc8b532aec4da86ad0b511d163a28aae943f176c2704a1d915e2582094c12f160204a250dca7309c1285e54184e09423120c242820e94171f6c18e4a0994da2afa503c6b91403221c3f285ee93ff0e744fec51b0a110d4e741835293f718ec2c149f980ae1a524fbc2db05a22b223a8c7510d1d27d63d986c686e32aec4da837093df036c06e820e93cf04b4572812e93cb1b8439949df9bd637ca01ac0cf006927761e583cf1591276e1a487090aa607cc6754069936a16a2032c06500d209c24eccaaf012a0a0247fce6f09f723fc73f84fa92d325a455d49d7940e3b7a2b3ccff0ace3402101ccff04063402038c07100f209c22e5c06d00e609c21d5caaf07562d642e5486d8f6621b24eac88910c11f8e22889b506620fda3f0c7e30fc2086a053c021003e00642d380a693a300dc107414398fa31ec0a148d391a60d5a33bca770ced0f3e70a83cf1c2d) (ReplayFast.packedGroup 6 0x1441d340e381c6132a5ccc4650931286e55f87db14352e5e05d826a972b0a7413540e1939e25840704b9385fe0fca04ec09d017e078a3cfc1930f3e0a1214ec2a1053a089a0c2c185050d2e4615888b9166511b609d846c971f3bb41ab4b85830e25c24ebc9d71db9019604a80648b6716cc5644b8385ca21ac07742b18c7a2ccc1588a4a9537175c0688a9a840f16d41034b7f87360a0254dc2f7127124764938aba92272a6c55d47199bfe2adc39187191c2a385c48e8e0d12260ba44c98b7d9aae0c6a5bcc3cb12f52cbe41985f68eaf0ba4597434f83361d5c1a74b6b86462daa413c68d104d2dd655f8a9715b12b0e5578c5115852dc6711872896df02c4328830a96db0c2c37b865101612dae31e8b328cff19fc5594a2b8bae28ac55f423395660b8c4a8423184f608c41198b4c96d3206c48fc8e712b1243e487891e91e32acc28e817911e11ee641687b9106e2cca5a6c39d14bd1ee66ad87b916992d9e55b8e0107722cea5b2c36f11912d8e54c8abe8d6f1adc3b14a2f900e28ba5b0c2d7100e1c425afc51d02f22d762d084b4969b356c41688e716992d6e3b187c896b302c4415c99300060a8a340c0af0da90c56340882a84b7096c18a4b57936a2c220a4c14918f92c0632886fa8ecb03443b2485390a618122b4c87b1c190f2663e856918f50b2e1e48b0105952c263568b08825f0334097434f8f9e1f0c3fa432186420d3a5a6c20916652bbe56683d11c450e662da8aef073126fe4df8b1a86232d34188476585ba1d925aac1110c2d2cbe7068b119c462b32582c7cf0bf12bfe365896f0f262a12097c0af025d2bb66928d2d0c8e2bb2574cab305c6099c4a84ab19cc239ca550c0b313cd083667f820d1a010c2e69285ff01622bec1854a7595620a5c460497b9a9a353c1528ae892b32cbc67f45879dba256476f4489889e161a103c013001e12220eec97903ba25ec1038aa0933700540068a748e9f065c3f3874e8dc311d410e86e08e270044007899a86971c4c1a542a985520d2a38ac7130e290ce6154871484b7096c19c432184b60c82394caff0e512c0e57f8e4c959b2bfc725430986122c12069c0d316090c6e6b8831a9497342c58145318a622ada2e2c2e50b891ebe3d78ab2845f08bc5664a2d94962afa485c6c5121525764e7895c83ff07fc55f49a9804200744d44669925219a24ddc665145924060678b1091df240455d43dd819a0f720b3c48502cd1c264778ab484db023c13640ad811e02b2045c0a3011519de4dd867686171c241854b538132032a5a8c88716971f3c43046079aae1bea187c607061d2d2635986b704350b2e16b822105952d1e2a98646968b2a1c1e64295852a2c0a51bca3716052c1e7108b06964719446ab4847908e2c8a5a1c33d044d29ee1a28a7a90030c8c4008c4e828f31f40a38c7a95fb037457e476585ee0b3a0a5c6870ec9052663d814902951c06302870096830d3476a4b3f8216089a59ecdeb156e38041dc8b0e93b7385470b891d13b50f7e19183df189d27262dc827a84232c1c4e48210967738244a54aed95da0a446ab4ae1956601045704ad395a62afa0a9c153029d29866b7831a91ef3b745308ede872f16d4107839711ed2cce6848b02966312ec25a44b9897e12e42574b2f8a6e3402595c0ab050d19a633487d29297387c583467f8082252a32ec67f0cb908a630b8552844b0894114820e86df0dbc55d47d38fa622b247cc0d111f12ca62a98d2e964f154c324435f9cce39a421c835e930f37d4704435f930e0d7a592ce1f16472c1c7234b2185461ee60028992848f33fc6808209048e1ee2576cd2f15d9241655982d7120921264248ab2963f00e40da4aed9a7226fc6a08aec963b396c47f4b1b9ad60c3a58cc5531a5e3502045c08b0d2d052e0a58ac894f729ec1ad4b15908e2c1a30cc6190615220e55a888711052be676e8af91dbd1ebe3d787550d05297652e8ab49627392472d84291cdd1d9e02980cf0ecd1af635e821b0c6f18dc0be4b11806e00c2382c05d01f91a5601b86948ceb034416c86748e031c041dc8704961f1bfc38247d18fa21f4c10d4a0b957e29cc5054b0d82e21a6a216c0a9028210b406547a59c2a1e9470b4b0b8fce1a3e3af868e895f12bc55e495799d6255c55a4b09939e1a4a568c2230fca0b5c16248479c022adc6f583b9108d1abe4da86ae92af22dc4ab4ac18c7205f246ac21511a910ce73384331cd1255e2a988a91199199e7338e690872255c2c4449b8cce126a3dcc7b90f8208ea457c16d14851d864578760854735341518d4e948b05b434d4047848e08ea019c033008d28b63e9849a93b7244c11d491f906620c43f989110475196631c8a2c896f196425b4901923e272c2d448cd95a22b044ed435995822b441ac473595a22b044664705948a1c1213fcad115821cd413f460795822b443034729948a1ca227eca4509f90c6656083188e032b0456887008def2b0456886f68bff2b0456885fe916f2b04480461995822b4430c470995822b4445b46ef95822b44384434995820d22088cac10221154e56885528a832b4456085408c8b2b44377400b95a2002c6918d3684b7191412d44b78c8a12da583ca451c692c165688d2096072b4468f4aff948a38da023c0470d291f0e41887c295fb00e4018435182de1a6a19acad1148a)))) (q (q (ReplayFast.packedGroup 6 0x3fe292804101fd17b62d38bbc8abb16942ae85ec981f2adc22f834514a9029623780a4917f22fc113461f8c3e18b6316817c981b300c1e8456d844615b2605c2d9100e0b322b6c56d0ae52d4e0558b5286232afc18885769813064c0c8882095a72afc23b85d715a524ae16b892a979b14f4240850e975f12142834b0d88e62c3207acaaf073603d41134957832216fc07547fb832e062c0bd81790ff62af2459cab50a7a22ca411c40f157d16ce17188228b5b16b42d948cd8646255a39ac735119a2aca5c9caaf1312261258bcabd14d22cb44b64811956600e44904309861233fc069890319b2335c58b8d0087230d841c846ef90220c3a2a0c6ef0a811ea637787a88df71bec55d434f83460d3a1ccc399157d2c265c98ab4915722ac55b496d92da2af228bc3610a2d1dce3558772960b2c2455d457191122c1227acabf09ea15c25c4cabf0bda2e2418e4879812e2eba33bc93f179917261ed85c8824f0bf4093421990f219da056c2190159226e1b6889a888311047334a5794ae2e42158c2b1146d301e04c83fa980b007400c81f89807008c00f81f88ed701043b54c018656108c5134bff927e1eb25fec04301dd2fee2d28a6f0136252224bc497083d00b61d6802d07452fe655e81790a560ad25fbc74f15792fd628d850c8a9b0c74243854c8a930c74243854897332e6455f495792ae08a25f9cb8d0ae52b3e1b7851b0a11268e1b78ace8a47148c4d14bf188de089c2de832f16bd1106734843908812fbe3ed8a6f0bd9168e19885a297db2af404b85bd095d2eee5578ab300822eea5f5caed19ad290619283f88c1705ec520415380a20f020a7cab505ee182a0a6c14f02a605342de438b831a083a095c599088604aa03cc525071501ae03c806b050d2fa60f2802b05092f9e21383fc91c7238c55f4be58122262a5f1c0df0d72163a59bcab70a8e016c59b8a5497c304f438e467f9566149433f4b91972228da5efcabf152e24cc471ca17171a238a5eec763157d2f6e5378654960329b458046bd8d7a2aea5dcc3d9124e289a35eca97177107a635581e90c42184a0f4cabb178a258449e86bc80af083c02b81e897b32aec1b7836116122ada1ffc3d3064a0ffa5ebc5a50b2217b22e3c21505ae171a5eac5270a112f4e232869c94af2ccc3358a3693931234247856d139108a66758ab51566335c33582288993295c2644bd18a5e14e448b4bcf8442164448d413183be0f04098822690a72db442980b0979b1fa4456412d827611640964bcb87e607940158884942b28541134bc9868a0fa2201cabd044e0cb42014bc7955e00f409b80f08f53150458d429985321ea25c2c2270b7a2e125e2cabb12c218a20c2c28b03092f0e2288304978300cc11341c5838a21b24bbcaaf089e00dc32145619312083c02980fc80c301842b045a9924e16a2200c451079a0fec200809912ed2efe55a853d1142182c0f14ba187ba2e820f1cab50eda089c0c381e2977b064417f828697772abc4908bba909b21341e64bbb87361d225dccabb124e19ba07ac09701e912262458488974319b45d04bb78a8a0d8445d4bb582f61d640dd4bb38a7a22ea2e1cabd02f2170a5d8c2e510ce21a43608ab2966f2cdc1d24ba58bae297a2e4c48d0b9125d65d28ab487f725d41fd4b918c4e2ad46768cf5172114ce6968d4710590be617c8532975f109c054813501952eb602e863b05752eae2eb8a1e81c3038455d4b9580821a42591c29904d5165e2cb8b948a830c8c3138cf5166634bc2a08b23061d2ea61a184830fbd2e6e4938aba84033b941ab820096032afc54b8927063920462ff8b008e1b319c44f88b68e0f2af423785bd10210826237853d0a1d08062358707096e244c19041f999fe34041048ab30cd62ad410081f8824f02d4386812697331f942b948e18446238257dc25d048a1c42576caaf01360b8c36046fb860a1a8446e896e861f0c8c3138cf51666185c2a98aed1a4a17fc1878afb0df52d2e2928512840f1b14103407786c201da547c0af0cd928562de833b09a501de03b846f00ee151428d850c92db05dc26e84ac9157117c15d44f3957e29b4279479f8b2e10223b9c88d0bdd13ce3b1831c89e313c427989168ea71dcc25541f78ea6083a072c0e503ed1d4e11289890115039607283a28b5f0bf43cf43b7812a1d4a103c889169501de1038a15157e01dc02d8abb136a1ae4493830517320aea1d8c8890fca28c203bcabd142a01dc1d8848717350ec622f854500b6081c5578345075e0ec41db8abf0fca29b455d892709c2170417b83e9151e25b203bcabd142a081c03b848703fe2aea03bca15157e2aec49386c5155e2af453682070a8a1f9450b84e10f4e0b64160850d068a17041f485af08be01dc1ad83af00b501de45589d900ee10522d7c30706fe16ba50ac5d7090228525d3c4fd0e5528562a285068cef285433b45178a2e0ed430d4a7587620edc53a4ba5947a07925d1c76d03d12e8644d820e8cf7219c3ac867a840f2aec54b8abf0902081a53ac29d14e9081e55d8a97122615145d0836d040d2e8648985450a0d081e55f820707312e7e19d8226973b236c1134391918217741c84b9b95762afc54b81fe80cb169c032822696b72afc5368b5a946321ac5184a17957e1f9450b4971832225c20fcc1f9044d038e08180e2874f) (q (ReplayFast.packedGroup 6 0x120413b4c078ed6083a5e6c63b139e1e52349c0f9064a26222adcabb0d2624cc55f85d70ab52e1e2eb8af68ab724cc55f84810ab51a4e55d89cb05620c8c62786db0df2235c57b8ab30646313c37c86db1576272c46b8b650d252bde1588323189e240c43580d1112a2b8e55a8ceb0cd62212570c53314c121564168d450cea34e2427ca2b0cdd152642a884f157e29cc2a48927157517a62e08418838b07142f44a658f562d3c5db4a558a5e14e456446bf94da05bc55e4273939e1afa05ccab302e602e41394a33879a301c11348cd919a192238dc565082506ee0dd8ab2892f2ad424b89ee897f0d8429d84bf0582141a1accc67155e227c1ac47178e2e1c6c56b8e0c945b0c8c30b49d38d1a274c38e49fb8a4a2f324c0c5250a19256e292850c926f0e6c271833d0ae904ce09a80a90265104611f8245036907360e68410910b33d4599479f82220c8c63387998d5a314237ec8870f311b3e1b386fc8acb17041ec856514591abe5f4888503c9128e5578be101e50bd63578aae85d72abc2f084a285130bac17a8ac882c7058c144879e8427084c3db8ab28d8f14fc29d89fb156d196636788130d8d15e64c085a68ad735146ad454b828e2c82289cabb152e263a27ac36f0a95130655a82c1097e14f418644bf81ba036c50842bd897e130414241d583aa2afc24082bd058213d40eac1d501a22aba155ca6d15ed07560ea8ab715762a5c49b80df14022acc06d80dd0582284428941d595762a5c49b80df14022acc44387e50af20b04155852516ca18d42b5868913de075412187931466218432c895b0369269e3c683b0808f1f2c023499587aa16441fd494f956607bc01f85ea8f3b03542dc839d064a1e7249bcab50c6a0b0421289ee8af315e406e80db1421245e33286768e4f0d8439347ab8a8a0d844a7414588b20512034cabb124e01a22d4c5a9157513462da84d089ef13dc55f457985820af42bc8abf09ee0f522bcc57905821eac2848525156603445578ab501be2aec54b8a008f571eac55b8579156a037c1b789170bc618e406d8abb0ad62a5c4ca8612922f0b0418647ab858214ec18644f5957e16d427a4579858214f418641bb807e07bc34840b9817202f40dd455b926624dc3d54341956e0d0452a44c7956a125e02d8ab5031a151c14243a7956e0d6c2a383a7117d0eee34e8b870d3d0d4655f8a9712661e22025c17900950c5e2e0855a82df2acc0bc8ae080f70f341fd402788de0b0415e8abb004e2a5c2bc402781b60b044ff82ab01be0af4160891706de03444d380270b162afc3ed816f14ca2abc434824302d60d4403d8317031a218455a877f0eea28cc571804b061a11941ba83cd098a131c1dd841486a30d445598a01092e2ad21ddc0a912c505be2c58abf157624cc54181fa804f299415e82c1122e034455780db07760cc401380df157e0c344ff842506ca2ad40b78a0115650eee1ea83ba82df305c0b78b3094cb2ce448b46598f2619624d3c91701b60e7415580df057a0b0448b80d1155e15e40b886e1156a280459c8ab30096269a4fdc9fb1569125e36c82090a7a063424b490d80ba18ec38443bb8b160eea0b5c16b1219225e28d8896934f14ac1988a650b4205e404c85bd0969245e16089fc91f705c447d44e98902144a271c9a709c613a448b4be7812e2f9a244c4890d212fee3df868e85bf0bdc06882df059d2f8e5558226979f175c5e649258b4a29bc492870297970d845a28ab696ef24fc49e878c968b0dbc31442019daa1cfc10043638a360d8a33ecb770cf92c7e1918767189d02ae55a81910a7a02ac5e54557890e155a584cabd064e170a572cab3007220443298690950f2acc292847902f22c7a538cab500a62c22291c4530a450eee2da83ba8ed71dac55942cb8bae0b2a19dc02100462adc1b0835b067614ec13144f78b6a13da4eac3671125070e41481c31041251e0c6841e8f4f19b43d34555928e2ada1efc0d30612240c3138ceb07be335a220c66d0a0d011e3e3804703f1097e3f289d482bb0b7c12f40038aaa000c22040c38186055c0ae8ac894730bf444382c6865f2af419784db095d15862b08abe942f1d8c57245138a4a0d8428949578e9e086a42fc80717f6083a40ecabb0d722abc16e881c90af22841cd481d955e026c360475181362f3a365c6cd0d961d8c57f893d15c917b61ea831c89e72afc49684f28ac31d8c5378b888147023405186968abb16942c58a16886f11bc29e885d0afe2e141cd81d9809a03f20b2c5c103f503d6231865a80eb2f8c55d4065842a0644178853d15761b1435c8aaf00ea019455e8165014a2ea404380d9826a1582032c2f101b22aec35c8aaf00ea1b3436582ad00ca306455f885701be216c42f876301ea1b2c55f86cd0ec629bc57283bf0e3e20743a840f58b8e03d455f85c103b202cc2df833d0bd907665a28a830da103d6538855d147216fc45040d981be0762032c065157a11bc178853d15761ae4557807512ae019455e81910a7a029455d86b9155e037c00f844f01e901d60f7804d026e00ec21b807480cb306455f83d90a7a215c06f885f18360ab455d86cb0d9a1ae43b18aaf15ca0c742e385a517f62a1c03289570a0a036401a83d7041d306e06f81d89833037c2eb81d8982f083c23c8350982b2afc49384f2982704b45644c1186de) (ReplayFast.packedGroup 6 0x1c5212fcd251a621aa438a853305620444191879f18ce314403e825f01a6349469883a90a65097e55f8a970fca097c571877305ee0d842b1425f957e2a5c12f87e505b22acc14a877f0efa05bc20783610a4a2af421a85570f92197c227809b0c061c0c192885e87bb34e4328856a812f04d404b80f887532a6c55a8ceb15c633d455987b9045e34e46a2422981ca2afc54b82831566219c3e7889f0192240c0698ab707ba081c633811105621bfc699871509aa0f846978d3904521cd4179819118a208341d486b90bdd0f7655b836101ca1dd46078ab4850703943e78ab70d860f742928361157e2a5c25f88c90a760afc2868a110f1202bc14143dd956e1b0c1b08ba507ba16da072c0c91206034c6b183390d6e23e2064cab706c2336455b80c90c4e034c00580e50e4e2adc66b874d19b22adc0728cd700ea12fc064862701a61b0c3d58bb712261be45c88a010dcd1d365328abe8e4f2ad45718d330d521c5429984d51a4a34bc3938abb152e242c50383588e4f2afc66b85d709d11bfe0058d330d511be60058d330d521c541f08a11010e34e2373c58f19ad0f866998d4510590396064862701a6002c66b8cd9156e1b0c6b183390d6e1aa46998ae3042a0b7417882cd01aa28445db40c999ae0b740208ab701a214940648ab715761b9c55f879f01a20c8c6288cd901ca2a5c50040e5956a0bdc2b140c987c20c2467582f700b6151422f80c9133e03941ad876d174602040df4563956e2ad402d845f0192158a373ccd70a761c9a36dc39b01f10f866b1833901a21adc17983e08d87015438946b79a72002c38786a90ca23494698448f891e2aca2c1c53f0a7a160a349ca55083d17fe2ff8b6e8a8711944f3406d80da279a231c26b053e20a2004c54308c60022341c5430011182e3058ab2800f21cc003467d890e12040ff464b81a22252316c487061918763ba83f28bf33b7476f8a0f09da33fc6808c05008e2be455987c10b9f07cc55a421196ce08444a545cd851a109c5a945c9952e2a6446a45c384361d345fd457d8b22175c240857c8b47252c5838ad70dfd156e0588555980a1f2c59044f9889e168a26fc77d0bf1134655f893b11c5126e3f4849a892f2ad417b84970585123e33e8682891b034c18489030c4e33ac4008cd688b72abc04d844f05b223a221ac5571601084e24085d70425078e011801f003614f40f143f18c3a18b21edc7eb111a28c2109c22104250e8e50888a687332a0c2308572867f29745b989f485cb0c842ed825a857731f463d8143138a2a8a11cc6b30d6d084e1ea84d0841b2ad402d897c84032afc4918a1a83ef380455b83b90e4507464c18200806b0e5c1b78035153a251201dc137007603e20daca83104d04ce09a8a5880ff223c5e6407d85620c8c6278abb03ee2afc03e8ab708be01fc54c8a9715ee0344559827b1122226c09082bb06d6201a03fc07f052a2acc2ad82b100fa2adc22f81f715760c8c62786db0df2240c44d81d1156e151402d845f157e2aec1918c4f0dea1b6c37c813310960d141d1836f0c96157c361893d0436180c0da4133956e117c1918c4f01a2016c2a281331566226c1728807080d07466758cf5166633fc6808c03041a084c0e8833b0646313c60181f90736025406885c5089d0746068833b03f20e6c054834503a20484455864b07b22aaa0e8cabf1122174404a88911186302c2ea8223086a032c20d84150472031c2b285c2836b090c3364133956e0cfc22d407f856201f455b8323189e240c172886b01a201fc3358b3319ea33ac203821d043e19b4607407f85620c8c62780d100fa2adc22f8ab505ee016c06482b1156e2ad402d8323189e21ac06882e512fa1554203807f043e19b2064c323189e04ca03ec1f7157e2aec1588323189e1b6c37c8903139e0e5c46f807d15ee2a64182844f00d20f6420785a304862af4301874f156a33b458f8cf5041e2ccc3008c0518060f3203ecabb05620c8c62786f903ee2afc1cb836f139e1b6c48182e515660a54020807d0646313c0208abb0df20e5c46f836f139e1b6c1728525019218ec55d89cf07b503264ac813507320c14227806907b2103c1c48be704860fc4349407d8a4a2ccc67a8ceb036a1a4449081d11176142c03e8a99060a113c03483d90712194c5f383f1019204d44c480f887332a6446443979576137c58241f78ab60ac44818b87052a13e46758cf516660e5c5598399091e2aec55b89cf0c762acc1918c4f0df20dbc58283d9091a256459c83670ed607da247c5d7156614942408508891b0c8c62786db07b7223c3ca4399956e004400b848d07b60dbc1cc43db8a4a175c2468508872f2acc55d8323189e1b6c373845f11360d841ed863b139e173400a8017111e1c7405a839687b7340467f8213156614ec1068c03180a123c22f83db091a0cfc2e485070746173c2e9811b11d6106a247c323189e20842478ba09043175c28345d988361b4405a85c11041173655985cd0646313c2478ba08b9b175c2e644f9980e1764603848d002e00441918c4f15660b941cc836f1346256c0e884f91729176655b845f00b60cfc2a2845b86d60e8a1ccc323189e1be4582845b149e17641cc4c078646313c1ee86f9180e29945594c07956e305c559852515660c8c627836f006a301a60bcb0508b60f6452785d90b6a))) (q (ReplayFast.packedGroup 6 0x22e40884647964e22e41f046458cfe02dc4a8463d956e19b4607438f956e0d141c7420d956a0bdc106457d88be0d14209422587aa16d4112857c8bcb0d1422f85e48c4f19ec559461d834e042c23645e5956e19b42f2820e8c2f28b4593430180b60c022fbc90f0f8517660fa81e50782061c02683cc8b9f1acc51d44b19a722c9a256c4b1165a12b22e4cd4116f904460888b331496291c5aa45c389d233d45258ae319b22d522dbcab319ae19ac5b5457187be2ca466c866b0b9e335a032c64500c901f621a847b0d520f7403e431989d20c622b6ce251599158e7128b028aa7389439445419c462c0a291c87b0e2d13ce43d8e0e85d30ba438b44df85d2383a18dcd590635126e6ac8b1a893335146ae4309861234c2246c3091a65002e184800a81a7034c698447b81a634ca21ac0d30015107639a864687c31cd432443df8e6a34ba191c3230c790f6e19186268223044431e4163883a17620afc15f02c50eee45f8ab687531b2c55f4399952e19f21acc7d709bd0cfe1cc8abe839f1f442e141cd839e073217cc46f112d0b9e0c087fa859f004c58642b18a821bba154ca97140d0a563ba887f10c62182147c913109d0a0e19f8ab482d711ec0b5427384e62aea13ccb01157d09be5f78abe842f085c47d40f585f603d212fc19509e508d61738522845f0f5c5f2422981ba0d9c01941e9925e126a0f1c1e31569071e1dd8aba8383121c2b640e5956e07544e78aba8193121c3dd407f9bd600d2032c6a900c901f653082a880cb2b841544035806a336448180d315660104064807f06721c546b182dd00fa00d403f83390e2a0324559823304ca1494020841100ca0b740728a370222319c06882cf021a113c07c40e580ca336448180d31a66215203ecd251a6214cc14a8a37110e04441918c6718a201f429285eb04660ea44908abf0fca07040728d391a8a356c3dc8d4d19ea08d43b28cea838314940888c670646314435580d105ba0104489886115761dfc3be844f081e04cc5a2865281cb034416e8671045608b41ce88c880cb358c55d8ab305ba05bc55e891319b2240c06985d7157e03946b1823304a60ae415f80b30b7e0a1c0e08d63057e0ae455982dd02de2af455d85d7157e02cc11982530f9e16fc1438a6f04ca0104292892104de2ba42f58cd91206034c03281c7146e33ac12f86170aa630140f4880917622bb443c85f712b107a62eb8d6316ea2eac1ec807a8383064455a40e59a720f8414a8a370d96044411480e518ce1dfc3be89cf0c2501fe01a8cd91206034c0058ab301921bfc35b86a9052a28dc6988d2501a20bcc10a88c300cb0444633888f0646314435587cf0cea244c11484df0efe175c55d8abf139e0394309403580ca032455d803500fe12341ef8b62806b034c313832318a20444633830919d633b401a81c115362afa01ac0d30c4e04446338abb139e0c24676832318a2266435680d119d6240c66b82dd07be101c55f85a9006a1bc433b8613155a2fda0e0c7730eea2aec4e783db0fda07a2072c32318a2044448b8c6680ff034c313832318a20444633830919d6126454d8abe80cb0324005807f1a4a032411783390e2a358c0728d25045e0ce46b1871505b2032414182f115762a6c55f85c906b20344032846501662a8409685bf0382095c2b141c1827202cc16c821505e22aec55f80d1086a19d42e885c9030a0e6c2b1828f04f2096417c856b1416121c07540659a4a0b6411783391ac60854064871505060bc454d8abf01a210d4032825f10ce07041788a9b15760b6455f85c906b219d444f8c670f9e216c3bc877b0eea113c309840f19da2bac628884f0f5a207c04d8925143d070633a85d10baa034455d82d915362afc2e482150f9e070455f8a6f14e62ab455e41c18f92138424385c1102e02cc4b88861177a138c35c82570501039669c81c107c101fe69886a906721c542998d6305622aec6b185d701ca34e46a28d5b1a9e15c463388890d8a0ea454d89030c4e2ad466b83230eea314403f85ef09021fe4363830c85632aec55f8a970b6e2afc63380d10932314419182b10dcd16de088862714ae2e445038c510632227a24ccabb139e1b1454b83b10ef21dec309840f0cee1bc424c45718bae044431382b115c627ec66b44e98222189a114c1110646319c2b88c508383070455d8a9b157e2a5c11485b683832ad457187751206189c66b81110646319c628857100fe2afc4858aba80ff244c55a877518ce1aac068863b110e13a449c8481119204841868abb06de257429f807f038116de43382b11722335c3ba807516a115ae227832b0e05158e0598215177910d65cd83d9089e026c0598c010b7e061402f828d10f10d6655f8abb10ce0b6444486c5139e081c0ea844f0ef21dec309840f0d0e026c4dd84a300ba1872141c35915762ad4032890b152e34cc503828286b32afc2eb867484bf34cc12f428386b2097e69784d4845f349406486ff0d6e23e40328abf01cb2a6c1178ae319ae240a032c7cf10ce019454b8aba80cb2aec072822905622e4466b80650df908a655d87cf10ce0444191879f18ce314444482d5139e1de43bd840f1376184a072c867156a2b8c3ba8b510f3e189a064cabb156e039425f80c91206034c00586c304be032448180d305062acc11485d715362b8c37f8d3310aa) (q (ReplayFast.packedGroup 6 0x1820a6c4950e8a1e140a685ae80c32af455481651429014600e805117d2124c03083a488cb13ec3e68a9710ce01b410387790ef6103c557837389f61f344dd89a70a8a25a455b41fb956e303c2638a8f060101b655e8373157a009c3e6886709f62a5c3ed86fd05ee00a429e85130baa174428d83310c6a0e3c03681fb06de1432036c53d060a114403684650c810dce28d820883f713ec3ed8a970f9a0f6455e83310a7a217401388670dfa0bdc01483cd177211445e9841915562cd44b183730a1901b655e853d10ba01b40fd85c10afe10645c283d70152019c4f38053028204fc3d0820e80db01b4308465b8b76196a3a3c6b90fb624fc49e840f0f460026004874680db01b438147478ef6265a2a2cabd0a8a1d1a3e6cab317f11eb655d8a970d3e157c49e87928eb702bc180451395762af429e851306de146c2864513861a0ae415684fb0fb61d6c54b8ad90b8201dc55b86bd157a14f442e857f0a26249c0138629086e0e6c04c82808a272abc35c851b0a260dbc286475b8eb62a6a3d0c7c50b5d1d6e55e84fb0bae2b3c55786b90a2513ee5698abc84fb13ec2ca827c8e7b22843c380ea8e6b17042da8b748e2f21e411346e394f21b4605784128d8f116423643f380ba18ec1f946c393ae1c9c2b7468384361e344cb42d38f8e1f2c16946279ca6189a324c94b1525189e3ad8e5f0a83150436185628bdb31f439e8c7a8bd3275c3938aca8093012403d41e7809a079a2e9c123083116be23a89468b5b0f642f64029809a00a407e414b925e052a2cacdf51c1208422c0cdeb1c2a2c3a0e8c60703a115ee600822683a337fc7298719157213f46f98b3b03a112265598041091115de4a5854915f115b66a7883f1a99066e01180210be506660cc819b0dfd068e0d081a30dfd152600c801b0be513d66f581ac89a32afc3ed84d10ac112a612a8a050e690b4e52d81f884931c5c27d423f849208fc169431590660c52238c635041d11360c9841e88432acc66b87c70d8d10165a387f887df168c723432f99ea1922189c595095101b6054806c851f252c2b141d58e4613f20d6cdf3011504c65948b46824f16d4238857a8193244412a400980122aea045c4f30ad900260048abf0116175c27a40099112075404581ad06de002455987a105fa017429e8c0f03ce16bc47a887d111621442608127081e1b8c1f78abd02620afc06441278a7a1ae454b836f15661e243dd850d11ae149c28d8127157a1f3431341d58116175c27a4127937226c4189408b911207540048ab30f42017409387a105fa017428d846f0a7a1434301808a824f2af455f8a970d7229bc17e84c10c6a14f438481e701fa0a142d781df00b22f7c288828f07b21e1c0f5823d024e1eb43e8428f957e0a3c207823d0c06083a147c1eb0bd213820f6c8050fe904c628d846f0a7a1c24286836701161e1405780a3065e04c20f5c465136d07562eb81c789021082004c009038e0dbc03b8ab711ea01dc55b82fd051e07544958548838f002435c81c7157e2a5c4c741c78bae27ea045c7090739002600483d5157e2a5c3d082fd00ba0f5455f83d907ae1e24384839d17650026045844d088e20840f681f1038e244c54b8abf0b5a00220e3c1c7157e175c35c808b08a22084223844d038e101455f84811345002655f81eb03de0bf42bb80090b0115de03d82490aed10160f681f1157e16b40f581ef05fa1a7423286830ba62d3c2c0807b04921012341c1ed03e22afc2d681eb03de1a0c2c0807b049215da0e3c08b1042122c22886b90f420bf402e81c706de14f41c78285060a22ec49982bd0da1071e045844d088e208422886b9038e2f4c41346d189861b42413c1eb03de2b9c20c482180ba0bf43d081e684df2afc13784e1127e1d8a3b6cab7068a117c59b41bb83762132045c05d0f420bf43508a2700ba1e8417e81e706561db4192870913de2754107808a8d432ad424581e6824f221c09380531569029e22886a080d701ac053481787c202c46f58b0f181a0cd2404c92d14da2872400cabd0b7a187222bcceb156a170c45b84568ff734e43ea882e8007000c76047f985222a920e8cecd0a82397c214872d1ce627941a981d08fdb349433a439386620e4a3f5c64f1ca6396a3ebca6915511f4650b8abe8f9f14f405245e5956e14ec2f247c3828607e23e0c36f08ca1a223dcc36f08a21a7a3d5c3dd1a4a14ca26fcdf309bd1e7e3ba88828f2b28b459380b11bfe2adc58782bb066918ae6fa862a8f0f06343c2c3d7153d1dce243853d06191d960608b968cbf151c32f474d87c22c9c0a1895881b71e1c55f408b81b6087c0454735940608ea394cab30a4a1e12393cedd141a3b7a38bce5316251bfe4ed83b9156d1be65b886c30aa51bbe1348ae319b11b9e1a285bf08be2a9a239cabd041e11cc0b882b48d9719ac363cb55164d170e67585c28adb2c442b686c395ae382235bce17077223b455b467d92a638fa025cab305ae012a33dc46f0a760d845fa4457965222a41ef43b3956e0ecc22b83ac805722d40158a488af31df454243d3851a16f42bc4329957a16841e9832912ca25b41e641d9826e076230ecabd08de12ba191c1130c3909a61918b331496291c516426184c209a40774675968e2a9424d8671852212c2001c4fb000639ba32fcab500b60bdc0ef46499666) (ReplayFast.packedGroup 6 0xcf44b1449d8f4a211437f449585ee131a249c7c5095d031639580c486af0d5c47f88391dcd10d61608434852722f44ec894283eb27742f982931655054e0fa81530799122e06884068913280c12a447594a629344f189e1113a1a2220dc41b04d111ae59387c30c8d055647b815509d511961af87ee882f277c2a0415193be1be2093c47f1d75000e7668ee51dce3b7476f883b1da213bc00140c593ca105a051c0a3157a049c004851b15762f3c55f8a970189049e0518abd08de049c0a880a3157a146c29e8abb0012272c36289330c8105460518abd08de146c0518abd06622aec004812712662a5c2ae844f02a22fb4381415185ee028c55e802702a10f4e21483378e5a2ac419b83d287530b041d444358726096a20ec72d15620e9220dc8b91109049e55f83d501462af455f858b0bae049a0a6c11111720532093c12715790e563a08394882f1fbc1e943599d820d621efcdeb05d10f4e39b8353058226ac1d4c25b1dca0e4a1d2c9e506a61cdc4d5839585823b94190839386ae09ba1a6c34d0e7d0e3e1a68ed686e7260c39f435993063b5a18cce611ce90b7e72f872e85ab10d438742cf886a1aa2005c00b0d510b0678b852c855b3c5c235426f9e2e12da12fc0a1054d085e54b8abe82c30f4c55e415f82c2057a103c5390cb5049e0938abe84031acc5ff41fb8cbe2ad20f6c88d06b107662e882de83a3003c16740d98ba203620e6c79f156906ee49485ce832f12b455e418b82b210720b2c475042d05760c4825e82b309a41ef40898112083a0a8c137009a03f20a7c6b10d05053618c8b32829713f439641258a560e4a074c1991295031655f8a83040102ae4eb872712be13aa051cabb00122f7c2eb81c680db18c439089d280c334e432885c880130184004806d11122aec4338481157e1f6c54b82d516ee1e22036cabb156601b416e800909022afc3ed8487152e0fac3c483d90a4a2ba42444075889e2a2a036caaf10d22acc03a8061001214f417b8abb09022afc3ed846f157a29bc2438a9714f21e241ec893f127a2b540a78bbf03c6183c05485d3082e130c142406180c200243b38603142101865578abb01460024242848313de0bdc0368481157e1f6c2378abd14de121c54b83bf0d721e2449f893d00c21e8c4098a22814700245598485090627bc19486031421027e19886ce80e72adc3528b8107290026004853d061901be1f0860680a302ec20f40098bae0ae415f8abf1576027c2df800900a2242c3ef80ab0a7a064419e82870056169a028c2ad129e027c2df82bf05721f7c0c8833d0166169c143400980de027c05980510bae176c2df8abb058217442ea82bf05720594004897111662abc5de8159024a0314609406f855a253c559809f016616fc16085d10baa0afc15c87df12e214f40c88bbd067a0564060822700e601bc550828108b207344ba409f80a2175c55f8a6f0fb62aec16085d505720ab42ed853d0146219c0b2814d040e1dec3bc826f081e17045e587d10a1a09040a586771376028404f8aaf0c6a0a040748037070a083c381818d083e1abc0a888da829b014405182c10ba2175415f82ad00122abc3b386350136113c11780f3041e138c0c689bc8013175c55f8a6f0fb62aec2ed86b9001206040c5819702b9002655d86b90582175c55f85db02ca0ae40fd875910ce29bc3ed80611756232c0048bff0cca07b2004c7a30436258400440a3956614942eb8abf00a21f6c55d82ad0bb6028c39a8565029a2ba4244414d80a20ab415f82c11576175c55f87db14de053444480a30bb61594559853d0b8222ec5db8ab7139e09bc03a836f0d3a11440dd87350b82253c0c3818d18120e7405a8697011a15ea0ddc17f14f2278459a82b9155e21a456a828503ca122c08d81230835028e0a685d7157e18d4559852500ea0ab44a7853d0fb62aec16082bf0572176c1c78329139e1cf45dd80a310d219041ec893f127a2b54142860d0ba505361608ab306520afc1568635029a08bc4a8816d041d053602882ad057e17542e882c11576175c55f81d9156614f42ed85c1117606ec5db8eed0fb61cd471f8a6f04de15942d88cd91206319c088847b07ba01d44a786511a7237ac73d8f170572053475d8aaf189e21a40e8877f16a1074648184350e1e1c5408881f319da07944ba8a2d03e20f2c22c8b2902922aac6a086f711ee2df40e841bb8b622cd431a8ab3065214944a784bd0376028c195835d07860dd451e85ea83b30b0455983290a4a0ab429e82bf05721cf45dd81cd0c6a2acc3c581d8839b21a429280750bae2afc028853d14de1f6c55d82c1055a176c5a8857911761dfc1b7826f081e07ac3e881cd17fe19945da81ec8147061c0c68787044e028c107432980a627520ecc785041e2b1c5df416590ce2afc3ed83a90df9057628887a3102609ba0a6c14d0a3608220a6c51b00a20afc29e814d0a1a0e74301414d8b5e127436c40d98a32166c229815c80c324fc54b89610e8d014655d851300a21b1435c80610a362af2030cabd04122abc55e802705ee076415f822f0dc20182036cab70eb618f2030c3290b4203643eb405189f62a5c55e853d10ba1f3443385130fb6009c37e806d040e1de43bd840f08ca014428d8abc80a30824286864106e60ab415c85d50ba21ee43e089cf156e0d141b6814d00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x103c4db8629139a319c7668357048e2c4406289d70bf21c9c15d40b980da2abc55d8ab505521ae454b87e5110e2acc55b8213009601bc75d8eed137238fc29286350c0637ac62783db1a4a034c2a28533059e1c546968d410e3213f416b886110ca1b943798c7d158202e40cf840e8173349462785451a5a350473d811d00da2f7c5578ab5055233645598a971c7e2adc1ed80d30a6626dc31486c318ce3b341f080c5063602e427a41d38cee1a1c36e871c8293074c0a442cb95661f9449f840f0f26067a15dc3c90561091e66c8ab319d62ad40cd81a30576091c15840fb96fa239c16540b98c0e206c15a406f956603ec15f80b880972abc08e806d157639ec62783db1a4a034c2a28533059e2ad455b82a91566149431a86031bd61c541098bdf0fca221c54b86b905ae29dc3d683050d3a0e5c5e9804b10c2319c5558ebb10ca21bc3618eed033e2ad46928c4f07b6034c2a28533155e01b41548ab319d633645168d2d1a820b2c08e8bdf152e1ae455b840f07e23b3403784c2833f090c3af82e71092083a037cd25189e15146968d41155e10f40cf81a1103601ba21ecd250a8a34b46a08ceb145a2ad44ac874d087901be302806e887b0ac42a5860685972df418d881b12b22c9a15acd2519d62ad4303891f056102e616b85a10a3a02e4297406d80da084c55f40fb8b42266c0e8406d80da18d40a28ecd01f5012e29282d70b420cc4543804b16be1e0c26d8a32828b0b5c2e740fb9dda10f408e8abb155e349462785451a5a0f6c06985331ac62984032806d088a39ec2ea85d1059610a454c8d391a82051473d811d156e38fc62783db1a4a034c2a280650a6629841ef84fd1bfe15b440d88e714520f442c380fb1d7603145888deb157105165528deb1ca638fc27a87ef07be13f43958519028a3aec723847f0569049e1a983550a72049c29541458a4a0b5c6ff85191be63aec70485a1066205e4237894b16be1e0c1e585f30f8a026459140fb9a9a353c14d8a2911ce0cc42378bf116be135c3e280fb088e0512308c769041d173e10a82f3115e27bc166452f85ae05e402589c317e1111620e8ab6887b057c036441d82be2a6416582ed11be237421e415f91920d9c1b28b6080db38fc62783db1a4a034c2a285331ac629846968ceb19ae28b455a8ab30cd619d427a842900da394c3f7806507be13f43968e7b06a60d5408e8abb1dda084c2228a990ba2175420e88ff1cb6391c1c98d390b9e16fc17982150c0618d46ff851b08de05941ce89ef0a1a0b3429782d101f6057c4a58e091bd637ca2e7cebb1d9a39ec6f58518888b180c2148e7b1dda358c692863503a23aec29588ff1cb6391c2e7839282bf0f2c4ee87c502bd10761a983550a563aec23f8ecd0a710e4e6ff8c4f145a2c9c2228e091bd637ca036cab5156e047455d8ab3155e2664109806d153210f446e82ec80db18d42e78ab5023a2aec559860303a23aec6ff8d25189e15146968d6319d6335c516866b0cea37ac6f98e09042638fc1ed80d300ca14cc53083df09fa13d4214872d1cf63bb459384451c8e2ac41c98743083a2adc55a8ab30cd6335c6ff8ceb189e2abc76e8edf107613bc50783d10c0a2c3c2ff80b118ce01b44c9441d9d9a10722e7cd39042a0bcc05985bf049b1c4416189ef1486063c126828683a31684198851b08de27fc287821d02e22cc40e84393842610a47768ecd072511162ca894b016206640d18992887b2a64499833f08c22e34288439386a60d5447f8b410a721d0423f82c11d760b94001839280db1ab4447806c8753399c734843d088a29521a6c34d0751157675d84059dbe0312144c55d05121014454818a8b9337ac19a45af9d9a1d02295cec1071e14aa2cdc99912ad14ae76682130e823b441608ee70a55162e30283e089731d3c2c542b59cb623fc29c42898ff2157208ec11d15a62af208ecabd05122ad4557821102390a265598bf91566146c2d08905133611e2108c2a91575047655e85a1023a1e0466b411d856a39ec71f8c4f07b6349406985450a66358c5308d2d156a19ac6758a2d0cea13d45578ab71576266403283df09fa04742ed85d71dda2af475e847f1d9a03120fac6030739047673d85d50ba2176c2eb8abd0a360cc455b82ed06de37ac0fa8dff156e2aec2ed82ed1bd637cc70488dd06de3bb44998e3f09ea39ec2ea85d10bae2af42d08ebd1a4a34e419f8b27090e12cc2868ecd023a0844723847f07a507d610a8dff1be638247768e3f09ea2af42d08ebd08de11fc30e84d709b21d4c2868ecd097212ec1e98e4712960f2c14481f48423252c1088b7901610ad655e851b08de0ad40b8859b073a180a2cdcabd08de146c284458b8a3e086a2bdcd250162152c2ff441d885210722aecd391a822a945b486748a8b0f6c377453986a60d541a68b41058214b6772852b87260b92261ce3f07be130a28cce3f07be13f41ab44ad895a089a289cabf127a1b5a1abc4291ca61cac4f28e3f1bfe2adc27a8df3018a1fbc7048edd1dbe20ec1a984ef13560f443a0894b0582391c1ab82e48a232afc4998a83143d12f655f8a83097913ee3ab80c4898f083c3c28adc898713d427e80c4897b248c27041ef9da2096c773839283cf07bc0f3435784de396c1ab41e785ee079a1aec3c306b903167298429018912de13782e4895b) (q (ReplayFast.packedGroup 6 0x3b346f981ad098638242958edd1dbe20ec0f784ef07a21922046c1e3156a079c20c845905ee2efc054853d01ea183c09185d3022e043c0c683c1065207c4263808d07f6032c0ab80c3147a17441634123956a0bdc0f3860d050a0f34091811b0da9152e55a846f0afe14f417b86af170a06344f780288a730bdc37083a713de091412e82cc8a5b07ec296452f8bb22ad2296c53d068a0d8402d845f14f60eba014c02915690efe55f8a970a250d3655a82f7177d041e1a98355020d08b655f8a6f0ec60efa083c10708d60d32115cab5045608b45388ba9041d018e03184128a57394c21487ee8a531d7c294419b957e066c2b94435957e24cc54185db17e614420f7c353069a0d5423f8ebb03dd0e3e29d850c83db2afc3f286b9152e21a428981ed15aa103c33287d283df3b041c785af05823b340f743e1816616fc5de433f94221eea0d0cd2518ce33b40d08ab483472a0c19f846103372e342704047835a2c443f6819b0346011a001c3e1087a27941a989ab0e82000c21a43958a92066457c434d86a60d545a083950bb60d320acc1591a81146655f83bf0b5a226226cc3d70d01135e34288331049115e6278545155e115c5948c7d18f6050c39c8958896710f41a9449f956a016c17b86a112fd11ae23f8eba887b10a455843e188521cb2185c8e708790be66928cd71a720f84559855b061502e655d89b5124e2f6405c82f888cb0f5c049849f072d110e4f78894884305c410e869a86af0d5c55e851b0dc214f4237850d073a180a1d3cabd08de241a169c5db02bd068616981a11036181c66b8c4f155e10842c542d399ae313c5168d2504d234b46a08ab318ce0c3c60287cb05a62c84010846b0c0d0c3e6278a2d1a4a09a46968d41061d0b4600c801b074d0aee16882ba85430264150844301950a362df821505e206441468b2a888b2af428d880080cf2adc02d8b3700ce2e7a1a4cd2519ae09a46968ab303160d242224447827e032a222caa511ce349433a8aa5087b206c169431b89362c52187cb27061d05466928c67022234b469c8d41189e0f6c0698533155e2df418d815107c1105e6928c67022234b46a08c4f082e2a9424d80050546051c1f0441d9a4a2d1c0cf4417822234b46278aaf1a822a9424d856d0b150c3e6338c4f155e181c0a8830e87e302643f1439381a60b3a1c4c46506a50b9e55e890702e20b9a1abcabd0cf6012a19ac53b14fd03ee63380fa85cf180c3b740fb81f60ad216dc16501610ad66928c4f155e2c3c15a81a3049628a438042cb9bd606b215dc2db11810ad66928b0f033615242f982a305690596675816515690ad60a18334849b319c3738d3901f5091e55e85a10f0108e61dc8b7083a32c4406240fb9a4a313c5168b2701f62aba025c04b157e084a0cec0b3033906960d2865c80df37fc55b8a61157213d45888aa50ada0f42025c04b156e2abc35e806e833f2df4338831a82cb2acc66b866b0c2d058635c8a970bdd047655d8927023a2d5a0a8c5ed0a95041e760838f0b5e0b0419088d304dd01a606f806915762e044c740b98bb62aec4e785a880df18d4109804b156e2ad45578abb124e26d403785bf016605145598999017206742ed83050d662d6a05cc2f3042a18d43018abd0b42146c237833102ca11cc25989ef0452136426b85bd05860b340b080990baa10b44fb406f80962abc55d89b5124e084c55b80b900de176c0a4406f9576012c05c8eed155e2ad455b806f1ca634e44da86031cf610a462783db1a4a034c2a28d6300ca14cc53083df1bfe34b4675815f03a22acc66b8ebb0cd61d3c51686750ad205441c9872b082e27943f783530a5623fc72d8e491bd6041c633811d072d0676179821504990526182823903fd04760f48960820f313c5168d391a4a2c9c6ff8aaf0f2a15b440d86ff161e03ee429819d0af502e669c804b155e2aec4da89270c6a180c73d82130852313c1ed8d2501a615146b180650a6629841ef8dff156e34b46758ab5157a3af42d0851b08fe11bc1988781135211cc2598ab319ae0d9c11485bd0cd628b44fe82a3028619d459385db0ad2054405883050b2a1ab420b8c670e5a17244f28e4915620d4c1b98eed1d9a0b044d5852c80df1a2c20e8ab30e9e166c4b087608097012c55f85d7044216441ea831080db10b4564404b823a2aec0368aaf04262f7c31a86b9152e2ad41548ab305ae149455b8603009634e410a85c7115e0e744f7820f047a08a4449806f156600e42288ae5071218542e6810706560f945f1406f860a24f4165404b955e04740368abb1cf6313c1ed8d2501a6151429982cf156a2adc1548ab30a4a18d43018deb0e2a084c5ef8ceb19b228b435c8a97110e0b5c71f8dff1a5a350438c84fd01f62ae40258b651702237c46e8eed00de17442ea8ebb05960c14766835701721e4c28f814918ce18ec0e941499a4a15146968d4119d633645168ab31c7e2ad4123874d1622181c15a80c5054a052205cc7e5156a221c54b8aaf0d720aa455982d719b2218437286ed18fa02e46928c4f0a8a34b46a08aaf0a3e19dc63383e1056902e60cf896080972abc55a8ab7023a01b455d82a9156637ac6ff8d25189e0f6c06985450a6633ac66c8a2d1a5a350407d8ab91c7e0b3c38a871909fa39ec1098bdf152e012c4dc8eed00de3aec05c877d0efe) (ReplayFast.packedGroup 6 0xd845d786030cc6083c02a815713390116331820f0a4e01544ce80450875014e0148abf00a62abc55d860305520454559405388be0d1431a853b06c2180c04c860303a2050c3018c4f07b6349406983571576014c6b186e71a7238fc0148ecd157e2abc33589990e9e3bb433d840f1d76045466b85b702a2105c032852309fa022c2e080c50342066a062cabb157e103c73d8e3f0f92182446e89b711fa1aec6f589f3035a1012045c6e71a72358c0a18053082e054431a86031cf60d8429d845f068a38fc76684130152022c73d822911ee054a045ca11041e0e8c264818d06b633ac1d7824d009e37d447b808b0189074608a8ab28133179c1d98263005a17944038a1102d20eec1e680a90132104c2dd85b105761c442e88a75088e14c20d0c7e90ec5054e16580c4822b0d8429d811482870d8429d8d630dce117c1a283b91c7e313c1ed814302a62afc3ea8abb06c214ec22f834500522abc537811b1566149457e89810aae1b8c50841538cf62af20a1ce010eda179c016854508f61eac03e8a610e4613f40a18abf0faa2aec1b0853b14de054c24381a11cf60d8429d83b91c7e00a47668aaf10ea1d64776867b1d76143429285271bd610ec55c862316222be406241a192e614320a9c45f068a146453c83cd08260fa40578a1082872af423782e682372afc015ca6f0faa21d4015875900d31994100893f0fea20140cd405388be00a455f8aaf0a760d845d6811b1cf62aec01486e71ac60ee471f8abf189e0f6c55787d50cf62af4537891700d22acc2db802b08f61eac03e8e0114c20754029411b86ae180c046810f1566045657e8a111301043e55d89cf0d5a223c3a78999081e184c0e98304811b0d8429d863508be0d142f3826311560ecc40383b50242045408d8207059a104c2d889f680d30d8429d845f068a149457e850d0aae284453c86d080a72afc3ea851314de19ec75d83610a760ee477680291d9a2abc43a87590e9e2cbc0348e3f157e2abc20784e51bd6264455c805303a101a63e489bb0f121d8c3df850d0c4219e2029caaf1dba3b7c41d88cf141e01a2015cabf0faa144c2cd4029957e2abc55a802b0eda1af455a82f7157e00ac55a800903ce3bb473d81e318ce10a471f8c4f07b633b420d847b1a4a14cc6968357059e394c76684c10c060234023802900a6335c75d8143156a14f45388a11021d050e69c81511a8206841a581df0a4600840a180a909fa0c043958dff098613d42fc852b02a609f409341df9d9a23dc261405b8c6a180c02d4053956a14f404e81df00a6284202dc11700b5079e54b8aba83c72ad40f38abf00562ad400481e31d76180c17b8c4f07b633b420d847b1a4a14cc167876d155e37ac38a8abb139e39ec44486ab0fca34b41ab8ecd07623bb404686350ef61de466b8613081e28b428f86770d0e0c140cd86dd0e3a26c44dc8a8114fa18c41f9890d0ace233c69c820f168e10742618b2704522c8430341e7811a2aca0f1cab50cf6078c55b41538546089c30c828d1a71045e2428152805700ac75d8ab5008f14f428d846f022e1432015cab500562acc046402b80562ad43b68357155e011c29e81490bb601b4241830c808f2ad402385db0c6a01b20a4cabb136a2afc4938148811b18d4301808d090a016a04ecab5030e027420f4153831a0874522405b93de0ca410740479c7e358c62783db156a33b420d847b005634942998a6100ca0d5c02d83df09fa37fc73d876d1a5a3b346f58ab91dda18d4061806d0ba217540f38d631622011c1e583cf145a25ec0a941e7818a3b7476f85f9141e13b43f6882b145a054e66b8aa5028a2692036c4250885016e55a805b08be151c1a282f70c6a0d841038551092e07ec1ad85d102a602a403682bd0829078e55785a115761b8429e851b08de14341b784650739041e7298107074a15dc549415787020eba0a0c53d08de0c3205ccaaf11922aec4da8bd880572ad429e802b0bb60c342418425088501a631182ea80572afc3ea8ab5157e2abc29e876d005601a40918aae80d32af4237851b0172082455d850d0ba21754515806915b20dbc1b283310b8207ac2a580a913ce04fc0a0849280572ad431a8157156a14f40158ebb08de146c08b850c80572ad417b853d1ac6313c1ed8ced083611ec015848703c6298408783dc83c700ac2438ab503c638fc62783db156a33b420d847b059e358c6f5833905d213f4015848705ee14f43b985d50ba214bc0368dff15721db473d8eed01863b340468cd7145a043c4df8b29180617e43e38aef0189078e0468ab282af14e455e412382ba2afc55d83eb124e26d44f18b490609045e37081f4821f2ad42df8191051a1aba046c53d13020d9c31a8603100e1e2c1ce406d8c6a2ad429e834500b6117c1b08495075e136428689ef041e0e044fc402b957e29bc53c85ad021e228455a853d01ea39ec3b68eed189e0f6c676841b08f60b3c6b18deb067200ac55f8a6f0b5a29e473d8635156a1db47768c4f07b633b420d847b059e358c6f5833903e6023424f834d18ce050c45b8b2909aa29840618145137d00ae66b8a2d00da2ad429e822b0056045a036c7ab00da01844df80c280db2ca467f8d01180a300c10181f9146602640fe85990b3e096403641178b4e0f82087c52d1569030e2148e531c7e0ba427e872b1bfe))) (q (ReplayFast.packedGroup 6 0xd8429d84870a1a14942938ab3043223bc0a4837d00ce022c33583b91c02358c62783db008e34941c98deb06721c8c0698cd704d214cc5308ab916e23aec7768e7b0c9e3b3420b8b151be6150419b8e49011a19ec0018aaf157a05241b08c0e811b33ac07d408b95662abc76e8edf0742283c43981c480cf0d8455a820d05ee0b441a08187031a019a036cabf14e61f5425e400380122afc55780030cf6146c2378ab705da0dbc286853d009601f45578abf0012000c33d8ab708de146c176836f0a1a14f455d88df11ba012c3ee8933033615844b382008007000c0368079956e14ec1b083450b7e18d430185e70746063c2f2406d80122afc55d8933157a2abc17688df11ba068c55f4003800601b433d8ab680cf27bc033406d80122afc5418abb12662abc17688df11ba11840cd835700f9000e0048abf15062aec4998aaf157a066c3f387e900b62adc0458aaf157e00245418abb12662af40cd87e70fd2016c55b8d631c7e3aec036833b1dda0ee47008c4f07b6011c69280d31cf6000c5578abf00122a0c55d893303361f9c3f4805b156e0d84111804702be0b5c29285d10baa155c08a84e7012616941388a6314ea06c403c40038b6e1eac3fd806514c21c8c27e8ab7077238040048abf1266011c6928d391d9a313c6f58ab91622000c3b6816480070c6c72383d300063b7476f8743141e2d6459e408b9566180c08a406d955e2afc0048a83157624cc55e819b0fce1fa402d8ab50ed9016e55d896105d9011e55f8a830faa066a022c933157500b60a6854480530d845a5400980122afc5578029157a0d5c33d8ab70d7a01f2014c009005a18d455f8aaf008a002455d802d1dda18d43018c4f07b634940698e7b085200a47298ecd157e2abc37381151a722acc66b85b70cd60aa42998d2d1ac629846a080650062176c0a48e010eda02340fb8ceb02ca319c187824d1bd60c6c15a85691bea189c12482390e5607ba022cab700961af40a485db00d900c61b0853b08be2ebc28589ef041e015401883810aa100b655780091dda2afc73d8abb0c6a10a40148e531d9a313c1ed87d5008e319c0168ab71bfe048c35e85db151a2a446b18045155e002455f802d156e1af43ea82d3024501165598cd70b6e19ac43a875908f637ac181805b00da0b3c19c8831106a127469c83dd19d61c8c5308a2d15722ca45b889bf0e5637cc704894b0c4e049c1248b0f16da17b41e486050bee28643da8a13091100b655f87d5155e00245368abb124e18d4014834508be14ec1b08053156621d43ac8603008a176c5d5811b0f12170401683e9082602a41dd40458a762afc2a68baf0089014e1b085251192155c4844047957e1f5402980471565014e3ac8abf0faa2abc41e88310e9e21d40f48673136a1ab417a83ab0c421c942f08c150ec6073c5468a9110121fcc0ed8a1311b1011e55f8a6d155e149455d8927136a1ab405c8bd911ae24244e78557156d002655f800903ce176c029863500c2011c03e406180da012a023cabf0012176c31a81e700b6011c0048abf0bb6079c30180611d762bec198851b08de168425a830d13fe12ec21040618852394c71f8c4f07b600a42db847b059e2afc00481e71ac637ac19c805307ba29841ef84fd0e562acc3358cd70bb63bb473d86351bfe3b340368ceb145a2ca44df84f51be614ac7048127020e03a4549405b8b7e0672023cabf0012079c169400980a6002402582f7189e0f6c69280d306ae37fc55b8e3f00523b3455f8aaf00b62aec73d8ab30b6e0aa44cc85331ac63bb40238a6100ca3aec1ef84fd00c234e42df80b3042a0a340c285f30116237425c8deb0b0e13ea045c0611a7202cc2df8aaf157e00a40298ab700120d5c559803918ce313c1ed8d2501a616dc55d82a91ac601942998a610e9e26642078eed1cf607ac209833d044e051c1a48deb018501865578abf0052014c55b800906ae2acc01c8c4f07b6349406985b715760aa46b180650a6629847768cd71cf6105c6f580c2807318ec087400980722abc55d8abf1cf600a41548ab31bd6091c55f8029155e1ae44348b510efe1df4207800919d6313c1548cd9145a2acc77683db0a8a11ec16787db00a637fc71f8ecd14de07b43e880db0336319c33282010cc2115c1a7881f100a135403086ff0fea1c541ef8ab913e227a427e8b110ab900e601c807d957a11bc28d83310c6a180c1d385a10c3a11cc0bb826504ba094c1228afb04520374554842d059a1744407403f803e006c0c387ce8073358c0458eed15762afc3ea8513189e0f6c66c826908f62acc292863500a62adc557814502be180c02d87ab00fa17446758a61145a00fc55982d70a4a08a406e8039109220444ea841104ce099412983cd059a01ec08c811f020a159420a80cb168500fe4038099041e284401f8243148a059c5a483cd0286237c09f817f079a39ec55d8053156e00a455f8aaf07b229dc1c68deb139e319c062413f82a2116457a81eb17a611442008bb918022bcc2cc825906f2089c4c080cb027e29520a8c41915561314113850d06f630020a1c3cd155e2aec55f87d50a262d2473d8053156e00a4207821b060a26ec6338deb018b115c4df80c31d7616841f88bf081332acc30182d70c21022e55d8053156e00a408d8aae80a72afc1a2845f00a6176c55d86350a76) (q (ReplayFast.packedGroup 6 0x22740d880e10d121a740218deb07b204944058087073a284416c809b02d209840178400824b01fc0518ab50cd633ac24680c914c20f7c71f8dff1d9a194473d8d3916322a94556811a81e30d941b38b39012102fe07880bf042201fc6b180a3156a01a4559866b19d6335c4818885091a319c5aa80c914c20f7c44f8ab71cf62aec023802b1d9a394c62884290f52069409288f91a7104966ff8903110a12346338b550192298444f8c510f5215a42278b6d02a6261c29583530d6a06840f180c305b2026c32183750b0103c62eb8a88817f0d941b38b390123180c23940698a4a01a41b080bf01aa035c07840599576011c1088a6f06c2113c3ea85fb01e216b42e08091068a03e43698059151502fe0348361040e17442ea85d70bb6149402082dd089e2aec04b8055017e155c02385fb01e21704057857c81e328441c740bf957a0cc4092835b02ea06fc10280bf06262302034c0d100d208c410385d70bb6028c22782dd0082025c1088525157603c455b8ab500562bb2078c6450ca61a42034c231156e01a41b283670a4a010404c8211040e176c02082dd01462ad401c89ad100e230a034c36506ce08441188a6f1bfe2adc10385d70bb603c471f85250082358c03f8e7b1576028c6758ab518ce227c0b3822d1a720f7432887d5008e29842898ecd07be2ab46f5811b154a04a462880990eb2166c43a8068846303c455e8331089e1cc2117c367089e025c1ce809101f204dc3c28a8a845b202c562420781a223241b38365146903c61088abb04322adc116821101a2081c0af82310bb617442ea821101a2081c1168abb124e29cc02082dd089e140c28287d5029201b45d583e301e20e0c2e088a109c60e74117839a846317442ea85db01a2084455d892714e6149402082dd089e1f540a48bab0f121b0407885c10a1a0fd41f684e317a2095c204422f8306107a116cabd08de2fe2115c53f061908664938a730faa014a103c5d71392081a108cabf0902175c1ea85b504ed015602a8712841b2acc66b86ca823f047c766883884130e7432942078bae08c20f6c4cd05c1073e0f6819903d105665aa81308237394c55c84291082036c75d8abd030a0e5408d412f87361c12094cc670b8633ac55a870d02b1018e2438a1114f2018c11740b588be03443ea80a3156a23dc2c38137009e20cc27f812f0252284405a81cf10490806054871b155505660ac88a91631071618a81c50f6107ee466889e83ef176c111885904f5079e0518ab50eba079c06841f58a7618fa0f9c53b088107c6174818483df14ec1a2826283db03ec72981e9023215241c441eb83d237fc42041e99ca60a3c083811906a614aa0f3c83105b225020f1ce5308522c720efc5c319d62ad45598cd70cd62d5458c41db86a604664f2811883ab2af416c853d06c60d9c1b280d1100e101a0e8cabb157e1f540e841d395621fac18c41d18cd22afc4938a6f0bb6242428989e301c1011e55f8933008d06167298ba7035a06120e7c45d038b170457841b184e6086c3df8ac08147034417b80a30ece18d4605408b824609a4633808b18a1019e55f8a8300cd038644e80e0835f05144f28b25096604620d5c47713f904664d583730231046e2148e53051e14ac1a98355164a046a0d2cdff0ad2055a0c2c9e50e6e14ac0878353030a0b9208dce5b11fe068c2ed81a08233046408d84b683432d043a0810f0342096a0d1cb410e82043c19081a184de046408f846b107106160c2826e833b2a942aa8130831f1f840d2821a83170d4c0c2c9ab0231002e184800a82cf048c246413182621fe4258849a82af37fc06d8deb1081054e6ff89870189054631583ee81f7032c53380fa829f246412a414d86c226020a3cab70a6a0ed41d640c59bd60312061cdeb0185051621480ca828704c40cf40298fc200a203ecd2500fa0d2209fc2b10bfe37d413f412787b6106c2a241238b8613a4197411f9dce2e3a08dcee5055904667728b8e822b37d4279410f9dda0b02083cb7105bd03ee2a982de81d313f416f40dd96e21caa06dc5530e55032e2a9872c81932ca426a40c58b46158a061c5a31c9102e64a58e4881272ff4557407d80fa0a22046c475157500262eb800881172d5c55d407d805a15c2022c02d19da22dc2b88045156901e6530806507bd01165a388b90315000e0018212805314a410d4009890200a2001c009157601141ab8bdf0005018611d8a030191012e4b0814e808b2abc55f8003008a08445598009048e2f7c55d4045957e01142ed800300122ad40258abd0a7a11bc28d8abb155e1ae41b4850c80972afc02285db155e000c3ed800914de2e2429e848713c2278c35883691766143455985270eb2012c3bd84d080972344268404595762afc0018a9700122abc35c83690fb60d443dd8a5f156a0aa455940038006176c0458045009614f4186848300c101160468ab30012000c2ed8aaf01162adc0228abb00f201f2022cab502822af43b9804480f3266403c408d8006176c0af4045957e2a0c02280668117000c2ed80318c0618d40184079957e2a0c3ea89350459019e55f87d517b5000e004800300ce2adc557806d02920d5a033c0030cf62af4557814900ce34e403c406780122aec0018aaf136a19ec55e8abf14da248c3e489e1097a1f9c5a4868b16b61f640d581af06e2) (ReplayFast.packedGroup 6 0x18e432c853f14321adc23381e91102021c75d4005808a358c001802b1a4a33ac18481250426052462885450a66298455d89271bd62dec068805905b22f1c59088f91a721ef455284df1506294403282e90146027c76685c100c200142b6824b119e358c0158d2519d60c2462885450a6629840328abb124e37ac17480591cf60b6447c8a51178e34e45518a250f7a2a9426f810303d23aec256400595460012030c125119e01146b180030056349467583090426052462885450a6629840328abb124e0c146f582e9135e2a0453e8ab51366124402c80a316f6027c18e8e7b05b22a0c76685c11c2e018442180d111f229445e38d390f7a2a9426f80050eba1d542ac869913d6229475d81f503d5040e2a287bd154a21043158dff0162014c0b24005919e39ec766823b000a089c5e48dff108207a475d851b0b7a05dc1988b5c80c3286450984a8808b049455d892704262a0453e8b7b04f22a5c4f189e112de0c144d789b300c21af4541800301a22aec4938a97024a084c5bd827913c627844b7805905b2011455d8a97124e04941098b7b04f2278c4f0896f060a2f1433b8954808b2f1c52888f7060a26cc5408a7d135e159c62883991cf6170403b81290ece1dcc75d85d1008a1dd414a849108ce286450981170206010c3d7848f13d2095448889190476050c0c741038a7a03d400182d9117a03bc271808f0fee0e2c4de40459bfe14f4001802b1a4a0f6c0698c67113e00b42998deb006a3b346768045013a1c3438c85f3044e048419e8ab90aea07a4081810b10820e1c0a082b080c32ad40e688870eea0a5424884671432284c35182830c72063c030414391be2b0208bc0030082045c5d98771073905060208cd68253000c068851b08de14f40a0850d05722f2c21b8a50824b000c048409f800629b4048cabd0a3618d404f8090824334945be830b033d03c669284e901a6170c2998ceb156a2acc66b866b16aa050a051c213090e11bc38540878146021a064c2d5059e194469280d2817f2acc2928041036502d604a813501e502ae55982e3008214943b58921041206da051c33d0afe136c0f6408788de02945c2887680ff0bf444382cc80db0b64559867f0c8a2544020816d0a4a0822034cceb041a2ad2031c3210bb6096a02cc3070609011e3898037020a03e2015c06300820b74108802b0fb62aec54b80a3156a149403484bf0cf600241b08abd077e29bc10c85790aae014c023840f0bd6248411e805880d301a40158ab70422018c35e80d10b1d01a60518ab50056221c031852500820b7410887db15762a5c227881d0f3629ac2f5892101a2025c329816d045d018e1098063157a02aa031cabb01462ad4015821115661f6c1df804790ce1f6c54b8aff0df900ae023802b0bae0d842a7402b808e00c40238055113e08443ea86510cf62af475d8ecd0772028c675806919ae240c55a8ab30cd622142468d6300fe39ec55d85db086a1b9c22f83451a720f741008a610056011c1b085db04221f5455d867b157a10d402a845f14de0d140318d63014633ac0348cd712062ad4559866b110a123437383dd14c2080469c86350a2603443288ebb1d9a0ee403f888f038a161c0368ceb12062ad43358885163228b46058c510242245c2cd88aa80db2a942918deb00d900ae63380b503be2a942918deb0cd6137c0f488410c5638045b6802b18a101b621484df1cf607a40c288411c7e0744700404781a2084c32880470c6a028c0348cd71566113c6b1806d18ce021c55e8ebb11f234e40ef8aa5017e39ec2148e53042201fc0518ab50cd633ac4818885091a2d540648a6107be37fc2b4815715763b3444f8ab7089e176c2ea85d1005631445b681530a560d4c08c8edd09c60ef205fc2d901360b1440380370e2603e408282c2810f01a45598087015611bc05f85db13f902fe55d821101462ad4237851b066218d455b844f00560b642d0860308b628845e3820f0b7a05c425a40ab88de146c31a8907012226a4129817704521c5a036c0470c6a028c675806919ae240c55a8ab30cd622142468d63042201fc766806d11f234e41ee8a6107be02ac16c82c5100e0b0c090871281572af43288dff156e240c33588851cf6176c0e880391c7e31445168deb16320236552811a80db2adc051806915662ad4447863b04221f54043851b08de143429f843f0ebe2ab403685db0a1101b655d89cf0cd20fac070896103ae178a033cbd101e5011e0238abd010e019c2eb81aa80cf021c0238abd0a36231c2ed806d155a2af2023c0470bae0b6411082c4808f028c55a8abb156e08440348ab31266019c4f0889f090e011c5488a8d1d9a29bc3ea85111506194416c80871bfe33ac66b89030cd62214246844f1ac601fc73d8855147214040f388c7058e1ccc4fe850717aa298469c84d70a420bbc17d8ebb07be1bfc6f583a91572023443a887118a202ac5168b19154a2104147814502320d4c55880b9161e2db463387f10369023655987590876023411f842f0b35023605086eb0125021e1b38365010e176c16c88070589021e0788211156e0dbc05f8abb139e021c3ea8a6f1576011c046896a810f08446b180a3156a01a4559866b19d6335c4818885017e03c455b803918a228b43a787d506de09cc55d89cf06ca0d9c227808706ca0d9c11240878a26)))) (q (q (ReplayFast.packedGroup 6 0x37c36286ad08b60a0440382cd021900ce001802b1a4a33ac1848533156a00145418aad157a37ac01a863b111e2aec4e78e3f1cf6084c7668b7b008a00cc01c8161072e176c6b186e911f2298438e8d3905d200c440287bd1bfe353c046404580060342019c003000a2ab455e874f0c6a113c31d888f1576273c04d82d908b6024c25188070d0e1ccc1c6893d03610016022800500060b6406884070ece201c31a4005808a358c001802b1a4a00142ed88f91a7200cc0298033000604940228ab50e9e001447c8d39113e176c3358ceb1ac600ac692811d18a215143de8131154a22dc050800314fa2a0455d8125156a1d3c0028a8d1a9e200c40287ff01a2193414885db008a0b645bd89cf0c76047421f8bc714322c8415b820b0f661c7448a889d0cae010c030405398ce057c03481df093500ce0018045000a23e469c85db0066014c043815e80a7000c55d8045000a23e469c889f0bb633ac6b1802b05b234945bd8c6701a2057c38882f900d20b0c10e821f18a202c417782fb073a353c15288c7100a17740dd844b013e03da019c0050bb6000c0158d2519d60c240928ab50e9e01146b18e7b05b2084c7668a8300a6314408e8c6701a2057c2e180f100ca04542918033000600142ed804500ba1c4c0514033818a0d9c02a803700660b0c4638dff05de0bec28d8521130e3aec06e88f709d6112c0994087800600ac0228d63024a2ad43a7800511f234e42ed8d250c7604740438c5101ee0b6a062c003000a176c0228125156a2aec16c80c5000a176c55d8b7b048206ec5088815103210fc29f830c818b166c00088070e21028e06882d90c6a201c162409f800601743898125156a034455d80050bb6011416c859b0002201c16240538006227c0158d2519d60c2455a80451ac60b642a280a30a6601945308523022a014c0028125156a1d3c73d800305b2084c5418ecd18ce04740688a51178e23dc04f800301a20b645e38a51156a18ec4478abb139e176c2e0846f0b7a08ac21f81931032133405283470bc6268404d84a2813f3aec06e8deb0c55014e02988e71452034407b86331642007404d805e80a701146b180030056349467583090a8a14cc530811500ca148c00285db156a19ac04f8abb124e39ec1098a831d9a2dec02980c501f6040c00285db024a2ad43358ceb008a39ec001802b1a4a084c5418e531d9a3b7476f846b107613bc4f283d10cce1fbc1a981a311fe396c05c8d6302be036a081c1cf1d7611bc0158d250b4214ac1a983550346078c06185c919ae266c2d9821d169903de0018a7d15022aec4938125156a0014546856d1a9e200c40287ff01a2353414d864d10360a9414885db013e0b645bd85c1087e14fc50c80f504160e7c2b7824f0bea177407b8ab512f221b411d81dd0c46024c11b873281ef1a9c09e80f70a7e1cec3cb83e7061a0d9c50840f79642264c5e388b10dbe189206ec0c5039d036e66b85c88147000c22740a198ce18ec043c00301a22b7c55d892705b22dec4e7888f023a018444e88c512c222b434380a117c203da030c0d105b2000454a8109021a1c4c16440058006049416c82130292001406f8061178e113a030c003089e027c09280451ac633ac55a866b000600ac69283090426052462885450a66298455d800501be1d3c5bd815d113a319c44f870d026223e469c80650a46233406d81250426052455d800501be000c0158ab50e9e2dec0ae889d14a231446338d25113e011447c8d39119a358c67583090a8a01942998a610cd61c340988523124e028c04f8e7b1506394c76685c10332018411382a3179202c46ff811500a6054c08380871bd62c3a06dc2130292314455d89271cf6000c0158d251506394c7668b7b16420d7c058811500a6031406d80870b92335c2c740878186074c1a983550342078a030c199024a084c0a48c51156a1d3c55d8b7b02ba001444e8c67000600ac692889f008a23e469c88cd1ac633ac184854500ca14cc530866b0e1a04c429189270146027c18e8e7b1506394c766843300c20cf455a8633000617046a68d4f0536200c3ff843f0a7e18b407a84d30ba20c8c22c81a680c302c408a80dd00a60a3c3f7835306aa068447f8e5b01722fac2e44053930e04fc6ff805319ad00160928213029231442a28b7b02ba2aec493809f063a2ad43a7866b19d601146b1800300560b64692805901a223e45e38d390f7a0014030808702622a9424d870d054605946088272810f2aec0928ab50e9e249c1098b7b013e0c740ae800500c206640a4800301a2016401582d9178e294447b804511f234e46b18d2519d60c2462885450a66298403283051bd60ba44d989af014639ec5418ecd0b82137c0438241156a18cc5408a7d0922000c5bd85c113da27ac2de81030a7e045c12082d90b82064c40c84cd0842097c1a189d101dd045e21f8881029e119a081c5bd06c60294269839d067a060c11340879d7607a442081031bfe35346a782a30a7607d41b0845f0aae0a6c07a8521064501863b189610f7e187a002c125042605240018ab50e9e2dec0ae80d11576249c02c802b05b22f1c52888f71a4a31442a2804511f234e43de8d6319d60c242998a6100ca0c146f582e9135e2a0453e89b30922028c04f831d1cf62a0c76685c11642040c55284df000a19743b1838d0f7e) (q (ReplayFast.packedGroup 6 0x19b448e80ab066a2af2004c053156a19ac559800901ee014c55a866b1566011c06380f5157e29b427384870a76053207bc053156a19ac55982d702de2af207acabb008e28ac49383d909ed031e0298ab50cd62acc0048005157d02ae11080f5157d01ee3b181e0808f014c55a866b1566000c04d8c0518060f34063807b00560b5c123804101021e740238a8b012d011e55980810082149455f809b05ae0f641eb878501ea02ac02386ce818f113c001404787ca031c4a485cb008d03d61118005033503c62cc827102b60ff206dcac908aa0f0c36340d588560cb41ae40b792662afa03dc59107aa0ff2029cc05016e300c1e680030136340467f81fd0406113c1ff80d500f6035405b80030136301460183cd132a2ab455e844f07fe014c1ec8abf043a00140cd87e50189014e029876680f701ec095859f01b6087421285930baa0944564842c81b7014c3b340d5816e000c04d8c0518060f344ca8abf155a2af42278d0119fe07f410181f915160cac1ec8703055616642cf80d50baa2b241e180db043a037406240db889e1e1401b838681ab1dcc3e440b780062aec06d8a9b157e0f6416c80d1016e101c11180050336075205bc0db15360f6406a80b7057e2a6c55f8077156e03c4536810281ab037455f40b781b62a6c1ec80f5090e02dc0ff80d701aa11e455e40f58a7a0c3206dc0db01ee03d42eb81c681ef2afc2eb8221062103d607a80f700ee031207bc0f714da03d406d8ab702072af42378c03180a034406286bd14a2040628d840281ef03d449380dd0189030600280c081eb03d41118927000a066c0ea40f58446249c002819b157a070410f821d057e27fa06dc5a501ea088c1108abf124e036a07ac0c501e22afc54d40f19536249c2d280dd8fca036e00284e0818b0b6424540c188c2138205bcabf000a15cc05b88e080a716e43c28052802f272c317868d0e39005600880151422176c00b8015169900360068015145d02f61fe802f00e2040205dc7b70d9102de55f80051731029e729852b08522e9c0ed40a38a6601e204ccabf000a2aec49384e10fd20382042cabf0fca00144938a970335020655985250ed5014604280810b19003e55d800f156a026424380a300a20b5c0b980a30132121c001802b0a76026c13a80c1010a107a028cab305522abc01582d90a760d142d5858d01020142051c2bf0132121c29d850706da0dac40340a18ec624fc0cd409f890e14ec186409980062a5c00287e517ae003c55a8887013600ac16c875112362e6415f8215043a087c49e893f0f260264207823d142207ca04cc0050ebe013c5854087810a020413540578056000a027c17b08c5003e55d800300560b6404d81870a8e0d1400784870b56107c05d8275043e087415f87a6801f0d143f2800300562a5c16c800f0136061c2a383170eca133c2428483001e2a5c3f283170a8e000c015809b030e246c02282b3043e015a022c0b70089003e1a280030056061c2a384c90996003c54b8aba801f121c04d87e5000a2f5c16c8764800b003c0438a83000a2adc1a285c108be180c0278413015214ec508809904c5013e55b804f1155003e002800d001e00442f2409997922cfc0fa408d81a20b12044c111156a33ac3358158810f00141b08ab680db0344099406581a22e0c37e40618436227431b4055936e029c0774053900e0222023c5b901f1011605e826a806704ec22480f8800b00cc00180d1000a2acc16c8041001a113c04b806c806718d40018005156614940208098800f174411a40059576000c16c85c10136001429e844f0c6a03443b382f70c0603d400588071816083c50881d9031a26f40b4800701d60a0402f82a9006602a443c81e5025a0a8414c403391122aec36289cf00062dec518877b0ef2103c30986fb0de222b2005c5db152e192a003c9370005001602380030056349467583090066319c2e18533000a2a0c55a866b085238fc73d8abb04263b345408a7d16f62ab455e8ebb0e9e002c15489991ac623e4022840f00ca298469c85db0f7a26dc4e08deb05d2014c359855f0de21ba44dc82a7092220544028d4f000e2a94361818480a7000c0158d2519d60c240198c670b8614cc55d8ab515063b341098e7b000a19ac00582a91ac629840328047089e2ab455e874f133201142ed8deb05d2103c4db88f91a721ef471f8b7b0b361d8c3c8890905560ccc19586bb105623f45528dff0235002e0158aad1d76113c6928ceb0612170c29980d1113e002c04d84291c7e0b64628858f005e02d466b80f111ee0ac41a585231bd60612023c0030056349467583090066319c2e18533000a2a0c068889f156a19ac04d84291c7e39ec55d82d904263b345c088df1bd60244556844f006a1d3c75d8961081e011c0018035150610a40158d2504263b345408a7d16f60aa43598d6311f2298469c82e90f7a011446b89b10de21ba44dc8491054e20146a78aa5030a205400385e8808f31442c7802f016a335c07888f7056207c2022c44f01a2026c16c80a3008e0b0a019cab50006001404d8abb05b22dec4e7888f0c762ab42278abd0e9e00cc0018005155a2af455a888f0cd633ac55d8b7b0a8a221462889030072058466b85db02bd00ce01988df11ba2584207889d115a1a1c022871d0dbe128a019c0030c6a026c55d82d90066) (ReplayFast.packedGroup 6 0xf6017808500061ae406f82d908de1684001844f00a500be5568002801b000c0ae800502d6003455e819b01ce026c2278635007e000c0068abd0c6a05ac002815d033600bc08e82430ece180c107402f800605ac002815d001a2af40cd80850c6a113c02b809b01ce0f6416c8767007a000c0068abd005e1db40ae82f702d600140cd811702121e3429e80e70b4a2f5c03d848701ee237c026812d0096034404e812e809b000c3b682f70ece0b6431a844f0136190c0218ac102fa01743848603041d00f65f3803c807f2acc119814d00820b8c0b980e4805f000c0b5800502ba003455e819b022e042402b82d9010a18d429e844f0136039c1ec812b0186116c1de802f0126201c05e80f117ae121c07b8773009a175455b8361001e2e74286403d81d6201c48d400d82ba055c002816b02e2121c28d853d0a1a00fc0ab800502d60574080815b0b4a05c424380850a360dbc065800d08a20ddc06784ab015e0522006c15d02ae040403b8ab70cde00340138080801b000c02b8d25007a34e40ae806102ae040403b8ab70cde31445e5800d0f7a0f6c0698533010a00fc0b5800502e2121c0ad85a50a36032c1b7847f034a3b340648e7b1d7a0a8c1138b7d012a02a41a583df01da033c66b867d1586054c07440618006057405b818d08de1684030836f06c2044455b80df0d72067c22882d900a50186237851b0a7a1432026c78d00c100f60b58003007a1d9c032804d0c6a177a032c00307b20474056824308e101360ae8065000616fc0c8803d05fe01ac071846f0d8a037c5c28931009a03f2032cabd033a066a01ec2150006113c04d85bf0322038c1788113000614f40ae803d0e5201945f441138b4e0a1c05940eb8006034402f40e381ce14f40c881a5000616fc071844e81cf000c22781a281c7000c0ae80eb01c6121c0cc81590b4a026c1fb811301ce132a0d2c021003a2af4196844483470f640808c00834324040014015802a2d820cfc213086104ee109813a801f084c00740858426021206ec21301b9029e10980a68143084c050407b842601ea060c2130181001610980048017084c00541198426046201cc2130071016e109805a8337084c0cd419d84260012096c213025904ae109812a8333084c13c4129842604a20c7c21317bd063610988e2824b084c092418b84262d6a090c2130241061e1098a1e830b084c3e44183842607fa023c213008d0476109811c82eb084c5ee4171842617c20b6c2131045046e109811a8117084c04541178426045a08ac213022904461098110816f084c05b410984260422083c213020d05ae109840a8207084c08141018426040207bc21301ed059e1098a0882cb084c32a416184262e2c55f415d8426085a0adc21309c10566109831c82af2ab4001411f887a0d4a00bc721002d018e1ac85af023e018a0aac1ef156d051602b8d25028902260448ab2828f051c479414b835a052a07dc28f01f5050e04d844f01f1033e0dc869f0b0a037c2a14011955e0b8c00880cf17262f02074ce5309ea14ac074814282770014050813a828b335c5598269145a05120a9c60700122c9a0a7c3d909f2000a0a6cab305c605b44a8414982e20e720a1c9e50e6e050a0a2c7bd0339050e0c58062821f2c4410981ae817b02f41fc408d85b20232031c0630426043a065c0cb000505061498aae80531dd40144017911e005a016c02b005901ee002807b157d01864b0806081c3038455d413f82aa000a036c2d900d902060408aae816b02d4557413d85b2191209dc00503c104ce10e816a8263087c4c5410d98ce0432044ccd7011101f66758ab5116e01f2031c13100c500ae0158002826309bc109400f801e2afa06ec0dd157d02860508abe8183030455f4005800a2afa01cc039157d016e02d8abe825b0aa455f412b934e2afa094c1c1157d04963f28abe82431d3c55f411d8e3e2afa08dc461157d045e49e8abe822b278455f411186d22afa084c93f157d041e3f38abe82071fa455f4101924e2afa07bc9e3157d03964c486da819704d409b8402818f1dd40b740bd923602f2061c4bf01c9014e4c2805281330cb41e3861a811711a455f4081826e253203ccab3156a19ac66b890315c633ac044813118ce1e645164053957a2f1c58b8100805b0b6425284a7064e201c136820e8027026c2278a41100e1d9a006cc67113e00b2004c0030012176c00680810cd6109455a400d80122aec1098abf152e00342ed839d0026014c19f40138012176c55a866b11922aca006c0030012176c009800c80a7000c00485db19fe035c34a81c90585011e3998abe8017002c55f40098006084c0298ab50cd62acc16b8099018e2aec0238a2b157e002455b8a6d00f2237446f80c080f3011c0458078813305bc55e408b9576021447c4079957e011c53685f900563494523830900a62ad43358cd9018e28ac0048ab7011614cc73d8abb1bfe20dc3fe8589180a34e4590800503fe02140a487bd09c2072c4f08d6318a23b345be8099154a01e46338569113e07ec0588153130e032c0618ab3008223c2061cebb02320d4c55888170185031e55f8053156a19ac55980c701a22b42063cabf00a62ad43358ab3008e0b5c06386bf000a138207ac5a50e0d031e55f8047124e2aea004c053156a19ac55980470012088410e821f157e))) (q (q (ReplayFast.packedGroup 6 0x140b28027030500d600180d105ee00ba00fcab706c2055200ac3610a4a00542ab81828033000c16c816e802b176c0008014801b000c00c839b00061c4c082800d00022aea006c00301a20b6401482c3059a00bc2ed85d1157a13c428d832d0019006600180d105b200dc0a140178bb6231a009c167000e062c0ca80c08023000c16c821d058900360038005015604a42574009800637ac01a844f0056026c71f80d11a4a0b6469c8abb1cf600046b180090f7a0034184849914c20ba4009805f003a0cac00c88f7003e3aec2b584230b3e166401c800315760044009844f05b200ac04d80d100be001c00e800d1a72349400487bd000200ec00b833b008230440af89c70bb6015201dc00301a22aec009844f05b200ac04d805f0656108c1ff8ecd180210342b585990b3e39ec69c8d2500121ef4006801f1d76007447b85f31bd600d40008d630612126453082e91c7e137c08788411bfe0684018835b1816175423682ef072100e6014802f05de036c28b806f1d9a029a017c003000e0b6416682c30bb602aa014c00301a2175417d82c2804f088c0234017956a00046b1802b1a4a34e40448aa5028a01e46338b21002e314200fcaad000500660018aad1579004e0018deb006a2aec0008d631a7200ac69280090f7a0034184849914c20ba471f843911ce2a940a581ad089e01b401b82d901a2004400f82ef05f6004c001844f084e1802009c807008e0b142e8801900262af200fc00315760004227809b000e0b6400282cd18160b0c1118325030e169438140198006113c01582d90b420cc403888e48027000c71f88e705b2034422780b500da010400c8ab3156a2aec0008d631bd600ac6928d39108e054401c80128033001c002819b02062ad45598121084e000c21e81350042006443c829d000639ec75d89e5089e0d4c03181e300b62adc22f8361068a051a009c0b118ce01a2008c00315760004003800b018a02ac5568abc801b000c55d8001000e33ac00580c501562ab455e400980062aec0008007001233ac00580c501562ab455e40098006034416c8009110a0034001832b089e026c16c8009110a048c4818cd70082149407f80f90d9e0d940868c0a801b240c1cd8cd70082050a003c00d156a2aec0808109022e0f640a78abd00221efc090816d000d004600180d1089e026c16c8ab3008200ec09e809700e900360018abb001a000431a8807018900360018abb020200ac04d81610212045c1ec82d9000a08f406b811b001a004448d8367009100460018abb047a00140b081090202045c08d800d07b2004a007cc510b1e0be2006c5a117ae05d455e4007800604040008007156e00ac04d83d9047a0b64068844f0c6a0d84403808d181603c42ea85d105de23040aa40078006026c1ec823d0312060446f8639000e05f406f8b490262003431a8806801b2844001809b07b204c416c844f01ce2614008816900bd001e001809b07b208f409880071332053423840078006010c04d82d9089e190a000c00302ba003455a8001157a05ac0078007000a221c0c782d903360f64084811701361e4c00f823d0d9a237c560886101a204c402186f500661d240778a11026e0e6c09c845108a60f34450833d17a616ec2d8816309c62954226401f8006000455e816b02ba007c002819b0212003455a81170f2600ac16c8887001e01ec050816d0b4a00a4347875f156605ec41481c305c20edc29b80be803f00ac0b58001157a003455a815d000a066c08481170f26007c0018001157a05ac0ae8005033604240068ab5022e1e4c1ec818f05b2221c003800f0d9a237c560886101a2010c37a87490b7e215a00fc0a1003e05b2008c97708e1001e015800302d6000455e800d156a05740088109022e1e4c04d8027000a221c16c80070d9a04740ba868f0ebe2f5c02740078006003c0b58001157a004408b800d156a04243c9888702ba2184068802f00060044007816b00022af408b800d156a04243c9888702ba034443082d9000a026c0b98007007a16942cc8bd70276121c46f8ac100861e3c37a809315b606f42248083040a1a4a01ec00302e6003455a80270022045c084879302ba05ac4438861001e0b64002809b1236011413582bf053e2d94414875f02da2b043c78a3e805f2acc090816d12c22b04021859c804f000c059828b05b2085402885bf050e0bca00fc003000a04843478bd70c1500460008abd02d60574002819a801f2adc19d800f0006004435c80df089e0e6c1de40118006026c2278ab702d6000455e800d156a05740028887001e066c084811701ce1e4c1cd8861097e1712000c03d005e04040ae80010036007c002816b010a03d40ad4001800600f4020815d005e040401f866f009a0e6c0138003001a00f401f804105c62ad4063846f0a3a00040a6898d0f6e221c17081930841000601e802f0202057401f866f009a1b34029804b073a004410780011612022c2d2800502b5009e5e180271179014e042802e809b00bc04281a4809700f40ae802f020200fc33780850006023c237817905c61474157804d14d21694025404d800603345bf404b824a00140ad403f956e0d84237803d0a3a2adc29d850c807b012c001802f001a2ad4559803d02ba040406e85a5004e04b416c846f007e0164029404b8cf62ada01fc085005d) (ReplayFast.packedGroup 5 0x406882d9006e1c4c0178105028500561078634802702ac48d809a801f000c004800b001a05dc26e8133001e146c1ce84b5005a08f400b8012801f002426e8177032d002e001802b05b2087c005400d8006003c004802b05b2026c000800d157a246c00380ab0bb6034422782c30c6a1c0c40383850e2604140a1400f8006003455e800905b200ac04d891b000e02ac2ed821f043a0e74463400d8006002401582d90136011404387651236008c00d80d1000e05dc06c859703520a5c00680ab0bb611bc007800300120b64015809b001a00040148765008a021c0bb81a9052e006c0118597094214544518702801f17f4284850f100e29540128032801b00240bb846f120d002e047891a8013000c0688007000a0034007851b1576000400482f700160314605812906ca14f428640099576002401d800100710026001803b002a2ad4004800f1576006406882d90bb6174400f8503003a0e6c0108013133205041bd8a948043000c048401d8006006455a80d105b201fc2378abb00020b3417d82ef034a004c31c877709b6008400e8ab5067a1d2c05280d51592064c1e280bb08f9007e0018009001e006400a8ab501a20b6401d807f0bb611bc2e88abb00020b3417d82ef003e146c01e832d0132186c1e183c502162b2425780130a1a18e43bb853f0b062034039403d8006003c00485db156a005400c8abb007a26640098090807b000c068839b05b20a0404d403b8006001c01d85db0156024201dc00f001a087410f8479073a146c284401f8cf6003a00ac00f0cf62ada007cabb0006007c55e800d001203440008035156a003c01d803d008200fa007c0030056349455e8001006a33ac1848d63002a37fc00f8ebb1bd6003400480d118a2294409385f30146003a020c003020e040c4b0800713322acc0fb87d8807f000c06882d9008e004a01ec0030002059c068800705b200140c382c48077201c31a400f82ce001c002800f0446087410f880702ca0e74243831e801f000c0688001006a059c00382d9000a0b3417782fb1d9a00ec2ed85d11756060c73d800f020e040c08a80e118cd00ee0008038801f000c0008d6300563494675830918a2049c3d58a6115720344528889f05b201f442080fb051e026c0078281161e04fc05c811f023100e60468002802b000c06882d91576000401c82cd007600240068abd003e2aec00a8001006a2acc55a89990026176c018403b94a20d6c00180d108be0d8416c8551020a0a0404d403980122af40b38007000a088c0c3809f02c9007e0018abd15762adc1b0800901a2009c00f855707020d6c1bf806c804f000c0b3800705b2)) (q (ReplayFast.packedGroup 3 0x406882d9059a0bbc17d85990b3e23040aa40098006002c2d2800101a2001c16c8005013616842cc859f157a00bc177800902fe065408180c1175605940238487061a295401980370c6a201a004c003001600ac2cf8599000200a406885a1157a002409e8035156a113c04d85a5000e0b640068223008e014403d81851332121c07984e317a2107a006c003001204f4000800b0b422af401a8ab50b3e1664227809b0b4a034400382d9000a2eac0b2848702ea0c344cc80668017000c00680d10016121c23780271579002e001802b0012003c55e800705b2004c00180010012003c55e85db0016034400880150006) (ReplayFast.packedGroup 1 0x55d80050006000447c40059576002455b800b0b4a001c002800d04462eac018400d8006002455b83610016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000100000800000000000000000088004a020000820040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000100000800000000000000000088004a020000820040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000100000800000000000000000088004a020000820040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 59, 77, 85, 87, 90, 103, 107, 183, 204, 230, 234] 0x4400000100000800000000000000000088004a020000820040080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
